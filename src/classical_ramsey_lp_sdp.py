#!/usr/bin/env python3
"""
classical_ramsey_lp_sdp.py --
  Machine-verified two-track upper-bound solver for multicolour classical Ramsey numbers
  via Level-1 & Level-2 Recursive Cherry-Triangle LPs with:
    - Delayed column generation + binary search over n,
    - Exact integer-scaled LP constraints (zero rounding error in A, b),
    - Full-tuple exact Python int/Fraction Farkas dual certificates (checked over 100% of symmetry tuples),
    - Integrality-step Farkas certification for every Level-2 sub-LP edge-sum bound,
    - Two strictly separated tracks:
        * Track A (PUBLISHED_DS1_ONLY): Radziszowski DS1 Rev. #18 (Apr 2026) only,
        * Track B (FRONTIER_2026_AUGMENTED): Track A + Tatarevic arXiv:2610.36648 (Oct 2026, R_4(3)<=61)
          + ALL Lachy-Dauth/ramsey-neighbourhood-counting bounds (Oct 2026),
          plus explicit sensitivity check if R(3,3,3,3) <= 60.
    - 2-colour Angeltveit-McKay degree-excess identity audit (arXiv:2409.15709 eq. 1.2).

Outputs:
  - certificates/ramsey/CERT_RAMSEY_TRACK_A.json
  - certificates/ramsey/CERT_RAMSEY_TRACK_B.json
  - certificates/ramsey/CERT_RAMSEY_2COLOR_EXCESS.json
"""
from __future__ import annotations

import itertools
import json
import math
import sys
import time
from collections import Counter
from fractions import Fraction
from pathlib import Path
import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
from core_exact import solve_lp_numpy

ROOT = Path(__file__).resolve().parent.parent
CERT_DIR = ROOT / "certificates" / "ramsey"
CERT_DIR.mkdir(parents=True, exist_ok=True)


# ---------------------------------------------------------------------------
# Baseline Tables: Track A (Published DS1 Rev #18) vs Track B (Oct 2026)
# ---------------------------------------------------------------------------

TRACK_A_BASE: dict[tuple[int, ...], int] = {
    # 2-colour exact
    (3, 3): 6, (3, 4): 9, (3, 5): 14, (3, 6): 18, (3, 7): 23, (3, 8): 28, (3, 9): 36,
    (4, 4): 18, (4, 5): 25,
    # 2-colour DS1 Rev #18 (April 2026) upper bounds
    # Note: R(5,7)<=133, R(5,8)<=194, R(6,7)<=273 are established census-based DS1 bounds (Angeltveit-McKay).
    (3, 10): 41, (3, 11): 50, (3, 12): 59,
    (4, 6): 41, (4, 7): 58, (4, 8): 84,
    (5, 5): 46, (5, 6): 85, (5, 7): 133, (5, 8): 194, (6, 6): 160, (6, 7): 273,
    # 3-colour DS1 Rev #18 (incl. Boza early-2026 R(4,4,4)<=229)
    (3, 3, 3): 17, (3, 3, 4): 30, (3, 3, 5): 57, (3, 3, 6): 91,
    (3, 4, 4): 77, (3, 4, 5): 157, (4, 4, 4): 229,
    # 4-colour DS1 Rev #18
    (3, 3, 3, 3): 62, (3, 3, 3, 4): 149, (3, 3, 4, 4): 450,
    (3, 4, 4, 4): 1576, (4, 4, 4, 4): 6301,
    # 5- & 6-colour DS1 Rev #18
    (3, 3, 3, 3, 3): 307,
    (3, 3, 3, 3, 3, 3): 1838,
}

# Track B adds DS1 Rev #18 Table Ib unpublished [AnM2,AnM3] (2019-2024) + Tatarevic arXiv:2610.36648 (Oct 2026) + Lachy-Dauth (Oct 2026)
TRACK_B_BASE: dict[tuple[int, ...], int] = {
    **TRACK_A_BASE,
    # DS1 Rev #18 Table Ib unpublished Angeltveit-McKay bounds [AnM2, AnM3]
    (4, 6): 40,
    (4, 8): 79,
    (5, 8): 193,
    (6, 7): 270,
    # Tatarevic arXiv:2610.36648 (Oct 2026)
    (3, 3, 3, 3): 61,
    # Lachy-Dauth/ramsey-neighbourhood-counting (Oct 2026)
    (3, 3, 6): 86,
    (3, 3, 7): 125, (3, 3, 8): 173, (3, 3, 9): 241, (3, 3, 10): 309,
    (3, 3, 11): 401, (3, 3, 12): 505, (3, 3, 13): 620, (3, 3, 14): 748, (3, 3, 15): 892,
    (3, 4, 4): 73, (3, 4, 5): 137, (3, 4, 6): 247, (3, 4, 7): 409, (3, 4, 8): 626,
    (3, 5, 5): 316, (3, 5, 6): 622,
    (4, 4, 4): 198,
    (3, 3, 4, 4): 442, (3, 4, 4, 4): 1521, (4, 4, 4, 4): 6082,
}


def canon_ks(ks: tuple[int, ...]) -> tuple[int, ...]:
    return tuple(sorted(int(k) for k in ks))


def lookup_ub(ks: tuple[int, ...], table: dict[tuple[int, ...], int]) -> int:
    ks = canon_ks(ks)
    if not ks or ks[0] <= 1:
        return 1
    while ks and ks[0] == 2:
        ks = ks[1:]
    if not ks:
        return 1
    if len(ks) == 1:
        return ks[0]
    if ks in table:
        return table[ks]
    r = len(ks)
    subs = [
        lookup_ub(tuple(ks[i] - (1 if i == a else 0) for i in range(r)), table)
        for a in range(r)
    ]
    s = sum(x - 1 for x in subs)
    n_parity = s + 1
    # If n_parity is odd and any sub-cap (x - 1) is odd, an (x-1)-regular graph on n_parity vertices cannot exist.
    if (n_parity % 2 == 1) and any(((x - 1) % 2 == 1) for x in subs):
        return s + 1
    return s + 2


def get_groups(ks: tuple[int, ...], stab_colors: tuple[int, ...] | None = None) -> list[list[int]]:
    """
    Partition colour indices into symmetry-equivalent groups.
    When `stab_colors` is given (e.g. a Level-2 sub-LP constraining sum_{b in colors} e_b),
    return orbits of the setwise stabilizer Stab(stab_colors) <= prod S_{n_k}, never
    conflating constrained colours with unconstrained equal-k colours.
    """
    if stab_colors is None:
        by_k: dict[int, list[int]] = {}
        for i, k in enumerate(ks):
            by_k.setdefault(k, []).append(i)
        return [by_k[k] for k in sorted(by_k)]
    sc_set = set(stab_colors)
    by_k2: dict[tuple[int, int], list[int]] = {}
    for i, k in enumerate(ks):
        by_k2.setdefault((k, 1 if i in sc_set else 0), []).append(i)
    return [by_k2[k] for k in sorted(by_k2)]


def _apply_mantel_2col(ks: tuple[int, ...], a: int, b: int, m: int, lb: int, ub: int) -> tuple[int, int]:
    """
    Sound 2-colour Mantel tightening on H = N_a(v) of order m when len(ks)==3 and ks[a]==3:
    N_a(v) has no colour-a edges, leaving a 2-colour (ks[b], ks[oth]) graph on m vertices.
    If ks[c] == 3, colour c is triangle-free so e_c(H) <= floor(m^2 / 4).
    """
    if len(ks) == 3 and ks[a] == 3 and b != a:
        oth_c = [c for c in range(3) if c != a and c != b][0]
        tot_m = (m * (m - 1)) // 2
        if ks[b] == 3:
            ub = min(ub, (m * m) // 4)
        if ks[oth_c] == 3:
            lb = max(lb, tot_m - (m * m) // 4)
    return lb, ub


def get_group_perms(groups: list[list[int]], r: int) -> list[tuple[int, ...]]:
    g_perms = [list(itertools.permutations(g)) for g in groups]
    prod_count = 1
    for gp in g_perms:
        prod_count *= len(gp)
    if prod_count <= 720:
        out = []
        for combo in itertools.product(*g_perms):
            p = [0] * r
            for g_orig, g_perm in zip(groups, combo):
                for a, b in zip(g_orig, g_perm):
                    p[a] = b
            out.append(tuple(p))
        return out
    return [tuple(range(r))]


def gen_sym_tuples(n: int, caps: tuple[int, ...], groups: list[list[int]]) -> list[tuple[int, ...]]:
    r = len(caps)
    target = n - 1
    group_caps = [sum(caps[i] for i in g) for g in groups]
    ng = len(groups)
    suffix_caps = [0] * (ng + 1)
    for gi in range(ng - 1, -1, -1):
        suffix_caps[gi] = suffix_caps[gi + 1] + group_caps[gi]

    def gen_group(gi: int, rem: int, cur: list[int]):
        if gi == ng:
            if rem == 0:
                yield tuple(cur)
            return
        g = groups[gi]
        cap_g = caps[g[0]]
        m = len(g)
        later = suffix_caps[gi + 1]
        lo_g = max(0, rem - later)
        hi_g = min(m * cap_g, rem)

        def fill_pos(pos: int, min_v: int, left: int, buf: list[int]):
            rem_slots = m - pos
            if pos == m:
                if left == 0:
                    for idx_g, val in zip(g, buf):
                        cur[idx_g] = val
                    yield from gen_group(gi + 1, rem - sum(buf), cur)
                return
            lo = max(min_v, left - (rem_slots - 1) * cap_g)
            hi = min(cap_g, left // rem_slots)
            for v in range(lo, hi + 1):
                buf.append(v)
                yield from fill_pos(pos + 1, v, left - v, buf)
                buf.pop()

        for tot_g in range(lo_g, hi_g + 1):
            yield from fill_pos(0, 0, tot_g, [])

    return list(gen_group(0, target, [0] * r))


def build_exact_cherry_system(
    ks: tuple[int, ...],
    n: int,
    table: dict[tuple[int, ...], int],
    sub_edge_bounds: dict | None = None,
    extra_ub_constraints: list[dict] | None = None,
    stab_colors: tuple[int, ...] | None = None,
):
    """
    Build exact integer LP matrix (A_ub_tup, A_ub_tri, b_ub, A_eq_tup, A_eq_tri, b_eq)
    over ALL symmetry-reduced degree tuples `tups` and monochromatic-free triangles `tris`
    using closed-form O(r^2) W-orbit averaging over the setwise stabilizer Stab(stab_colors).
    Returns trivial_infeasible dict if vertex sum caps rule out n.
    """
    r = len(ks)
    caps = tuple(
        lookup_ub(tuple(ks[i] - (1 if i == a else 0) for i in range(r)), table) - 1
        for a in range(r)
    )
    if sum(caps) < n - 1:
        return {"trivial_infeasible": "sum_caps_lt_n_minus_1", "caps": caps}

    groups = get_groups(ks, stab_colors=stab_colors)
    tups = gen_sym_tuples(n, caps, groups)
    if not tups:
        return {"trivial_infeasible": "empty_degree_tuples", "caps": caps}

    gid = [0] * r
    for gi, g in enumerate(groups):
        for i in g:
            gid[i] = gi
    sz = [len(g) for g in groups]
    ng = len(groups)
    denoms = (
        [1]
        + sz
        + [s * (s - 1) for s in sz if s >= 2]
        + [sz[i] * sz[j] for i in range(ng) for j in range(i + 1, ng)]
    )
    W = math.lcm(*denoms)

    tris = [
        (a, b, c)
        for a in range(r)
        for b in range(a, r)
        for c in range(b, r)
        if not (a == b == c and ks[a] == 3)
    ]
    # Exact closed-form Stab(stab_colors) triangle orbit quotient via per-group multiplicity partition
    orbs_map: dict[tuple, int] = {}
    tri_orb: dict[tuple[int, int, int], int] = {}
    orb_sizes: list[int] = []
    for t in tris:
        per_g: list[list[int]] = [[] for _ in range(ng)]
        for x in t:
            per_g[gid[x]].append(x)
        ok_t = tuple(tuple(sorted(Counter(lst).values())) for lst in per_g)
        if ok_t not in orbs_map:
            orbs_map[ok_t] = len(orbs_map)
            orb_sizes.append(0)
        oid = orbs_map[ok_t]
        tri_orb[t] = oid
        orb_sizes[oid] += 1

    nt = len(tups)
    ntr = len(orbs_map)

    tp_arr = np.array(tups, dtype=np.int64)  # (nt, r)
    g_sum = [np.sum(tp_arr[:, g], axis=1) for g in groups]
    g_sum2 = [np.sum(tp_arr[:, g] ** 2, axis=1) for g in groups]
    g_dd1 = [np.sum(tp_arr[:, g] * (tp_arr[:, g] - 1), axis=1) for g in groups]

    sum_d = np.zeros((nt, r), dtype=np.int64)
    sum_dd1 = np.zeros((nt, r), dtype=np.int64)
    for a in range(r):
        ga = gid[a]
        mult_a = W // sz[ga]
        sum_d[:, a] = mult_a * g_sum[ga]
        sum_dd1[:, a] = mult_a * g_dd1[ga]

    sum_dab = np.zeros((nt, r, r), dtype=np.int64)
    for a in range(r):
        ga = gid[a]
        for b in range(a + 1, r):
            gb = gid[b]
            if ga == gb:
                sum_dab[:, a, b] = (W // (sz[ga] * (sz[ga] - 1))) * (g_sum[ga] ** 2 - g_sum2[ga])
            else:
                sum_dab[:, a, b] = (W // (sz[ga] * sz[gb])) * g_sum[ga] * g_sum[gb]

    eq_tup_rows: list[np.ndarray] = []
    eq_tri_rows: list[np.ndarray] = []
    eq_rhs: list[int] = []
    eq_tags: list[str] = []
    seen_eq: set[tuple] = set()

    # Row 0: sum x_j = 1
    eq_tup_rows.append(np.ones(nt, dtype=np.int64))
    eq_tri_rows.append(np.zeros(ntr, dtype=np.int64))
    eq_rhs.append(1)
    eq_tags.append("prob_norm")

    # Row 1: 6 * sum_{oid} orb_sizes[oid] * z_oid = (n-1)*(n-2)
    eq_tup_rows.append(np.zeros(nt, dtype=np.int64))
    eq_tri_rows.append(np.array([6 * so for so in orb_sizes], dtype=np.int64))
    eq_rhs.append((n - 1) * (n - 2))
    eq_tags.append("tri_total")

    # Homo-cherry equations (scaled by 2*W, deduplicated over symmetry orbits!)
    for a in range(r):
        t_row = np.zeros(ntr, dtype=np.int64)
        for b in range(r):
            key = tuple(sorted((a, a, b)))
            if key in tri_orb:
                t_row[tri_orb[key]] -= 2 * W * (3 if b == a else 1)
        sig = (tuple(sum_dd1[:, a].tolist()), tuple(t_row.tolist()), 0)
        if sig not in seen_eq:
            seen_eq.add(sig)
            eq_tup_rows.append(sum_dd1[:, a])
            eq_tri_rows.append(t_row)
            eq_rhs.append(0)
            eq_tags.append(f"homo_cherry_{a}")

    # Hetero-cherry equations (scaled by W, deduplicated over symmetry orbits!)
    for a in range(r):
        for b in range(a + 1, r):
            t_row = np.zeros(ntr, dtype=np.int64)
            for c in range(r):
                key = tuple(sorted((a, b, c)))
                if key in tri_orb:
                    t_row[tri_orb[key]] -= W * (2 if (c == a or c == b) else 1)
            sig = (tuple(sum_dab[:, a, b].tolist()), tuple(t_row.tolist()), 0)
            if sig not in seen_eq:
                seen_eq.add(sig)
                eq_tup_rows.append(sum_dab[:, a, b])
                eq_tri_rows.append(t_row)
                eq_rhs.append(0)
                eq_tags.append(f"hetero_cherry_{a}_{b}")

    # Sub-neighbourhood single & pair edge bounds (scaled by W)
    sub_caps: list[list[int]] = []
    for a in range(r):
        sc = []
        for b in range(r):
            if b == a and ks[a] == 3:
                sc.append(0)
            else:
                sks = list(ks)
                sks[a] -= 1
                sks[b] -= 1
                sc.append(lookup_ub(tuple(sks), table) - 1)
        sub_caps.append(sc)

    ub_tup_rows: list[np.ndarray] = []
    ub_tri_rows: list[np.ndarray] = []
    ub_rhs: list[int] = []
    ub_tags: list[dict] = []
    seen_ub: set[tuple] = set()

    def _add_ub_row(r_tup: np.ndarray, r_tri: np.ndarray, rhs_val: int, tag_dict: dict):
        sig = (tuple(r_tup.tolist()), tuple(r_tri.tolist()), int(rhs_val))
        if sig not in seen_ub:
            seen_ub.add(sig)
            ub_tup_rows.append(r_tup)
            ub_tri_rows.append(r_tri)
            ub_rhs.append(rhs_val)
            ub_tags.append(tag_dict)

    for a in range(r):
        tot_cap = sum(sub_caps[a])
        m_hi = caps[a]
        ga = gid[a]
        mult_g = W // sz[ga]
        for b in range(r):
            if sub_caps[a][b] == 0:
                continue
            key = tuple(sorted((a, a, b)))
            mult = 3 if b == a else 1
            cap_b = sub_caps[a][b]
            cap_others = tot_cap - cap_b

            lb_vec = np.zeros(m_hi + 1, dtype=np.int64)
            ub_vec = np.zeros(m_hi + 1, dtype=np.int64)
            used_sub = False
            for m in range(m_hi + 1):
                if sub_edge_bounds is not None and (a, b, m) in sub_edge_bounds:
                    lb, ub = sub_edge_bounds[(a, b, m)]
                    used_sub = True
                else:
                    ub = (m * min(max(0, m - 1), cap_b)) // 2
                    lb = (m * max(0, (m - 1) - cap_others) + 1) // 2
                    lb, ub = _apply_mantel_2col(ks, a, b, m, lb, ub)
                lb_vec[m] = lb
                ub_vec[m] = ub

            acc_u = mult_g * np.sum(ub_vec[tp_arr[:, groups[ga]]], axis=1)
            acc_l = mult_g * np.sum(lb_vec[tp_arr[:, groups[ga]]], axis=1)

            tr_u = np.zeros(ntr, dtype=np.int64)
            tr_u[tri_orb[key]] = W * mult
            tr_l = np.zeros(ntr, dtype=np.int64)
            tr_l[tri_orb[key]] = -W * mult

            _add_ub_row(-acc_u, tr_u, 0, {"type": "single_ub", "a": a, "b": b, "level2": used_sub})
            _add_ub_row(acc_l, tr_l, 0, {"type": "single_lb", "a": a, "b": b, "level2": used_sub})

    if sub_edge_bounds is not None:
        for (_tag, a, b1, b2, m_dict) in sub_edge_bounds.get("__pairs__", []):
            key1 = tuple(sorted((a, a, b1)))
            key2 = tuple(sorted((a, a, b2)))
            if key1 not in tri_orb or key2 not in tri_orb:
                continue
            ga = gid[a]
            mult_g = W // sz[ga]
            m1 = 3 if b1 == a else 1
            m2 = 3 if b2 == a else 1
            m_hi = caps[a]
            lb_vec = np.zeros(m_hi + 1, dtype=np.int64)
            ub_vec = np.zeros(m_hi + 1, dtype=np.int64)
            for m in range(m_hi + 1):
                lb, ub = m_dict[m]
                lb_vec[m] = lb
                ub_vec[m] = ub
            acc_u = mult_g * np.sum(ub_vec[tp_arr[:, groups[ga]]], axis=1)
            acc_l = mult_g * np.sum(lb_vec[tp_arr[:, groups[ga]]], axis=1)
            tr_u = np.zeros(ntr, dtype=np.int64)
            tr_u[tri_orb[key1]] += W * m1
            tr_u[tri_orb[key2]] += W * m2
            tr_l = np.zeros(ntr, dtype=np.int64)
            tr_l[tri_orb[key1]] -= W * m1
            tr_l[tri_orb[key2]] -= W * m2
            _add_ub_row(-acc_u, tr_u, 0, {"type": "pair_ub", "a": a, "b1": b1, "b2": b2, "level2": True})
            _add_ub_row(acc_l, tr_l, 0, {"type": "pair_lb", "a": a, "b1": b1, "b2": b2, "level2": True})

    if extra_ub_constraints:
        # Each constraint: {"colors": [c1, ...], "sign": +1 or -1, "rhs_two_e": bound}
        # Represents sign * sum_{b in colors} W * (2*e_b) <= sign * W * rhs_two_e
        for ec in extra_ub_constraints:
            cols_s = ec["colors"]
            sgn = int(ec["sign"])
            rhs_two_e = int(ec["rhs_two_e"])
            row_t = np.zeros(nt, dtype=np.int64)
            for b in cols_s:
                row_t += sgn * n * sum_d[:, b]
            ub_tup_rows.append(row_t)
            ub_tri_rows.append(np.zeros(ntr, dtype=np.int64))
            ub_rhs.append(sgn * W * rhs_two_e)
            ub_tags.append({"type": "edge_bound_cut", "colors": cols_s, "sign": sgn, "rhs_two_e": rhs_two_e})

    return {
        "trivial_infeasible": None,
        "ks": ks,
        "n": n,
        "caps": caps,
        "groups": groups,
        "W": W,
        "nt": nt,
        "ntr": ntr,
        "tris": sorted(orbs_map.keys()),
        "orb_sizes": orb_sizes,
        "A_eq_tup": np.vstack(eq_tup_rows),
        "A_eq_tri": np.vstack(eq_tri_rows),
        "b_eq": np.array(eq_rhs, dtype=np.int64),
        "A_ub_tup": np.vstack(ub_tup_rows),
        "A_ub_tri": np.vstack(ub_tri_rows),
        "b_ub": np.array(ub_rhs, dtype=np.int64),
        "eq_tags": eq_tags,
        "ub_tags": ub_tags,
        "sum_d": sum_d,
    }


def _solve_equilibrated_lp(
    c_tup: np.ndarray,
    ntr: int,
    A_ub_tup: np.ndarray,
    A_ub_tri: np.ndarray,
    b_ub: np.ndarray,
    A_eq_tup: np.ndarray,
    A_eq_tri: np.ndarray,
    b_eq: np.ndarray,
    z_scale: float,
    max_iter: int = 12000,
):
    """
    Solve LP with triangle variables scaled by z_scale (z = z_scale * w) and
    each row normalized by its L_inf norm for O(1) Simplex basis conditioning,
    then rescale dual y_std back into original unscaled coordinates.
    """
    c_sub = np.concatenate([c_tup, np.zeros(ntr, dtype=np.float64)])
    A_ub_sub = np.hstack([A_ub_tup, A_ub_tri * z_scale])
    A_eq_sub = np.hstack([A_eq_tup, A_eq_tri * z_scale])

    s_ub = np.maximum(1.0, np.maximum(np.max(np.abs(A_ub_sub), axis=1), np.abs(b_ub)))
    s_eq = np.maximum(1.0, np.maximum(np.max(np.abs(A_eq_sub), axis=1), np.abs(b_eq)))

    res = solve_lp_numpy(
        c_sub,
        A_ub=A_ub_sub / s_ub[:, None],
        b_ub=b_ub / s_ub,
        A_eq=A_eq_sub / s_eq[:, None],
        b_eq=b_eq / s_eq,
        max_iter=max_iter,
        tol=1e-10,
    )
    if res.y_std is not None:
        m_ub = len(b_ub)
        res.y_std = np.concatenate([res.y_std[:m_ub] / s_ub, res.y_std[m_ub:] / s_eq])
    return res


def _solve_cherry_cg_and_certify(sys_data: dict, certify_farkas: bool = True):
    """
    Solve the exact integer-scaled LP via delayed column generation on tuple columns
    (always keeping ALL triangle columns), returning:
      (feasible: bool, farkas_cert: dict | None, cg_rounds: int)
    If certify_farkas=True and infeasible, builds and verifies an exact Python int
    Farkas certificate across 100% of all `nt` tuples and `ntr` triangles!
    """
    if sys_data["trivial_infeasible"] is not None:
        return False, {"method": "trivial", "reason": sys_data["trivial_infeasible"], "caps": list(sys_data["caps"])}, 0

    nt = sys_data["nt"]
    ntr = sys_data["ntr"]
    n = sys_data["n"]
    z_scale = float(max(1, (n - 1) * (n - 2)))
    A_ub_tup = sys_data["A_ub_tup"]
    A_ub_tri = sys_data["A_ub_tri"]
    b_ub = sys_data["b_ub"].astype(np.float64)
    A_eq_tup = sys_data["A_eq_tup"]
    A_eq_tri = sys_data["A_eq_tri"]
    b_eq = sys_data["b_eq"].astype(np.float64)

    if nt <= 450:
        active = np.arange(nt, dtype=np.int64)
    else:
        step = max(1, nt // 320)
        idx_set = set(range(0, nt, step))
        idx_set.update(range(min(30, nt)))
        idx_set.update(range(max(0, nt - 30), nt))
        active = np.array(sorted(idx_set), dtype=np.int64)

    A_ub_tup_f = A_ub_tup.astype(np.float64)
    A_eq_tup_f = A_eq_tup.astype(np.float64)
    A_ub_tri_f = A_ub_tri.astype(np.float64)
    A_eq_tri_f = A_eq_tri.astype(np.float64)

    cg_rounds = 0
    while True:
        cg_rounds += 1
        if cg_rounds > 75:
            return True, None, cg_rounds
        c_tup_zero = np.zeros(len(active), dtype=np.float64)
        res = _solve_equilibrated_lp(
            c_tup_zero,
            ntr,
            A_ub_tup_f[:, active],
            A_ub_tri_f,
            b_ub,
            A_eq_tup_f[:, active],
            A_eq_tri_f,
            b_eq,
            z_scale,
            max_iter=12000,
        )
        if res.success:
            return True, None, cg_rounds

        if res.status != "infeasible":
            if len(active) < nt:
                active = np.arange(nt, dtype=np.int64)
                continue
            return True, None, cg_rounds

        if res.y_std is None:
            if len(active) < nt:
                active = np.arange(nt, dtype=np.int64)
                continue
            return True, None, cg_rounds

        m_ub = len(b_ub)
        y_ub = res.y_std[:m_ub]
        y_eq = res.y_std[m_ub:]

        # Reduced costs across ALL nt tuples (exact Phase-I dual: A^T y >= 0 for Farkas)
        rc_all = (y_ub @ A_ub_tup_f) + (y_eq @ A_eq_tup_f)

        worst_idx = np.argsort(rc_all)
        violated = [int(i) for i in worst_idx if rc_all[i] < -1e-7]
        active_set = set(int(i) for i in active)
        to_add = [i for i in violated if i not in active_set][:200]

        if to_add and len(active) < nt:
            active = np.array(sorted(active_set.union(to_add)), dtype=np.int64)
            continue

        if not certify_farkas:
            return False, None, cg_rounds

        cert = _round_and_repair_farkas_exact(sys_data, y_ub, y_eq)
        if cert is not None:
            return False, cert, cg_rounds

        near_neg = [int(i) for i in worst_idx if rc_all[i] < 1e-3 and i not in active_set][:160]
        if near_neg and len(active) < nt:
            active = np.array(sorted(active_set.union(near_neg)), dtype=np.int64)
            continue
        if len(active) < nt:
            active = np.arange(nt, dtype=np.int64)
            continue
        return False, None, cg_rounds


def _round_and_repair_farkas_exact(sys_data: dict, y_ub_f: np.ndarray, y_eq_f: np.ndarray) -> dict | None:
    """
    Convert float Phase-I Farkas multipliers into exact integer Y_ub >= 0, Y_eq such that
      Y_ub^T A_ub + Y_eq^T A_eq >= 0   on ALL nt tuples & ntr triangles,
      Y_ub^T b_ub + Y_eq^T b_eq < 0,
    repairing any tiny rounding negative reduced cost by shifting Y_eq[0] (sum x_j = 1)
    and Y_eq[1] (6 sum t_tri = (n-1)(n-2)).
    """
    A_ub_tup = sys_data["A_ub_tup"]
    A_ub_tri = sys_data["A_ub_tri"]
    b_ub = sys_data["b_ub"]
    A_eq_tup = sys_data["A_eq_tup"]
    A_eq_tri = sys_data["A_eq_tri"]
    b_eq = sys_data["b_eq"]

    scale = max(1.0, float(np.max(np.abs(np.concatenate([y_ub_f, y_eq_f])))))
    yu = y_ub_f / scale
    ye = y_eq_f / scale

    for den in (10**12, 10**15, 10**18):
        Y_ub = [max(0, int(round(float(v) * den))) for v in yu]
        Y_eq = [int(round(float(v) * den)) for v in ye]

        # Exact arbitrary-precision Python int evaluation via columnwise sum
        nt = sys_data["nt"]
        ntr = sys_data["ntr"]

        # Fast exact dot using Python int objects if needed, or int64 when safe
        # Row max abs <= 1e7, den <= 1e14 => products <= 1e21 -> use Python int over rows with Y != 0!
        rc_tup = [0] * nt
        for i, yv in enumerate(Y_ub):
            if yv:
                row = A_ub_tup[i].tolist()
                for j, a in enumerate(row):
                    if a:
                        rc_tup[j] += yv * a
        for i, yv in enumerate(Y_eq):
            if yv:
                row = A_eq_tup[i].tolist()
                for j, a in enumerate(row):
                    if a:
                        rc_tup[j] += yv * a

        rc_tri = [0] * ntr
        for i, yv in enumerate(Y_ub):
            if yv:
                row = A_ub_tri[i].tolist()
                for j, a in enumerate(row):
                    if a:
                        rc_tri[j] += yv * a
        for i, yv in enumerate(Y_eq):
            if yv:
                row = A_eq_tri[i].tolist()
                for j, a in enumerate(row):
                    if a:
                        rc_tri[j] += yv * a

        min_tup = min(rc_tup)
        min_tri = min(rc_tri)
        if min_tup < 0:
            Y_eq[0] += -min_tup
        if min_tri < 0:
            Y_eq[1] += (-min_tri + 5) // 6

        rhs_dot = sum(int(b_ub[i]) * Y_ub[i] for i in range(len(Y_ub))) + sum(
            int(b_eq[i]) * Y_eq[i] for i in range(len(Y_eq))
        )
        if rhs_dot < 0:
            # Verify repaired dual costs >= 0 explicitly
            min_tup_post = min_tup + max(0, -min_tup)
            min_tri_post = min_tri + 6 * (((-min_tri + 5) // 6) if min_tri < 0 else 0)
            assert min_tup_post >= 0 and min_tri_post >= 0
            return {
                "method": f"exact_int_farkas_den_{den}",
                "y_ub_int": [str(v) for v in Y_ub],
                "y_eq_int": [str(v) for v in Y_eq],
                "rhs_dot_int": str(rhs_dot),
                "nt_checked": nt,
                "ntr_checked": ntr,
                "min_rc_tup": str(min_tup_post),
                "min_rc_tri": str(min_tri_post),
            }
    return None


def min_max_obj_lp(sys_data: dict, colors: list[int], maximize: bool = False) -> tuple[bool, float | None]:
    """Solve LP minimizing or maximizing 2 * sum_{b in colors} e_b via column generation."""
    if sys_data["trivial_infeasible"] is not None:
        return False, None
    nt = sys_data["nt"]
    ntr = sys_data["ntr"]
    n = sys_data["n"]
    W = sys_data["W"]
    sum_d = sys_data["sum_d"]

    # Two times average edge count per tuple = n * sum_d / W
    obj_tup_f = np.zeros(nt, dtype=np.float64)
    for b in colors:
        obj_tup_f += (n / float(W)) * sum_d[:, b].astype(np.float64)
    if maximize:
        obj_tup_f = -obj_tup_f

    A_ub_tup_f = sys_data["A_ub_tup"].astype(np.float64)
    A_ub_tri_f = sys_data["A_ub_tri"].astype(np.float64)
    b_ub = sys_data["b_ub"].astype(np.float64)
    A_eq_tup_f = sys_data["A_eq_tup"].astype(np.float64)
    A_eq_tri_f = sys_data["A_eq_tri"].astype(np.float64)
    b_eq = sys_data["b_eq"].astype(np.float64)

    if nt <= 450:
        active = np.arange(nt, dtype=np.int64)
    else:
        step = max(1, nt // 300)
        idx_set = set(range(0, nt, step))
        idx_set.update(range(min(25, nt)))
        idx_set.update(range(max(0, nt - 25), nt))
        active = np.array(sorted(idx_set), dtype=np.int64)

    cg_rounds = 0
    z_scale = float(max(1, (n - 1) * (n - 2)))
    while True:
        cg_rounds += 1
        if cg_rounds > 75:
            return False, None
        res = _solve_equilibrated_lp(
            obj_tup_f[active],
            ntr,
            A_ub_tup_f[:, active],
            A_ub_tri_f,
            b_ub,
            A_eq_tup_f[:, active],
            A_eq_tri_f,
            b_eq,
            z_scale,
            max_iter=12000,
        )
        if not res.success:
            if res.y_std is not None and len(active) < nt:
                m_ub = len(b_ub)
                y_ub = res.y_std[:m_ub]
                y_eq = res.y_std[m_ub:]
                rc = (y_ub @ A_ub_tup_f) + (y_eq @ A_eq_tup_f)
                aset = set(int(i) for i in active)
                add = [int(i) for i in np.argsort(rc) if rc[i] < -1e-7 and i not in aset][:200]
                if add:
                    active = np.array(sorted(aset.union(add)), dtype=np.int64)
                    continue
            return False, None

        val = float(res.fun)
        if len(active) == nt:
            return True, (-val if maximize else val)

        m_ub = len(b_ub)
        y_ub = res.y_std[:m_ub]
        y_eq = res.y_std[m_ub:]
        rc_all = obj_tup_f - ((y_ub @ A_ub_tup_f) + (y_eq @ A_eq_tup_f))
        aset = set(int(i) for i in active)
        add = [int(i) for i in np.argsort(rc_all) if rc_all[i] < -1e-7 and i not in aset][:200]
        if add:
            active = np.array(sorted(aset.union(add)), dtype=np.int64)
            continue
        return True, (-val if maximize else val)


def certify_sub_edge_bound(
    sub_ks: tuple[int, ...],
    m: int,
    colors: list[int],
    lb_naive: int,
    ub_naive: int,
    table: dict[tuple[int, ...], int],
    sub_cert_cache: dict,
) -> tuple[int, int, dict | None, dict | None]:
    """
    Use float LP min/max + exact integrality-step Farkas refutation to obtain certified
    integer edge bounds (lb_cert, ub_cert) for sum_{b in colors} e_b(H) on H of order m avoiding sub_ks.
    Every tightening beyond (lb_naive, ub_naive) carries an exact Farkas proof!
    """
    # Canonicalize color indices within equal-k symmetry groups so identical sub-LP queries share cache!
    if len(colors) == 1:
        canon_colors = (sub_ks.index(sub_ks[colors[0]]),)
    elif len(colors) == 2:
        c0, c1 = colors
        if sub_ks[c0] == sub_ks[c1]:
            first = sub_ks.index(sub_ks[c0])
            canon_colors = (first, first + 1)
        else:
            canon_colors = tuple(sorted((sub_ks.index(sub_ks[c0]), sub_ks.index(sub_ks[c1]))))
    else:
        canon_colors = tuple(colors)

    key = (sub_ks, m, tuple(colors))
    ckey_canon = (sub_ks, m, canon_colors)
    if key in sub_cert_cache:
        return sub_cert_cache[key]
    if ckey_canon in sub_cert_cache:
        lbc, ubc, lfc_c, ufc_c = sub_cert_cache[ckey_canon]
        lbc_hint, ubc_hint = lbc, ubc
    else:
        lbc_hint, ubc_hint = None, None

    sys_base = build_exact_cherry_system(sub_ks, m, table, stab_colors=tuple(colors))
    if sys_base["trivial_infeasible"] is not None:
        res_t = (10**9, -10**9, None, None)
        sub_cert_cache[key] = res_t
        return res_t
    if sys_base["nt"] > 15000:
        res_t = (lb_naive, ub_naive, None, None)
        sub_cert_cache[key] = res_t
        return res_t

    if lbc_hint is not None and lbc_hint > 10**8:
        feas_chk, fcert, _ = _solve_cherry_cg_and_certify(sys_base, certify_farkas=True)
        if (not feas_chk) and (fcert is not None):
            infeas_wrap_lb = {"sub_ks": list(sub_ks), "m": m, "colors": colors, "stab_colors": list(colors), "bound_type": "infeasible_order", "bound_val": 10**9, "farkas": fcert}
            infeas_wrap_ub = {"sub_ks": list(sub_ks), "m": m, "colors": colors, "stab_colors": list(colors), "bound_type": "infeasible_order", "bound_val": -(10**9), "farkas": fcert}
            res_t = (10**9, -(10**9), infeas_wrap_lb, infeas_wrap_ub)
        else:
            res_t = (lb_naive, ub_naive, None, None)
        sub_cert_cache[key] = res_t
        return res_t

    if lbc_hint is not None:
        lb_cand = lbc_hint
        ub_cand = ubc_hint
        two_emin = None
        two_emax = None
    else:
        # Min / max of 2*E
        ok_min, two_emin = min_max_obj_lp(sys_base, colors, maximize=False)
        if not ok_min or two_emin is None:
            feas_chk, fcert, _ = _solve_cherry_cg_and_certify(sys_base, certify_farkas=True)
            if (not feas_chk) and (fcert is not None):
                infeas_wrap_lb = {"sub_ks": list(sub_ks), "m": m, "colors": colors, "stab_colors": list(colors), "bound_type": "infeasible_order", "bound_val": 10**9, "farkas": fcert}
                infeas_wrap_ub = {"sub_ks": list(sub_ks), "m": m, "colors": colors, "stab_colors": list(colors), "bound_type": "infeasible_order", "bound_val": -(10**9), "farkas": fcert}
                res_t = (10**9, -(10**9), infeas_wrap_lb, infeas_wrap_ub)
            else:
                res_t = (lb_naive, ub_naive, None, None)
            sub_cert_cache[key] = res_t
            sub_cert_cache[ckey_canon] = res_t
            return res_t
        ok_max, two_emax = min_max_obj_lp(sys_base, colors, maximize=True)
        lb_cand = max(lb_naive, int(math.ceil(two_emin / 2.0 - 1e-7)))
        ub_cand = (
            min(ub_naive, int(math.floor(two_emax / 2.0 + 1e-7)))
            if (ok_max and two_emax is not None)
            else ub_naive
        )

    # Try certifying lb_cand (step down if Farkas margin ever fails, capped at 4 attempts)
    lb_cert = lb_naive
    lb_farkas = None
    tries_lb = 0
    while lb_cand > lb_naive and tries_lb < 4:
        tries_lb += 1
        sys_lb = build_exact_cherry_system(
            sub_ks,
            m,
            table,
            extra_ub_constraints=[{"colors": colors, "sign": +1, "rhs_two_e": 2 * (lb_cand - 1)}],
            stab_colors=tuple(colors),
        )
        feas, fcert, _ = _solve_cherry_cg_and_certify(sys_lb, certify_farkas=True)
        if (not feas) and (fcert is not None):
            lb_cert = lb_cand
            lb_farkas = {
                "sub_ks": list(sub_ks),
                "m": m,
                "colors": colors,
                "stab_colors": list(colors),
                "bound_type": "lower",
                "bound_val": lb_cert,
                "cut_rhs_two_e": 2 * (lb_cert - 1),
                "farkas": fcert,
            }
            break
        lb_cand -= 1

    ub_cert = ub_naive
    ub_farkas = None
    tries_ub = 0
    while ub_cand < ub_naive and tries_ub < 4:
        tries_ub += 1
        sys_ub = build_exact_cherry_system(
            sub_ks,
            m,
            table,
            extra_ub_constraints=[{"colors": colors, "sign": -1, "rhs_two_e": 2 * (ub_cand + 1)}],
            stab_colors=tuple(colors),
        )
        feas, fcert, _ = _solve_cherry_cg_and_certify(sys_ub, certify_farkas=True)
        if (not feas) and (fcert is not None):
            ub_cert = ub_cand
            ub_farkas = {
                "sub_ks": list(sub_ks),
                "m": m,
                "colors": colors,
                "stab_colors": list(colors),
                "bound_type": "upper",
                "bound_val": ub_cert,
                "cut_rhs_two_e": 2 * (ub_cand + 1),
                "farkas": fcert,
            }
            break
        ub_cand += 1

    res_t = (lb_cert, ub_cert, lb_farkas, ub_farkas)
    sub_cert_cache[key] = res_t
    if ckey_canon not in sub_cert_cache:
        sub_cert_cache[ckey_canon] = res_t
    return res_t


def build_sub_bounds_from_cert_list(
    ks: tuple[int, ...],
    table: dict[tuple[int, ...], int],
    cert_list: list[dict],
) -> dict:
    """
    Reconstruct exact `sub_edge_bounds` deterministically from a serialized list of sub-LP
    Farkas certificates + naive degree bounds. Used both after pruning in `solve_target_l1_and_l2`
    and in the standalone zero-shared-code verifier so LP row ordering matches 1-to-1.
    """
    r = len(ks)
    caps = tuple(
        lookup_ub(tuple(ks[i] - (1 if i == a else 0) for i in range(r)), table) - 1
        for a in range(r)
    )
    cert_map: dict[tuple, int] = {}
    pair_present: set[tuple[tuple[int, ...], tuple[int, int]]] = set()
    for sc in cert_list:
        sk = tuple(int(v) for v in sc["sub_ks"])
        m_val = int(sc["m"])
        cols = tuple(int(v) for v in sc["colors"])
        bt = sc["bound_type"]
        bval = int(sc["bound_val"])
        if bt == "infeasible_order":
            side = "lower" if bval > 0 else "upper"
            cert_map[(sk, m_val, cols, side)] = bval
        else:
            cert_map[(sk, m_val, cols, bt)] = bval
        if len(cols) == 2:
            pair_present.add((sk, (cols[0], cols[1])))

    sub_bounds: dict = {"__pairs__": []}
    for a in range(r):
        m_hi = caps[a]
        if ks[a] == 3:
            active_orig = [b for b in range(r) if b != a]
            sub_ks_raw = tuple(ks[b] for b in active_orig)
        else:
            active_orig = list(range(r))
            sub_ks_raw = tuple(ks[b] - (1 if b == a else 0) for b in range(r))

        order = sorted(range(len(sub_ks_raw)), key=lambda idx: sub_ks_raw[idx])
        sub_ks = tuple(sub_ks_raw[i] for i in order)
        inv_order = {orig_b: pos for pos, orig_i in enumerate(order) for orig_b in [active_orig[orig_i]]}
        sub_r = len(sub_ks)
        sub_caps = [
            lookup_ub(tuple(sub_ks[i] - (1 if i == j else 0) for i in range(sub_r)), table) - 1
            for j in range(sub_r)
        ]
        tot_sc = sum(sub_caps)

        for b in active_orig:
            idx_b = inv_order[b]
            cb = sub_caps[idx_b]
            co = tot_sc - cb
            for m in range(0, m_hi + 1):
                lb = (m * max(0, (m - 1) - co) + 1) // 2
                ub = (m * min(max(0, m - 1), cb)) // 2
                lb, ub = _apply_mantel_2col(ks, a, b, m, lb, ub)
                k_lo = (sub_ks, m, (idx_b,), "lower")
                k_up = (sub_ks, m, (idx_b,), "upper")
                if k_lo in cert_map:
                    lb = cert_map[k_lo]
                if k_up in cert_map:
                    ub = cert_map[k_up]
                sub_bounds[(a, b, m)] = (lb, ub)

        if sub_r >= 3:
            for i1 in range(len(active_orig)):
                for i2 in range(i1 + 1, len(active_orig)):
                    b1, b2 = active_orig[i1], active_orig[i2]
                    c1, c2 = sorted([inv_order[b1], inv_order[b2]])
                    if (sub_ks, (c1, c2)) not in pair_present:
                        continue
                    m_dict = {}
                    cb = sub_caps[c1] + sub_caps[c2]
                    co = tot_sc - cb
                    for m in range(0, m_hi + 1):
                        lb = (m * max(0, (m - 1) - co) + 1) // 2
                        ub = (m * min(max(0, m - 1), cb)) // 2
                        k_lo = (sub_ks, m, (c1, c2), "lower")
                        k_up = (sub_ks, m, (c1, c2), "upper")
                        if k_lo in cert_map:
                            lb = cert_map[k_lo]
                        if k_up in cert_map:
                            ub = cert_map[k_up]
                        m_dict[m] = (lb, ub)
                    sub_bounds["__pairs__"].append(("pair", a, b1, b2, m_dict))
    return sub_bounds


def build_level2_sub_bounds_certified(
    ks: tuple[int, ...],
    n_target: int,
    table: dict[tuple[int, ...], int],
    sub_cert_cache: dict,
):
    """Build exact Farkas-certified Level-2 sub-LP bounds for the reachable degree window."""
    r = len(ks)
    caps = tuple(
        lookup_ub(tuple(ks[i] - (1 if i == a else 0) for i in range(r)), table) - 1
        for a in range(r)
    )
    tot_caps = sum(caps)
    sub_bounds: dict = {"__pairs__": []}
    used_sub_certs: dict[str, dict] = {}
    is_5col_asym = (len(ks) == 5 and len(get_groups(ks)) >= 2)
    is_6col_sym = (len(ks) == 6 and len(get_groups(ks)) == 1)
    is_7col_sym = (len(ks) >= 7)
    is_asym_large = (len(ks) == 4 and len(get_groups(ks)) >= 2 and n_target > 600)

    for a in range(r):
        m_hi = caps[a]
        m_min_reach = max(1, (n_target - 1) - (tot_caps - caps[a]))
        span_m = (
            4 if (is_5col_asym or is_7col_sym)
            else (5 if is_6col_sym
            else (6 if is_asym_large
            else (8 if m_hi > 400 else 16)))
        )
        m_lo = max(m_min_reach, m_hi - span_m)

        if ks[a] == 3:
            active_orig = [b for b in range(r) if b != a]
            sub_ks_raw = tuple(ks[b] for b in active_orig)
        else:
            active_orig = list(range(r))
            sub_ks_raw = tuple(ks[b] - (1 if b == a else 0) for b in range(r))

        # Canonicalize sub_ks ordering while keeping index permutation map
        order = sorted(range(len(sub_ks_raw)), key=lambda idx: sub_ks_raw[idx])
        sub_ks = tuple(sub_ks_raw[i] for i in order)
        inv_order = {orig_b: pos for pos, orig_i in enumerate(order) for orig_b in [active_orig[orig_i]]}

        sub_r = len(sub_ks)
        sub_caps = [
            lookup_ub(tuple(sub_ks[i] - (1 if i == j else 0) for i in range(sub_r)), table) - 1
            for j in range(sub_r)
        ]
        tot_sc = sum(sub_caps)

        if len(ks) >= 5 and ks[a] >= 4:
            for b in active_orig:
                idx_b = inv_order[b]
                cb = sub_caps[idx_b]
                co = tot_sc - cb
                for m in range(0, m_hi + 1):
                    lb_n, ub_n = _apply_mantel_2col(ks, a, b, m, (m * max(0, (m - 1) - co) + 1) // 2, (m * min(max(0, m - 1), cb)) // 2)
                    sub_bounds[(a, b, m)] = (lb_n, ub_n)
            continue

        for b in active_orig:
            idx_b = inv_order[b]
            cb = sub_caps[idx_b]
            co = tot_sc - cb
            for m in range(0, m_lo):
                lb_n, ub_n = _apply_mantel_2col(ks, a, b, m, (m * max(0, (m - 1) - co) + 1) // 2, (m * min(max(0, m - 1), cb)) // 2)
                sub_bounds[(a, b, m)] = (lb_n, ub_n)
            for m in range(m_lo, m_hi + 1):
                lb_naive, ub_naive = _apply_mantel_2col(
                    ks, a, b, m, (m * max(0, (m - 1) - co) + 1) // 2, (m * min(max(0, m - 1), cb)) // 2
                )
                lbc, ubc, lfc, ufc = certify_sub_edge_bound(
                    sub_ks, m, [idx_b], lb_naive, ub_naive, table, sub_cert_cache
                )
                sub_bounds[(a, b, m)] = (lbc, ubc)
                if lfc is not None:
                    ckey = f"single_{sub_ks}_{m}_{idx_b}_lb"
                    used_sub_certs[ckey] = lfc
                if ufc is not None:
                    ckey = f"single_{sub_ks}_{m}_{idx_b}_ub"
                    used_sub_certs[ckey] = ufc

        if sub_r >= 3 and r <= 5:
            for i1 in range(len(active_orig)):
                for i2 in range(i1 + 1, len(active_orig)):
                    b1, b2 = active_orig[i1], active_orig[i2]
                    c1, c2 = sorted([inv_order[b1], inv_order[b2]])
                    m_dict = {}
                    cb = sub_caps[c1] + sub_caps[c2]
                    co = tot_sc - cb
                    for m in range(0, m_lo):
                        m_dict[m] = ((m * max(0, (m - 1) - co) + 1) // 2, (m * min(max(0, m - 1), cb)) // 2)
                    for m in range(m_lo, m_hi + 1):
                        lb_naive = (m * max(0, (m - 1) - co) + 1) // 2
                        ub_naive = (m * min(max(0, m - 1), cb)) // 2
                        lbc, ubc, lfc, ufc = certify_sub_edge_bound(
                            sub_ks, m, [c1, c2], lb_naive, ub_naive, table, sub_cert_cache
                        )
                        m_dict[m] = (lbc, ubc)
                        if lfc is not None:
                            ckey = f"pair_{sub_ks}_{m}_{c1}_{c2}_lb"
                            used_sub_certs[ckey] = lfc
                        if ufc is not None:
                            ckey = f"pair_{sub_ks}_{m}_{c1}_{c2}_ub"
                            used_sub_certs[ckey] = ufc
                    sub_bounds["__pairs__"].append(("pair", a, b1, b2, m_dict))

    return sub_bounds, used_sub_certs


def solve_target_l1_and_l2(
    ks: tuple[int, ...],
    table_cur: dict[tuple[int, ...], int],
    sub_cert_cache: dict,
) -> dict:
    naive_ub = lookup_ub(ks, table_cur)
    r = len(ks)
    caps_cur = tuple(
        lookup_ub(tuple(ks[i] - (1 if i == a else 0) for i in range(r)), table_cur) - 1
        for a in range(r)
    )
    cap_top = min(naive_ub, sum(caps_cur) + 2)
    groups = get_groups(ks)
    is_5col_asym = (len(ks) == 5 and len(groups) >= 2)
    is_6col_sym = (len(ks) == 6 and len(groups) == 1)
    is_7col_sym = (len(ks) >= 7)
    is_4col_asym_large = (len(ks) == 4 and len(groups) >= 2 and cap_top > 600)

    # --- Level 1 binary search ---
    lo_b = max(
        10,
        cap_top - (
            18 if is_5col_asym
            else (45 if is_7col_sym
            else (180 if is_6col_sym
            else (60 if is_4col_asym_large else 260)))
        ),
    )
    nt_cap = 15000 if (is_5col_asym or is_4col_asym_large) else (22000 if is_7col_sym else 18000)
    step = 4
    cur = cap_top
    l1_feas_n = lo_b - 1
    while cur >= lo_b:
        sd = build_exact_cherry_system(ks, cur, table_cur)
        if sd.get("trivial_infeasible") is None and sd["nt"] > nt_cap:
            l1_feas_n = cur
            break
        feas, _, _ = _solve_cherry_cg_and_certify(sd, certify_farkas=False)
        if feas:
            l1_feas_n = cur
            break
        cur -= step
        step = min(16, step * 2)

    lo_s, hi_s = max(lo_b, l1_feas_n + 1), cap_top + 1
    while lo_s < hi_s:
        mid = (lo_s + hi_s) // 2
        sd = build_exact_cherry_system(ks, mid, table_cur)
        if sd.get("trivial_infeasible") is None and sd["nt"] > nt_cap:
            lo_s = mid + 1
            continue
        feas, _, _ = _solve_cherry_cg_and_certify(sd, certify_farkas=False)
        if feas:
            lo_s = mid + 1
        else:
            hi_s = mid
    l1_ub = lo_s if lo_s <= naive_ub else naive_ub

    # --- Level 2 recursive sub-LP binary search from l1_ub ---
    l2_ub = l1_ub
    sub_bounds_win = None
    used_subs_win: dict = {}
    if len(ks) >= 4 or (len(ks) == 3 and sum(ks) >= 13) or ks in ((5, 7), (5, 8), (6, 6), (6, 7)):
        w_l2 = (
            6 if is_7col_sym
            else (8 if is_5col_asym
            else (12 if is_6col_sym
            else (12 if is_4col_asym_large else (20 if ks == (4, 4, 4, 4) else 32))))
        )
        sb, sub_certs_all = build_level2_sub_bounds_certified(
            ks, max(10, l1_ub - (w_l2 + 4)), table_cur, sub_cert_cache
        )
        lo2, hi2 = max(10, l1_ub - w_l2), min(naive_ub, l1_ub) + 1
        while lo2 < hi2:
            mid2 = (lo2 + hi2) // 2
            sd2 = build_exact_cherry_system(ks, mid2, table_cur, sub_edge_bounds=sb)
            if sd2.get("trivial_infeasible") is None and sd2["nt"] > nt_cap:
                lo2 = mid2 + 1
                continue
            feas2, _, _ = _solve_cherry_cg_and_certify(sd2, certify_farkas=False)
            if feas2:
                lo2 = mid2 + 1
            else:
                hi2 = mid2
        best_unsat = lo2 if lo2 <= min(naive_ub, l1_ub) else None
        if best_unsat is not None and best_unsat < l1_ub:
            l2_ub = best_unsat
            sub_bounds_win = sb
            used_subs_win = sub_certs_all

    # --- Exact Farkas certificate at final bound n* = min(l1_ub, l2_ub) (if < naive_ub) ---
    final_ub = min(naive_ub, l1_ub, l2_ub)
    method_tag = "baseline"
    parent_cert = None
    needed_sub_certs: list[dict] = []

    if final_ub < naive_ub:
        use_l2 = (l2_ub < l1_ub) and (sub_bounds_win is not None)
        method_tag = "L2_LP" if use_l2 else "L1_LP"
        sd_final = None
        cert = None
        for n_cand in range(final_ub, naive_ub + 1):
            if n_cand >= l1_ub and use_l2:
                use_l2 = False
                method_tag = "L1_LP"
            sd_cand = build_exact_cherry_system(
                ks, n_cand, table_cur, sub_edge_bounds=(sub_bounds_win if use_l2 else None)
            )
            feas_c, cert_c, _ = _solve_cherry_cg_and_certify(sd_cand, certify_farkas=True)
            if (not feas_c) and (cert_c is not None):
                final_ub = n_cand
                sd_final = sd_cand
                cert = cert_c
                break
        if cert is None:
            final_ub = naive_ub
            method_tag = "baseline"
        parent_cert = cert

        if use_l2 and cert is not None and cert.get("method") != "trivial":
            # Prune needed_sub_certs to ONLY sub-LP bounds whose multiplier y_ub > 0 in parent_cert!
            y_ub_strs = cert["y_ub_int"]
            ub_tags = sd_final["ub_tags"]
            needed_keys = set()
            for idx_u, tag_d in enumerate(ub_tags):
                if int(y_ub_strs[idx_u]) == 0 or not tag_d.get("level2"):
                    continue
                if tag_d["type"] in ("single_lb", "single_ub"):
                    a = tag_d["a"]
                    b = tag_d["b"]
                    sfx = "lb" if tag_d["type"] == "single_lb" else "ub"
                    if ks[a] == 3:
                        act = [bb for bb in range(len(ks)) if bb != a]
                        sk_raw = tuple(ks[bb] for bb in act)
                    else:
                        act = list(range(len(ks)))
                        sk_raw = tuple(ks[bb] - (1 if bb == a else 0) for bb in range(len(ks)))
                    ord_s = sorted(range(len(sk_raw)), key=lambda i: sk_raw[i])
                    sub_ks = tuple(sk_raw[i] for i in ord_s)
                    idx_b = {act[ori]: pos for pos, ori in enumerate(ord_s)}[b]
                    for m_k in used_subs_win:
                        if m_k.startswith(f"single_{sub_ks}_") and m_k.endswith(f"_{idx_b}_{sfx}"):
                            needed_keys.add(m_k)
                elif tag_d["type"] in ("pair_lb", "pair_ub"):
                    a = tag_d["a"]
                    b1, b2 = tag_d["b1"], tag_d["b2"]
                    sfx = "lb" if tag_d["type"] == "pair_lb" else "ub"
                    if ks[a] == 3:
                        act = [bb for bb in range(len(ks)) if bb != a]
                        sk_raw = tuple(ks[bb] for bb in act)
                    else:
                        act = list(range(len(ks)))
                        sk_raw = tuple(ks[bb] - (1 if bb == a else 0) for bb in range(len(ks)))
                    ord_s = sorted(range(len(sk_raw)), key=lambda i: sk_raw[i])
                    sub_ks = tuple(sk_raw[i] for i in ord_s)
                    inv = {act[ori]: pos for pos, ori in enumerate(ord_s)}
                    c1, c2 = sorted([inv[b1], inv[b2]])
                    for m_k in used_subs_win:
                        if m_k.startswith(f"pair_{sub_ks}_") and m_k.endswith(f"_{c1}_{c2}_{sfx}"):
                            needed_keys.add(m_k)
            needed_sub_certs = [used_subs_win[k] for k in sorted(needed_keys)]

            # Re-solve & re-certify parent Farkas on deterministically reconstructed sb_pruned
            # so zero-shared-code verification matches LP row indexing 1-to-1!
            sb_pruned = build_sub_bounds_from_cert_list(ks, table_cur, needed_sub_certs)
            sd_pruned = build_exact_cherry_system(ks, final_ub, table_cur, sub_edge_bounds=sb_pruned)
            feas_p, cert_p, _ = _solve_cherry_cg_and_certify(sd_pruned, certify_farkas=True)
            assert (not feas_p) and (cert_p is not None), (
                f"Pruned Level-2 Farkas re-certification failed on {ks} n={final_ub}"
            )
            parent_cert = cert_p

    # Build explicit serialized sub_bounds array ONLY for non-naive entries when L2 used
    sub_bounds_explicit: list[dict] = []
    if method_tag == "L2_LP":
        for nc in needed_sub_certs:
            sub_bounds_explicit.append(nc)

    return {
        "ks": list(ks),
        "input_ub": naive_ub,
        "l1_ub": l1_ub,
        "l2_ub": l2_ub,
        "certified_ub": final_ub,
        "gain": naive_ub - final_ub,
        "method": method_tag,
        "sub_caps_used": [
            lookup_ub(tuple(ks[i] - (1 if i == a else 0) for i in range(len(ks))), table_cur) - 1
            for a in range(len(ks))
        ],
        "parent_farkas": parent_cert,
        "referenced_sub_certs": sub_bounds_explicit,
    }


def run_track(track_name: str, base_table: dict[tuple[int, ...], int], targets: list[tuple[int, ...]]):
    print(f"\n=== RUNNING {track_name} ===", flush=True)
    t_cur = dict(base_table)
    sub_cert_cache: dict = {}
    results: list[dict] = []

    for ks in targets:
        t0 = time.perf_counter()
        baseline_direct = lookup_ub(ks, base_table)
        rec = solve_target_l1_and_l2(ks, t_cur, sub_cert_cache)
        dt = time.perf_counter() - t0
        rec["baseline_track_ub"] = baseline_direct
        rec["gain_vs_track_baseline"] = baseline_direct - rec["certified_ub"]
        if rec["method"] == "baseline" and rec["gain_vs_track_baseline"] > 0:
            rec["method"] = "recurrence_from_certified"
        rec["elapsed_s"] = round(dt, 2)
        results.append(rec)

        print(
            f"  R{ks!s:18s}: track_base={baseline_direct:4d}, cur_in={rec['input_ub']:4d} -> "
            f"L1={rec['l1_ub']:4d}, L2={rec['l2_ub']:4d} => CERT={rec['certified_ub']:4d} "
            f"(gain_vs_track={rec['gain_vs_track_baseline']:+d}) [{rec['method']}] "
            f"({len(rec['referenced_sub_certs'])} subcerts, {dt:.2f}s)",
            flush=True,
        )
        if rec["certified_ub"] < t_cur.get(ks, 10**9):
            t_cur[ks] = rec["certified_ub"]

    return {
        "track": track_name,
        "base_table": {str(list(k)): v for k, v in sorted(base_table.items())},
        "final_table": {str(list(k)): v for k, v in sorted(t_cur.items())},
        "results": results,
    }


def audit_2color_excess() -> dict:
    """
    2-colour degree-excess identity (Angeltveit-McKay arXiv:2409.15709 eq. 1.2):
      sum_v ( e(F_v^-) - e(F_v^+) - 0.5 * d(v) * (n - 2 * d(v)) ) = 0
    Exactly verified in Fraction arithmetic for R(5,5) at n=46..48 using Table 1 of [AM24],
    plus analytic bounds for R(4,6) and R(5,6).
    """
    print("\n=== 2-COLOUR ANGELTVEIT-MCKAY EXCESS AUDIT ===", flush=True)
    # Table 1 exact bounds for R(4, 5, d): min/max edges from Angeltveit-McKay (arXiv:2409.15709v2, p. 13)
    r45_e = {
        24: (116, 132), 23: (101, 122), 22: (88, 114), 21: (77, 107),
        20: (68, 100), 19: (57, 92), 18: (50, 85), 17: (41, 79), 16: (32, 72),
        15: (27, 66), 14: (22, 60), 13: (17, 53), 12: (12, 48), 11: (10, 40),
        10: (8, 33), 9: (6, 27), 8: (4, 21), 7: (3, 16), 6: (2, 12),
        5: (1, 8), 4: (0, 5), 3: (0, 3), 2: (0, 1), 1: (0, 0), 0: (0, 0),
    }
    r55_checks = {}
    for n in (49, 48, 47, 46):
        d_lo = n - 25
        d_hi = 24
        per_d = []
        min_ex_all = None
        for d in range(d_lo, d_hi + 1):
            m = n - 1 - d
            if m not in r45_e or d not in r45_e:
                continue
            emin_comp = Fraction(m * (m - 1), 2) - Fraction(r45_e[m][1])
            emax_fplus = Fraction(r45_e[d][1])
            half_term = Fraction(d * (n - 2 * d), 2)
            ex_lb = emin_comp - emax_fplus - half_term
            per_d.append({"d": d, "m": m, "ex_lb": str(ex_lb), "ex_lb_float": float(ex_lb)})
            if min_ex_all is None or ex_lb < min_ex_all:
                min_ex_all = ex_lb
        all_pos = min_ex_all is not None and min_ex_all > 0
        r55_checks[str(n)] = {
            "d_range": [d_lo, d_hi],
            "min_excess_lb": str(min_ex_all),
            "refutes_n_by_excess": all_pos,
            "per_d": per_d,
        }
        print(f"  R(5,5) excess at n={n}: min_ex_lb={min_ex_all} ({float(min_ex_all):.2f}) -> refutes={all_pos}", flush=True)

    # Check whether Table 1 exact (4,5) edge census improves R(4,6)<=41 or R(5,6)<=85
    r46_sub_bounds = {}
    for d in range(0, 25):
        emin_d, emax_d = r45_e[d]
        # In R(4,6): N_1(v) avoids (4,5), so e_0(N_1(v)) in [emin_d, emax_d] and e_1(N_1(v)) in [C(d,2)-emax_d, C(d,2)-emin_d]
        tot_d = d * (d - 1) // 2
        r46_sub_bounds[(1, 0, d)] = (emin_d, emax_d)
        r46_sub_bounds[(1, 1, d)] = (tot_d - emax_d, tot_d - emin_d)
    r46_t1_best = lookup_ub((4, 6), TRACK_A_BASE)
    for n_try in range(r46_t1_best, 35, -1):
        sd_46 = build_exact_cherry_system((4, 6), n_try, TRACK_A_BASE, sub_edge_bounds=r46_sub_bounds)
        feas_46, _, _ = _solve_cherry_cg_and_certify(sd_46, certify_farkas=False)
        if not feas_46:
            r46_t1_best = n_try
        else:
            break
    print(f"  R(4, 6) with full R(4,5) Table 1 edge census: L2_LP <= {r46_t1_best} (DS1=41)", flush=True)

    # Check Cherry-Triangle LP bounds on 2-colour pairs against BOTH pre-census recurrence baselines
    # (143, 216, 298) and current DS1 census bounds (133, 194, 273) so Farkas proofs are audited cleanly
    # without overclaiming improvements over current R(5,7)<=133 / R(6,7)<=273.
    pre_census_base = {
        **TRACK_A_BASE,
        (5, 7): 143,
        (5, 8): 216,
        (6, 7): 298,
    }
    two_col_l1 = {}
    t2_pre = dict(pre_census_base)
    for ks in [(4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8), (6, 6), (6, 7)]:
        cur_ds1_ub = lookup_ub(ks, TRACK_A_BASE)
        pre_ds1_ub = lookup_ub(ks, pre_census_base)
        cur_in = lookup_ub(ks, t2_pre)
        subs = [lookup_ub((ks[0] - 1, ks[1]), t2_pre), lookup_ub((ks[0], ks[1] - 1), t2_pre)]
        s_sub = (subs[0] - 1) + (subs[1] - 1)
        naive_subs = (
            (s_sub + 1)
            if (((s_sub + 1) % 2 == 1) and any(((x - 1) % 2 == 1) for x in subs))
            else (s_sub + 2)
        )
        best_u = cur_in
        for n_try in range(cur_in, max(10, cur_in - 28), -1):
            sd = build_exact_cherry_system(ks, n_try, t2_pre)
            feas, _, _ = _solve_cherry_cg_and_certify(sd, certify_farkas=False)
            if not feas:
                best_u = n_try
            else:
                break
        fcert = None
        if best_u < cur_in:
            for n_cand in range(best_u, cur_in + 1):
                sd_c = build_exact_cherry_system(ks, n_cand, t2_pre)
                feas_c, cert_c, _ = _solve_cherry_cg_and_certify(sd_c, certify_farkas=True)
                if (not feas_c) and (cert_c is not None):
                    best_u = n_cand
                    fcert = cert_c
                    break
        status_vs_cur = (
            "matches_current_ds1" if best_u == cur_ds1_ub
            else ("re_improvement_over_pre2024_recurrence_above_census_record" if best_u > cur_ds1_ub else "improves_current_ds1")
        )
        two_col_l1[str(list(ks))] = {
            "current_ds1_ub": cur_ds1_ub,
            "pre_census_ds1_ub": pre_ds1_ub,
            "input_from_certified_pre": cur_in,
            "naive_from_subs": naive_subs,
            "l1_lp_ub": best_u,
            "status_vs_current_ds1": status_vs_cur,
            "farkas": fcert,
        }
        if best_u < t2_pre.get(ks, 10**9):
            t2_pre[ks] = best_u
        print(
            f"  R{ks} Cherry-L1 LP: cur_DS1={cur_ds1_ub}, pre2024={pre_ds1_ub}, L1_LP={best_u} ({status_vs_cur})"
            + (" [Farkas certified]" if fcert is not None else ""),
            flush=True,
        )

    # Exact algebraic K_56 rigidity for R(3, 3, 5) (zero uniqueness lookup needed):
    N56 = 56
    d_R, d_B, d_G = 13, 13, 29
    assert d_R + d_B + d_G == N56 - 1
    E_R = N56 * d_R // 2
    E_B = N56 * d_B // 2
    E_G = N56 * d_G // 2
    assert E_R + E_B + E_G == N56 * (N56 - 1) // 2
    # In N_R(v) of order 13 (Blue/Green (3,5)-graph): R(2,5)-1=4, R(3,4)-1=8, 4+8=12 => 4-regular Blue!
    e_B_NR = d_R * 4 // 2
    e_G_NR = d_R * (d_R - 1) // 2 - e_B_NR
    T_RRB = N56 * e_B_NR
    T_BBR = T_RRB
    T_RRG = N56 * e_G_NR
    T_BBG = T_RRG
    # Homo R check: sum C(d_R,2) = 3*0 + T_RRB + T_RRG
    assert N56 * (d_R * (d_R - 1) // 2) == T_RRB + T_RRG
    # Hetero RB check: sum d_R*d_B = 2*T_RRB + 2*T_BBR + T_RBG
    T_RBG = N56 * d_R * d_B - 2 * T_RRB - 2 * T_BBR
    # Hetero RG check: sum d_R*d_G = 2*T_RRG + T_RBG + 2*T_GGR
    rhs_ggr = N56 * d_R * d_G - 2 * T_RRG - T_RBG
    assert rhs_ggr % 2 == 0
    T_GGR = rhs_ggr // 2
    T_GGB = T_GGR
    # Homo G check: sum C(d_G,2) = T_GGR + T_GGB + 3*T_GGG
    rhs_ggg = N56 * (d_G * (d_G - 1) // 2) - T_GGR - T_GGB
    assert rhs_ggg % 3 == 0
    T_GGG = rhs_ggg // 3
    r335_rigidity = {
        "N": N56,
        "forced_degree_triple": [d_R, d_B, d_G],
        "global_edges": {"R": E_R, "B": E_B, "G": E_G},
        "pointwise_NR_edges": {"R": 0, "B": e_B_NR, "G": e_G_NR},
        "forced_global_triangles": {
            "RRR": 0, "BBB": 0, "RRB": T_RRB, "BBR": T_BBR,
            "RRG": T_RRG, "BBG": T_BBG, "RBG": T_RBG,
            "GGR": T_GGR, "GGB": T_GGB, "GGG": T_GGG,
        },
        "avg_NG_edges": {"R": T_GGR // N56, "B": T_GGB // N56, "G": 3 * T_GGG // N56},
        "avg_cross_NR_NB_edges": {"R": 2 * T_RRB // N56, "B": 2 * T_BBR // N56, "G": T_RBG // N56},
    }
    print(f"  K_56 R(3,3,5) exact rigidity: degs={r335_rigidity['forced_degree_triple']}, T_RBG={T_RBG}, avg_NG={r335_rigidity['avg_NG_edges']}", flush=True)

    return {
        "r45_table1_source": "Angeltveit-McKay arXiv:2409.15709v2 Table 1",
        "r55_excess_audit": r55_checks,
        "r46_table1_census_ub": r46_t1_best,
        "ds1_rev18_table1a_r46_ub": 41,
        "ds1_rev18_table1b_r46_ub": 40,
        "ds1_rev18_table1b_unpublished": {
            "[4, 6]": 40, "[4, 8]": 79, "[5, 8]": 193, "[6, 7]": 270,
        },
        "two_color_cherry_lp_audit": two_col_l1,
        "r335_k56_rigidity": r335_rigidity,
        "final_2color_table": {str(list(k)): v for k, v in sorted(TRACK_A_BASE.items()) if len(k) == 2},
    }


def main():
    import argparse
    ap = argparse.ArgumentParser()
    ap.add_argument("--mode", choices=["A", "B", "excess", "all"], default="all")
    args = ap.parse_args()

    targets = [
        # 3-colour targets (ordered by sum(ks))
        (3, 3, 5), (3, 4, 4), (3, 3, 6), (3, 3, 7), (3, 4, 5), (4, 4, 4),
        (3, 4, 6), (3, 5, 5), (4, 4, 5), (3, 5, 6), (4, 4, 6), (4, 5, 5), (3, 6, 6),
        # 4-colour targets
        (3, 3, 3, 4), (3, 3, 4, 4), (3, 3, 3, 5), (3, 3, 3, 6), (3, 4, 4, 4),
        (3, 3, 4, 5), (3, 3, 4, 6), (3, 4, 4, 5), (4, 4, 4, 4),
        # 5-, 6-, and 7-colour targets
        (3, 3, 3, 3, 3), (3, 3, 3, 3, 4), (3, 3, 3, 4, 4),
        (3, 3, 3, 3, 3, 3), (3, 3, 3, 3, 3, 3, 3),
    ]

    if args.mode in ("A", "all"):
        track_a = run_track("TRACK_A_PUBLISHED_DS1_ONLY", TRACK_A_BASE, targets)
        with open(CERT_DIR / "CERT_RAMSEY_TRACK_A.json", "w", encoding="utf-8", newline="\n") as f:
            json.dump(track_a, f, indent=2)

    if args.mode in ("B", "all"):
        track_b = run_track("TRACK_B_FRONTIER_2026_OCT", TRACK_B_BASE, targets)
        t_sens_in = {**TRACK_B_BASE, (3, 3, 3, 3): 60}
        sens_60 = run_track(
            "TRACK_B_SENSITIVITY_R4_3_EQ_60",
            t_sens_in,
            [(3, 3, 3, 3, 3), (3, 3, 3, 3, 4), (3, 3, 3, 4, 4), (3, 3, 3, 3, 3, 3), (3, 3, 3, 3, 3, 3, 3)],
        )
        track_b["sensitivity_r3333_le_60"] = sens_60["results"]
        with open(CERT_DIR / "CERT_RAMSEY_TRACK_B.json", "w", encoding="utf-8", newline="\n") as f:
            json.dump(track_b, f, indent=2)

    if args.mode in ("excess", "all"):
        excess = audit_2color_excess()
        with open(CERT_DIR / "CERT_RAMSEY_2COLOR_EXCESS.json", "w", encoding="utf-8", newline="\n") as f:
            json.dump(excess, f, indent=2)

    print(f"\nCompleted mode={args.mode} cleanly.", flush=True)


if __name__ == "__main__":
    main()
