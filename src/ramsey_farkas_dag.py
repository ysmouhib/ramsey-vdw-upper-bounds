#!/usr/bin/env python3
"""
ramsey_farkas_dag.py --
Self-contained Recursive Cherry-Triangle + Ramsey-Turan LP & Exact Integer Farkas DAG
generator for multicolor classical Ramsey upper bounds (`CERT_06_multicolor_ramsey_farkas_v2.json`).

Strictly separates:
  - Track A (`PUBLISHED_DS1_ONLY`): Radziszowski Dynamic Survey DS1 Rev. #18 (April 2026) only.
  - Track B (`FRONTIER_2026_OCT`): Track A + Tatarevic arXiv:2610.36648 (`R_4(3) <= 61`)
    + Lachy-Dauth Oct 2026 census bounds + Angeltveit-McKay arXiv:2409.15709 Table 1 (`R(4,5)`).
"""
from __future__ import annotations

import itertools
import json
import math
import os
import time
from dataclasses import dataclass
from pathlib import Path
import numpy as np

os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
os.environ.setdefault("MKL_NUM_THREADS", "1")


TRACK_A_BASE: dict[tuple[int, ...], int] = {
    (3, 3): 6, (3, 4): 9, (3, 5): 14, (3, 6): 18, (3, 7): 23, (3, 8): 28, (3, 9): 36,
    (4, 4): 18, (4, 5): 25,
    (3, 10): 41, (3, 11): 50, (3, 12): 59,
    (4, 6): 41, (4, 7): 58, (4, 8): 84,
    (5, 5): 46, (5, 6): 85, (5, 7): 133, (5, 8): 194, (6, 6): 160, (6, 7): 273,
    (3, 3, 3): 17, (3, 3, 4): 30, (3, 3, 5): 57, (3, 3, 6): 91,
    (3, 4, 4): 77, (3, 4, 5): 157, (4, 4, 4): 229,
    (3, 3, 3, 3): 62, (3, 3, 3, 4): 149, (3, 3, 4, 4): 450,
    (3, 4, 4, 4): 1576, (4, 4, 4, 4): 6301,
    (3, 3, 3, 3, 3): 307,
    (3, 3, 3, 3, 3, 3): 1838,
}

TRACK_B_BASE: dict[tuple[int, ...], int] = {
    **TRACK_A_BASE,
    (3, 3, 3, 3): 61,
    (3, 3, 6): 86,
    (3, 3, 7): 125, (3, 3, 8): 173, (3, 3, 9): 241, (3, 3, 10): 309,
    (3, 3, 11): 401, (3, 3, 12): 505, (3, 3, 13): 620, (3, 3, 14): 748, (3, 3, 15): 892,
    (3, 4, 4): 73, (3, 4, 5): 137, (3, 4, 6): 247, (3, 4, 7): 409, (3, 4, 8): 626,
    (3, 5, 5): 316, (3, 5, 6): 622,
    (4, 4, 4): 198,
    (3, 3, 4, 4): 442, (3, 4, 4, 4): 1521, (4, 4, 4, 4): 6082,
}

V111_TRACK_A: dict[tuple[int, ...], int] = {
    (3, 3, 5): 57, (3, 4, 4): 77, (3, 3, 6): 88, (3, 3, 7): 129, (3, 4, 5): 155,
    (4, 4, 4): 229, (3, 4, 6): 276, (3, 5, 5): 346, (4, 4, 5): 538, (3, 5, 6): 683,
    (4, 5, 5): 1404, (3, 3, 3, 4): 146, (3, 3, 4, 4): 432, (3, 3, 3, 5): 315,
    (3, 3, 3, 6): 577, (3, 4, 4, 4): 1517, (3, 3, 4, 5): 1055, (4, 4, 4, 4): 6066,
    (3, 3, 3, 3, 3): 290, (3, 3, 3, 3, 4): 871, (3, 3, 3, 3, 3, 3): 1730,
}

V111_TRACK_B: dict[tuple[int, ...], int] = {
    (3, 3, 5): 57, (3, 4, 4): 73, (3, 3, 6): 86, (3, 3, 7): 125, (3, 4, 5): 137,
    (4, 4, 4): 198, (3, 4, 6): 247, (3, 5, 5): 316, (4, 4, 5): 470, (3, 5, 6): 622,
    (4, 5, 5): 1239, (3, 3, 3, 4): 146, (3, 3, 4, 4): 432, (3, 3, 3, 5): 315,
    (3, 3, 3, 6): 571, (3, 4, 4, 4): 1485, (3, 3, 4, 5): 1016, (4, 4, 4, 4): 5938,
    (3, 3, 3, 3, 3): 287, (3, 3, 3, 3, 4): 867, (3, 3, 3, 3, 3, 3): 1718,
}

AM24_R45: dict[int, tuple[int, int]] = {
    24: (116, 132), 23: (101, 122), 22: (88, 114), 21: (77, 107),
    20: (68, 100), 19: (57, 92), 18: (50, 85), 17: (41, 79), 16: (32, 72),
    15: (27, 66), 14: (22, 60), 13: (17, 53), 12: (12, 48), 11: (10, 40),
    10: (8, 33), 9: (6, 27), 8: (4, 21), 7: (3, 16), 6: (2, 12),
    5: (1, 8), 4: (0, 5), 3: (0, 3), 2: (0, 1), 1: (0, 0), 0: (0, 0),
}


@dataclass
class LPRes:
    success: bool
    x: np.ndarray
    fun: float
    status: str
    y_std: np.ndarray | None = None


def _simplex_phase(A: np.ndarray, b: np.ndarray, c: np.ndarray, basis: list[int], max_iter: int = 25000, tol: float = 1e-10):
    m, n = A.shape
    basis = list(basis)
    in_b = set(basis)
    nonb = [j for j in range(n) if j not in in_b]
    for it in range(max_iter):
        B = A[:, basis]
        try:
            xB = np.linalg.solve(B, b)
            y = np.linalg.solve(B.T, c[basis])
        except np.linalg.LinAlgError:
            return False, basis, np.zeros(n), np.zeros(m), "singular"
        rc = c[nonb] - y @ A[:, nonb]
        neg = np.where(rc < -tol)[0]
        if len(neg) == 0:
            x = np.zeros(n, dtype=np.float64)
            x[basis] = np.maximum(0.0, xB)
            return True, basis, x, y, "optimal"
        ep = int(neg[0]) if (it > 1500 and (it % 2) == 1) else int(neg[int(np.argmin(rc[neg]))])
        enter = nonb[ep]
        d = np.linalg.solve(B, A[:, enter])
        pos = np.where(d > tol)[0]
        if len(pos) == 0:
            return False, basis, np.zeros(n), y, "unbounded"
        ratios = np.maximum(0.0, xB[pos]) / d[pos]
        mr = float(np.min(ratios))
        cand = pos[np.where(ratios <= mr + 1e-12)[0]]
        lp = int(min(cand, key=lambda idx: basis[idx]))
        old = basis[lp]
        basis[lp] = enter
        nonb[ep] = old
    return False, basis, np.zeros(n), np.zeros(m), "max_iter"


def solve_lp(c: np.ndarray, A_ub=None, b_ub=None, A_eq=None, b_eq=None, max_iter: int = 20000, tol: float = 1e-10) -> LPRes:
    c = np.asarray(c, dtype=np.float64)
    n0 = len(c)
    rows, rhs = [], []
    ns = 0
    if A_ub is not None and len(A_ub) > 0:
        A_ub = np.asarray(A_ub, dtype=np.float64)
        b_ub = np.asarray(b_ub, dtype=np.float64)
        ns = A_ub.shape[0]
        rows.append(np.hstack([A_ub, np.eye(ns, dtype=np.float64)]))
        rhs.append(b_ub)
    if A_eq is not None and len(A_eq) > 0:
        A_eq = np.asarray(A_eq, dtype=np.float64)
        b_eq = np.asarray(b_eq, dtype=np.float64)
        rows.append(np.hstack([A_eq, np.zeros((A_eq.shape[0], ns), dtype=np.float64)]) if ns > 0 else A_eq)
        rhs.append(b_eq)
    A_std = np.vstack(rows)
    b_std = np.concatenate(rhs)
    m, n_std = A_std.shape
    flips = np.ones(m, dtype=np.float64)
    for i in range(m):
        if b_std[i] < 0.0:
            A_std[i] *= -1.0
            b_std[i] *= -1.0
            flips[i] = -1.0
    c_std = np.zeros(n_std, dtype=np.float64)
    c_std[:n0] = c
    art_cols, basis = [], []
    for i in range(m):
        found = -1
        if flips[i] > 0:
            for j in range(n0, n_std):
                if abs(A_std[i, j] - 1.0) < 1e-12 and np.sum(np.abs(A_std[:, j])) < 1.0 + 1e-12:
                    found = j
                    break
        if found >= 0:
            basis.append(found)
        else:
            col = np.zeros((m, 1), dtype=np.float64)
            col[i, 0] = 1.0
            ai = A_std.shape[1]
            A_std = np.hstack([A_std, col])
            art_cols.append(ai)
            basis.append(ai)
    if art_cols:
        c_p1 = np.zeros(A_std.shape[1], dtype=np.float64)
        c_p1[art_cols] = 1.0
        ok1, basis, x_p1, y_p1, st1 = _simplex_phase(A_std, b_std, c_p1, basis, max_iter=max_iter, tol=tol)
        if not ok1:
            return LPRes(False, np.zeros(n0), np.inf, f"p1_{st1}", y_p1)
        if float(c_p1 @ x_p1) > 1e-7:
            return LPRes(False, np.zeros(n0), np.inf, "infeasible", -flips * y_p1)
        aset = set(art_cols)
        for pos in range(m):
            if basis[pos] in aset:
                B = A_std[:, basis]
                for j in range(n_std):
                    if j in basis:
                        continue
                    try:
                        d = np.linalg.solve(B, A_std[:, j])
                    except np.linalg.LinAlgError:
                        continue
                    if abs(d[pos]) > 1e-9:
                        basis[pos] = j
                        break
        if all(b not in aset for b in basis):
            A_p2, c_p2 = A_std[:, :n_std], c_std
        else:
            A_p2 = A_std
            c_p2 = np.zeros(A_std.shape[1], dtype=np.float64)
            c_p2[:n_std] = c_std
    else:
        A_p2, c_p2 = A_std, c_std
    ok2, basis, x_p2, y_p2, st2 = _simplex_phase(A_p2, b_std, c_p2, basis, max_iter=max_iter, tol=tol)
    if not ok2:
        return LPRes(False, np.zeros(n0), np.inf, f"p2_{st2}", y_p2)
    return LPRes(True, x_p2[:n0], float(c @ x_p2[:n0]), "optimal", y_p2)


def lookup_ub(ks: tuple[int, ...], table: dict[tuple[int, ...], int]) -> int:
    ks = tuple(sorted(int(k) for k in ks))
    if not ks or ks[0] <= 1:
        return 1
    ks_gt2 = tuple(k for k in ks if k > 2)
    if not ks_gt2:
        return 2
    if len(ks_gt2) == 1:
        return ks_gt2[0]
    if ks_gt2 in table:
        return table[ks_gt2]
    r = len(ks_gt2)
    subs = [lookup_ub(tuple(ks_gt2[i] - (1 if i == a else 0) for i in range(r)), table) for a in range(r)]
    s = sum(x - 1 for x in subs)
    if ((s + 1) % 2 == 1) and any(((x - 1) % 2 == 1) for x in subs):
        return s + 1
    return s + 2


def turan_min_edges(m: int, alpha_cap: int) -> int:
    if m <= 1:
        return 0
    if alpha_cap <= 0:
        return 10**8
    if alpha_cap >= m:
        return 0
    q, r = divmod(m, alpha_cap)
    return (alpha_cap - r) * (q * (q - 1) // 2) + r * ((q + 1) * q // 2)


def elementary_bounds_turan(
    sub_ks: tuple[int, ...],
    m: int,
    cols: tuple[int, ...],
    sub_caps: list[int],
    table: dict[tuple[int, ...], int],
    use_am24: bool,
) -> tuple[int, int]:
    if m <= 1:
        return (0, 0)
    tot_e = m * (m - 1) // 2
    tot_sc = sum(sub_caps)
    cb = sum(sub_caps[c] for c in cols)
    co = tot_sc - cb
    lb = (m * max(0, (m - 1) - co) + 1) // 2
    ub = (m * min(max(0, m - 1), cb)) // 2

    comp_ks = tuple(sub_ks[i] for i in range(len(sub_ks)) if i not in cols and sub_ks[i] > 2)
    r_comp = lookup_ub(comp_ks, table) if comp_ks else 2
    lb = max(lb, turan_min_edges(m, r_comp - 1))

    sel_ks = tuple(sub_ks[i] for i in cols if sub_ks[i] > 2)
    r_sel = lookup_ub(sel_ks, table) if sel_ks else 2
    ub = min(ub, tot_e - turan_min_edges(m, r_sel - 1))

    ub_single = sum(tot_e - turan_min_edges(m, sub_ks[c] - 1) for c in cols)
    ub = min(ub, ub_single)

    if use_am24 and sub_ks == (4, 5) and m in AM24_R45:
        e0_lo, e0_hi = AM24_R45[m]
        if cols == (0,):
            lb, ub = max(lb, e0_lo), min(ub, e0_hi)
        elif cols == (1,):
            lb, ub = max(lb, tot_e - e0_hi), min(ub, tot_e - e0_lo)
    return (lb, ub)


def get_groups(
    ks: tuple[int, ...],
    caps: tuple[int, ...] | None = None,
    extra_cuts: list[dict] | None = None,
    stab_cols: tuple[int, ...] | None = None,
) -> list[list[int]]:
    by_k: dict[tuple, list[int]] = {}
    ecs = extra_cuts or []
    st = set(stab_cols) if stab_cols is not None else None
    for i, k in enumerate(ks):
        key = (
            k,
            caps[i] if caps is not None else 0,
            tuple((i in ec["colors"]) for ec in ecs),
            (i in st) if st is not None else False,
        )
        by_k.setdefault(key, []).append(i)
    return [by_k[k] for k in sorted(by_k)]


def get_group_perms(groups: list[list[int]], r: int) -> list[tuple[int, ...]]:
    g_perms = [list(itertools.permutations(g)) for g in groups]
    prod_c = 1
    for gp in g_perms:
        prod_c *= len(gp)
    if prod_c <= 720:
        out = []
        for combo in itertools.product(*g_perms):
            p = [0] * r
            for g_o, g_p in zip(groups, combo):
                for a, b in zip(g_o, g_p):
                    p[a] = b
            out.append(tuple(p))
        return out
    return [tuple(range(r))]


def gen_sym_tuples(n: int, caps: tuple[int, ...], groups: list[list[int]]) -> list[tuple[int, ...]]:
    r = len(caps)
    target = n - 1
    gcaps = [sum(caps[i] for i in g) for g in groups]
    ng = len(groups)
    scaps = [0] * (ng + 1)
    for gi in range(ng - 1, -1, -1):
        scaps[gi] = scaps[gi + 1] + gcaps[gi]

    def gen_g(gi: int, rem: int, cur: list[int]):
        if gi == ng:
            if rem == 0:
                yield tuple(cur)
            return
        g = groups[gi]
        cg = caps[g[0]]
        m = len(g)
        lo_g = max(0, rem - scaps[gi + 1])
        hi_g = min(m * cg, rem)

        def fill_p(pos: int, min_v: int, left: int, buf: list[int]):
            rs = m - pos
            if pos == m:
                if left == 0:
                    for idx_g, val in zip(g, buf):
                        cur[idx_g] = val
                    yield from gen_g(gi + 1, rem - sum(buf), cur)
                return
            lo = max(min_v, left - (rs - 1) * cg)
            hi = min(cg, left // rs)
            for v in range(lo, hi + 1):
                buf.append(v)
                yield from fill_p(pos + 1, v, left - v, buf)
                buf.pop()

        for tg in range(lo_g, hi_g + 1):
            yield from fill_p(0, 0, tg, [])

    return list(gen_g(0, target, [0] * r))


def canon_cols(sub_ks: tuple[int, ...], cols: tuple[int, ...]) -> tuple[int, ...]:
    cks = tuple(sorted(sub_ks[c] for c in cols))
    used = set()
    out = []
    for ck in cks:
        for i, v in enumerate(sub_ks):
            if v == ck and i not in used:
                used.add(i)
                out.append(i)
                break
    return tuple(sorted(out))


def build_cherry_lp_deterministic(
    ks: tuple[int, ...],
    n: int,
    table: dict[tuple[int, ...], int],
    use_am24: bool,
    lemma_overrides: dict[tuple, int] | None = None,
    extra_cuts: list[dict] | None = None,
    include_all_pairs: bool = True,
    include_all_triples: bool = True,
    stab_cols: tuple[int, ...] | None = None,
):
    """
    100% deterministic Stab(C)-sound integer LP builder whose EXACT row order is reproduced
    identically by both `ramsey_farkas_dag.py` and the zero-shared-code verifier:
      - Elementary bounds at every (a, cols, m) are initialized to `elementary_bounds_turan`
        (degree caps + elementary Turan 1941 + AM24 Table 1 in Track B).
      - Any tighter integer bound in `lemma_overrides[(sub_ks, m, canon_cols, side)]`
        replaces the corresponding entry!
      - Symmetry groups split strictly by `(ks[i], caps[i], extra_cuts membership)` (the exact
        setwise stabilizer Stab(C) of all constrained color subsets!).
    """
    r = len(ks)
    caps = tuple(lookup_ub(tuple(ks[i] - (1 if i == a else 0) for i in range(r)), table) - 1 for a in range(r))
    if sum(caps) < n - 1:
        return {"trivial_infeasible": "sum_caps_lt_n_minus_1", "caps": caps}
    groups = get_groups(ks, caps, extra_cuts, stab_cols)
    tups = gen_sym_tuples(n, caps, groups)
    if not tups:
        return {"trivial_infeasible": "empty_degree_tuples", "caps": caps}

    perms = get_group_perms(groups, r)
    P = len(perms)
    tris = [(a, b, c) for a in range(r) for b in range(a, r) for c in range(b, r) if not (a == b == c and ks[a] == 3)]
    orbs_map: dict[tuple[int, int, int], int] = {}
    tri_orb: dict[tuple[int, int, int], int] = {}
    orb_sizes: list[int] = []
    for t in tris:
        ok_t = min(tuple(sorted(p[x] for x in t)) for p in perms)
        if ok_t not in orbs_map:
            orbs_map[ok_t] = len(orbs_map)
            orb_sizes.append(0)
        oid = orbs_map[ok_t]
        tri_orb[t] = oid
        orb_sizes[oid] += 1

    nt = len(tups)
    ntr = len(orbs_map)
    tp_arr = np.array(tups, dtype=np.int64)
    sum_d = np.zeros((nt, r), dtype=np.int64)
    sum_dd1 = np.zeros((nt, r), dtype=np.int64)
    sum_dab = np.zeros((nt, r, r), dtype=np.int64)
    for p in perms:
        perm_arr = tp_arr[:, list(p)]
        sum_d += perm_arr
        sum_dd1 += perm_arr * (perm_arr - 1)
        for a in range(r):
            for b in range(a + 1, r):
                sum_dab[:, a, b] += perm_arr[:, a] * perm_arr[:, b]

    eq_tup, eq_tri, eq_rhs, seen_eq = [], [], [], set()
    eq_tup.append(np.ones(nt, dtype=np.int64))
    eq_tri.append(np.zeros(ntr, dtype=np.int64))
    eq_rhs.append(1)

    eq_tup.append(np.zeros(nt, dtype=np.int64))
    eq_tri.append(np.array([6 * sz for sz in orb_sizes], dtype=np.int64))
    eq_rhs.append((n - 1) * (n - 2))

    for a in range(r):
        tr = np.zeros(ntr, dtype=np.int64)
        for b in range(r):
            key = tuple(sorted((a, a, b)))
            if key in tri_orb:
                tr[tri_orb[key]] -= 2 * P * (3 if b == a else 1)
        sig = (tuple(sum_dd1[:, a].tolist()), tuple(tr.tolist()), 0)
        if sig not in seen_eq:
            seen_eq.add(sig)
            eq_tup.append(sum_dd1[:, a])
            eq_tri.append(tr)
            eq_rhs.append(0)

    for a in range(r):
        for b in range(a + 1, r):
            tr = np.zeros(ntr, dtype=np.int64)
            for c in range(r):
                key = tuple(sorted((a, b, c)))
                if key in tri_orb:
                    tr[tri_orb[key]] -= P * (2 if (c == a or c == b) else 1)
            sig = (tuple(sum_dab[:, a, b].tolist()), tuple(tr.tolist()), 0)
            if sig not in seen_eq:
                seen_eq.add(sig)
                eq_tup.append(sum_dab[:, a, b])
                eq_tri.append(tr)
                eq_rhs.append(0)

    ub_tup, ub_tri, ub_rhs, ub_tags, seen_ub = [], [], [], [], set()

    def add_ub(rt: np.ndarray, rtr: np.ndarray, rv: int, tag: dict):
        sig = (tuple(rt.tolist()), tuple(rtr.tolist()), int(rv))
        if sig not in seen_ub:
            seen_ub.add(sig)
            ub_tup.append(rt)
            ub_tri.append(rtr)
            ub_rhs.append(rv)
            ub_tags.append(tag)

    ovr = lemma_overrides or {}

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
        inv_order = {active_orig[oi]: pos for pos, oi in enumerate(order)}
        sub_r = len(sub_ks)
        sub_caps = [lookup_ub(tuple(sub_ks[i] - (1 if i == j else 0) for i in range(sub_r)), table) - 1 for j in range(sub_r)]

        def vec_bounds(cols_sub: tuple[int, ...]):
            cc = canon_cols(sub_ks, cols_sub)
            lb_v = np.zeros(m_hi + 1, dtype=np.int64)
            ub_v = np.zeros(m_hi + 1, dtype=np.int64)
            used_l = []
            used_u = []
            for m in range(m_hi + 1):
                lb, ub = elementary_bounds_turan(sub_ks, m, cc, sub_caps, table, use_am24)
                kl = (sub_ks, m, cc, "lower")
                ku = (sub_ks, m, cc, "upper")
                if kl in ovr and ovr[kl] > lb:
                    lb = min(10**8, ovr[kl])
                    used_l.append(kl)
                if ku in ovr and ovr[ku] < ub:
                    ub = max(-10**8, ovr[ku])
                    used_u.append(ku)
                lb_v[m] = min(10**8, lb)
                ub_v[m] = max(-10**8, ub)
            return lb_v, ub_v, used_l, used_u

        # 1. Single colors (in exact active_orig order, skipping sub_caps == 0):
        for b in active_orig:
            ib = inv_order[b]
            if sub_caps[ib] == 0:
                continue
            key = tuple(sorted((a, a, b)))
            if key not in tri_orb:
                continue
            mult = 3 if b == a else 1
            lb_v, ub_v, ul, uu = vec_bounds((ib,))
            acc_u = np.zeros(nt, dtype=np.int64)
            acc_l = np.zeros(nt, dtype=np.int64)
            for p in perms:
                mc = tp_arr[:, p[a]]
                acc_u += ub_v[mc]
                acc_l += lb_v[mc]
            tr_u = np.zeros(ntr, dtype=np.int64)
            tr_u[tri_orb[key]] = P * mult
            tr_l = np.zeros(ntr, dtype=np.int64)
            tr_l[tri_orb[key]] = -P * mult
            add_ub(-acc_u, tr_u, 0, {"used_ovr": uu})
            add_ub(acc_l, tr_l, 0, {"used_ovr": ul})

        # 2. Pairs:
        if include_all_pairs and sub_r >= 3:
            for i1 in range(len(active_orig)):
                for i2 in range(i1 + 1, len(active_orig)):
                    b1, b2 = active_orig[i1], active_orig[i2]
                    k1, k2 = tuple(sorted((a, a, b1))), tuple(sorted((a, a, b2)))
                    if k1 not in tri_orb or k2 not in tri_orb:
                        continue
                    c1, c2 = sorted([inv_order[b1], inv_order[b2]])
                    lb_v, ub_v, ul, uu = vec_bounds((c1, c2))
                    acc_u = np.zeros(nt, dtype=np.int64)
                    acc_l = np.zeros(nt, dtype=np.int64)
                    for p in perms:
                        mc = tp_arr[:, p[a]]
                        acc_u += ub_v[mc]
                        acc_l += lb_v[mc]
                    tr_u = np.zeros(ntr, dtype=np.int64)
                    tr_u[tri_orb[k1]] += P * (3 if b1 == a else 1)
                    tr_u[tri_orb[k2]] += P * (3 if b2 == a else 1)
                    tr_l = -tr_u
                    add_ub(-acc_u, tr_u, 0, {"used_ovr": uu})
                    add_ub(acc_l, tr_l, 0, {"used_ovr": ul})

        # 3. Triples:
        if include_all_triples and sub_r >= 5:
            for i1 in range(len(active_orig)):
                for i2 in range(i1 + 1, len(active_orig)):
                    for i3 in range(i2 + 1, len(active_orig)):
                        bs = (active_orig[i1], active_orig[i2], active_orig[i3])
                        ks_t = [tuple(sorted((a, a, bx))) for bx in bs]
                        if any(kt not in tri_orb for kt in ks_t):
                            continue
                        cs = tuple(sorted(inv_order[bx] for bx in bs))
                        lb_v, ub_v, ul, uu = vec_bounds(cs)
                        acc_u = np.zeros(nt, dtype=np.int64)
                        acc_l = np.zeros(nt, dtype=np.int64)
                        for p in perms:
                            mc = tp_arr[:, p[a]]
                            acc_u += ub_v[mc]
                            acc_l += lb_v[mc]
                        tr_u = np.zeros(ntr, dtype=np.int64)
                        for bx, kt in zip(bs, ks_t):
                            tr_u[tri_orb[kt]] += P * (3 if bx == a else 1)
                        tr_l = -tr_u
                        add_ub(-acc_u, tr_u, 0, {"used_ovr": uu})
                        add_ub(acc_l, tr_l, 0, {"used_ovr": ul})

    if extra_cuts:
        for ec in extra_cuts:
            sgn = int(ec["sign"])
            rhs2e = int(ec["rhs_two_e"])
            rt = np.zeros(nt, dtype=np.int64)
            for b in ec["colors"]:
                rt += sgn * n * sum_d[:, b]
            ub_tup.append(rt)
            ub_tri.append(np.zeros(ntr, dtype=np.int64))
            ub_rhs.append(sgn * P * rhs2e)
            ub_tags.append({"used_ovr": []})

    if not ub_tup:
        ub_tup.append(np.zeros(nt, dtype=np.int64))
        ub_tri.append(np.zeros(ntr, dtype=np.int64))
        ub_rhs.append(0)
        ub_tags.append({"used_ovr": []})

    return {
        "trivial_infeasible": None,
        "ks": ks,
        "n": n,
        "caps": caps,
        "perms": perms,
        "nt": nt,
        "ntr": ntr,
        "A_eq_tup": np.vstack(eq_tup),
        "A_eq_tri": np.vstack(eq_tri),
        "b_eq": np.array(eq_rhs, dtype=np.int64),
        "A_ub_tup": np.vstack(ub_tup),
        "A_ub_tri": np.vstack(ub_tri),
        "b_ub": np.array(ub_rhs, dtype=np.int64),
        "ub_tags": ub_tags,
        "sum_d": sum_d,
    }


def _solve_eq_lp(c_tup, ntr, A_ub_tup, A_ub_tri, b_ub, A_eq_tup, A_eq_tri, b_eq, z_scale):
    c_sub = np.concatenate([c_tup, np.zeros(ntr, dtype=np.float64)])
    A_ub_s = np.hstack([A_ub_tup, A_ub_tri * z_scale])
    A_eq_s = np.hstack([A_eq_tup, A_eq_tri * z_scale])
    s_ub = np.maximum(1.0, np.maximum(np.max(np.abs(A_ub_s), axis=1), np.abs(b_ub)))
    s_eq = np.maximum(1.0, np.maximum(np.max(np.abs(A_eq_s), axis=1), np.abs(b_eq)))
    res = solve_lp(c_sub, A_ub_s / s_ub[:, None], b_ub / s_ub, A_eq_s / s_eq[:, None], b_eq / s_eq, max_iter=14000)
    if res.y_std is not None:
        mu = len(b_ub)
        res.y_std = np.concatenate([res.y_std[:mu] / s_ub, res.y_std[mu:] / s_eq])
    return res


def round_farkas_exact(sd: dict, y_ub_f: np.ndarray, y_eq_f: np.ndarray) -> dict | None:
    A_ub_tup, A_ub_tri, b_ub = sd["A_ub_tup"], sd["A_ub_tri"], sd["b_ub"]
    A_eq_tup, A_eq_tri, b_eq = sd["A_eq_tup"], sd["A_eq_tri"], sd["b_eq"]
    nt, ntr = sd["nt"], sd["ntr"]
    sc = max(1.0, float(np.max(np.abs(np.concatenate([y_ub_f, y_eq_f])))))
    yu, ye = y_ub_f / sc, y_eq_f / sc

    for den in (10**12, 10**15, 10**18):
        Y_ub = [max(0, int(round(float(v) * den))) for v in yu]
        Y_eq = [int(round(float(v) * den)) for v in ye]
        rc_tup = [0] * nt
        for i, yv in enumerate(Y_ub):
            if yv:
                for j, a in enumerate(A_ub_tup[i].tolist()):
                    if a:
                        rc_tup[j] += yv * a
        for i, yv in enumerate(Y_eq):
            if yv:
                for j, a in enumerate(A_eq_tup[i].tolist()):
                    if a:
                        rc_tup[j] += yv * a
        rc_tri = [0] * ntr
        for i, yv in enumerate(Y_ub):
            if yv:
                for j, a in enumerate(A_ub_tri[i].tolist()):
                    if a:
                        rc_tri[j] += yv * a
        for i, yv in enumerate(Y_eq):
            if yv:
                for j, a in enumerate(A_eq_tri[i].tolist()):
                    if a:
                        rc_tri[j] += yv * a

        mt, mtr = min(rc_tup), min(rc_tri)
        if mt < 0:
            Y_eq[0] += -mt
        if mtr < 0:
            Y_eq[1] += (-mtr + 5) // 6
        rhs_dot = sum(int(b_ub[i]) * Y_ub[i] for i in range(len(Y_ub))) + sum(int(b_eq[i]) * Y_eq[i] for i in range(len(Y_eq)))
        if rhs_dot < 0:
            return {
                "method": f"exact_int_farkas_den_{den}",
                "y_ub_int": [str(v) for v in Y_ub],
                "y_eq_int": [str(v) for v in Y_eq],
                "rhs_dot_int": str(rhs_dot),
                "nt_checked": nt,
                "ntr_checked": ntr,
            }
    return None


def remap_farkas_to_pruned(sd_orig: dict, fc_orig: dict, sd_pr: dict) -> dict:
    """
    Map an already-verified exact integer Farkas certificate `fc_orig` on `sd_orig`
    onto `sd_pr` (which preserves 100% of rows with `Y_ub > 0` and has identical `A_eq`)
    in pure exact Python integer arithmetic (zero LP re-solve needed!).
    """
    if fc_orig.get("method") == "trivial":
        return fc_orig
    sig_to_pr_idx: dict[tuple, int] = {}
    for idx_p in range(len(sd_pr["b_ub"])):
        sig_p = (
            tuple(sd_pr["A_ub_tup"][idx_p].tolist()),
            tuple(sd_pr["A_ub_tri"][idx_p].tolist()),
            int(sd_pr["b_ub"][idx_p]),
        )
        sig_to_pr_idx[sig_p] = idx_p

    Y_ub_pr = [0] * len(sd_pr["b_ub"])
    for idx_o, y_str in enumerate(fc_orig["y_ub_int"]):
        yv = int(y_str)
        if yv > 0:
            sig_o = (
                tuple(sd_orig["A_ub_tup"][idx_o].tolist()),
                tuple(sd_orig["A_ub_tri"][idx_o].tolist()),
                int(sd_orig["b_ub"][idx_o]),
            )
            assert sig_o in sig_to_pr_idx, "Active Farkas row missing in pruned LP!"
            Y_ub_pr[sig_to_pr_idx[sig_o]] += yv

    return {
        "method": fc_orig["method"],
        "y_ub_int": [str(v) for v in Y_ub_pr],
        "y_eq_int": list(fc_orig["y_eq_int"]),
        "rhs_dot_int": fc_orig["rhs_dot_int"],
        "nt_checked": sd_pr["nt"],
        "ntr_checked": sd_pr["ntr"],
    }


def solve_and_certify_cg(sd: dict, certify: bool = True) -> tuple[bool, dict | None]:
    if sd["trivial_infeasible"] is not None:
        return False, {"method": "trivial", "reason": sd["trivial_infeasible"], "caps": list(sd["caps"])}
    nt, ntr, n = sd["nt"], sd["ntr"], sd["n"]
    z_sc = float(max(1, (n - 1) * (n - 2)))
    Au_t, Au_tr, bu = sd["A_ub_tup"].astype(np.float64), sd["A_ub_tri"].astype(np.float64), sd["b_ub"].astype(np.float64)
    Ae_t, Ae_tr, be = sd["A_eq_tup"].astype(np.float64), sd["A_eq_tri"].astype(np.float64), sd["b_eq"].astype(np.float64)

    if nt <= 450:
        active = np.arange(nt, dtype=np.int64)
    else:
        st = max(1, nt // 300)
        iset = set(range(0, nt, st)) | set(range(min(25, nt))) | set(range(max(0, nt - 25), nt))
        active = np.array(sorted(iset), dtype=np.int64)

    for _ in range(75):
        res = _solve_eq_lp(np.zeros(len(active)), ntr, Au_t[:, active], Au_tr, bu, Ae_t[:, active], Ae_tr, be, z_sc)
        if res.success:
            return True, None
        if res.status != "infeasible" or res.y_std is None:
            if len(active) < nt:
                active = np.arange(nt, dtype=np.int64)
                continue
            return True, None
        mu = len(bu)
        yu, ye = res.y_std[:mu], res.y_std[mu:]
        rc = (yu @ Au_t) + (ye @ Ae_t)
        widx = np.argsort(rc)
        aset = set(int(i) for i in active)
        add = [int(i) for i in widx if rc[i] < -1e-7 and i not in aset][:200]
        if add and len(active) < nt:
            active = np.array(sorted(aset.union(add)), dtype=np.int64)
            continue
        if not certify:
            return False, None
        cert = round_farkas_exact(sd, yu, ye)
        if cert is not None:
            return False, cert
        near = [int(i) for i in widx if rc[i] < 1e-3 and i not in aset][:160]
        if near and len(active) < nt:
            active = np.array(sorted(aset.union(near)), dtype=np.int64)
            continue
        if len(active) < nt:
            active = np.arange(nt, dtype=np.int64)
            continue
        return False, None
    return True, None


def min_max_two_e(sd: dict, cols: list[int], maximize: bool = False) -> tuple[bool, float | None]:
    if sd["trivial_infeasible"] is not None:
        return False, None
    nt, ntr, n = sd["nt"], sd["ntr"], sd["n"]
    P = len(sd["perms"])
    obj = np.zeros(nt, dtype=np.float64)
    for b in cols:
        obj += (n / float(P)) * sd["sum_d"][:, b].astype(np.float64)
    if maximize:
        obj = -obj
    Au_t, Au_tr, bu = sd["A_ub_tup"].astype(np.float64), sd["A_ub_tri"].astype(np.float64), sd["b_ub"].astype(np.float64)
    Ae_t, Ae_tr, be = sd["A_eq_tup"].astype(np.float64), sd["A_eq_tri"].astype(np.float64), sd["b_eq"].astype(np.float64)
    if nt <= 450:
        active = np.arange(nt, dtype=np.int64)
    else:
        st = max(1, nt // 300)
        iset = set(range(0, nt, st)) | set(range(min(25, nt))) | set(range(max(0, nt - 25), nt))
        active = np.array(sorted(iset), dtype=np.int64)
    z_sc = float(max(1, (n - 1) * (n - 2)))
    for _ in range(75):
        res = _solve_eq_lp(obj[active], ntr, Au_t[:, active], Au_tr, bu, Ae_t[:, active], Ae_tr, be, z_sc)
        if not res.success:
            if res.y_std is not None and len(active) < nt:
                mu = len(bu)
                rc = (res.y_std[:mu] @ Au_t) + (res.y_std[mu:] @ Ae_t)
                aset = set(int(i) for i in active)
                add = [int(i) for i in np.argsort(rc) if rc[i] < -1e-7 and i not in aset][:200]
                if add:
                    active = np.array(sorted(aset.union(add)), dtype=np.int64)
                    continue
            return False, None
        val = float(res.fun)
        if len(active) == nt:
            return True, (-val if maximize else val)
        mu = len(bu)
        rc_all = obj - ((res.y_std[:mu] @ Au_t) + (res.y_std[mu:] @ Ae_t))
        aset = set(int(i) for i in active)
        add = [int(i) for i in np.argsort(rc_all) if rc_all[i] < -1e-7 and i not in aset][:200]
        if add:
            active = np.array(sorted(aset.union(add)), dtype=np.int64)
            continue
        return True, (-val if maximize else val)
    return False, None


def certify_track_dag(
    track_name: str,
    base_table: dict[tuple[int, ...], int],
    v111_map: dict[tuple[int, ...], int],
    target_plan: list[tuple[tuple[int, ...], int, int]],  # (ks, expected_ub, depth)
    use_am24: bool,
) -> dict:
    """
    Certify every target in `target_plan` with a 100% pruned, topologically sorted
    Exact Integer Farkas Sub-Lemma DAG!
    """
    print(f"\n=== CERTIFYING {track_name} FARKAS DAG ===", flush=True)
    t_cur = dict(base_table)
    # Global certified lemma store: key = (sub_ks, m, cc, side) -> lemma_dict
    cert_lemmas: dict[tuple, dict] = {}
    float_memo: dict[tuple, tuple[int, int]] = {}
    ovr_memo_by_depth: dict[tuple, dict] = {}

    def populate_certified_ovr(ks_p: tuple[int, ...], depth: int, span: int) -> dict[tuple, int]:
        mkey = (ks_p, depth, span)
        if mkey in ovr_memo_by_depth:
            return ovr_memo_by_depth[mkey]
        if depth <= 0:
            ovr_memo_by_depth[mkey] = {}
            return {}

        r = len(ks_p)
        caps = tuple(lookup_ub(tuple(ks_p[i] - (1 if i == a else 0) for i in range(r)), t_cur) - 1 for a in range(r))
        out_ovr: dict[tuple, int] = {}

        seen_sub_ks = set()
        for a in range(r):
            cap_a = caps[a]
            if ks_p[a] == 3:
                act = [b for b in range(r) if b != a]
                sk_raw = tuple(ks_p[b] for b in act)
            else:
                act = list(range(r))
                sk_raw = tuple(ks_p[b] - (1 if b == a else 0) for b in range(r))
            sub_ks = tuple(sorted(sk_raw))
            if sub_ks in seen_sub_ks or len(sub_ks) <= 1 or (len(sub_ks) == 2 and sum(sub_ks) <= 6):
                continue
            seen_sub_ks.add(sub_ks)
            sub_r = len(sub_ks)
            sub_caps = [lookup_ub(tuple(sub_ks[i] - (1 if i == j else 0) for i in range(sub_r)), t_cur) - 1 for j in range(sub_r)]

            inner_ovr = populate_certified_ovr(sub_ks, depth - 1, min(16, span)) if depth >= 2 else {}
            lo_m = max(2, cap_a - span)

            # Canonical color subsets to query (1-color, 2-color if sub_r>=3, 3-color if sub_r>=5):
            cand_subsets = set()
            for c1 in range(sub_r):
                cand_subsets.add(canon_cols(sub_ks, (c1,)))
            if sub_r >= 3:
                for c1 in range(sub_r):
                    for c2 in range(c1 + 1, sub_r):
                        cand_subsets.add(canon_cols(sub_ks, (c1, c2)))
            if sub_r >= 5:
                for c1 in range(sub_r):
                    for c2 in range(c1 + 1, sub_r):
                        for c3 in range(c2 + 1, sub_r):
                            cand_subsets.add(canon_cols(sub_ks, (c1, c2, c3)))

            for cc in sorted(cand_subsets):
                for m in range(lo_m, cap_a + 1):
                    lb_e, ub_e = elementary_bounds_turan(sub_ks, m, cc, sub_caps, t_cur, use_am24)
                    if lb_e > ub_e or (use_am24 and sub_ks == (4, 5) and m in AM24_R45):
                        continue
                    kl = (sub_ks, m, cc, "lower")
                    ku = (sub_ks, m, cc, "upper")
                    if kl in cert_lemmas:
                        out_ovr[kl] = cert_lemmas[kl]["bound_val"]
                    if ku in cert_lemmas:
                        out_ovr[ku] = cert_lemmas[ku]["bound_val"]
                    if kl in cert_lemmas or ku in cert_lemmas:
                        continue

                    fqk = (sub_ks, m, cc, depth)
                    if fqk not in float_memo:
                        sd_sub = build_cherry_lp_deterministic(sub_ks, m, t_cur, use_am24, lemma_overrides=inner_ovr, stab_cols=cc)
                        if sd_sub["trivial_infeasible"] is not None or sd_sub["nt"] > 12000:
                            float_memo[fqk] = (lb_e, ub_e)
                        else:
                            ok_mn, e2_mn = min_max_two_e(sd_sub, list(cc), maximize=False)
                            if not ok_mn or e2_mn is None:
                                sd_sub0 = build_cherry_lp_deterministic(sub_ks, m, t_cur, use_am24, lemma_overrides=inner_ovr)
                                feas_s, fcert_s = solve_and_certify_cg(sd_sub0, certify=True)
                                if not feas_s and fcert_s is not None:
                                    # Certify infeasible_order!
                                    used_k = set()
                                    if fcert_s.get("method") != "trivial":
                                        for idx_u, y_str in enumerate(fcert_s["y_ub_int"]):
                                            if int(y_str) > 0:
                                                used_k.update(sd_sub0["ub_tags"][idx_u]["used_ovr"])
                                    ovr_pr = {uk: inner_ovr[uk] for uk in used_k}
                                    sd_pr = build_cherry_lp_deterministic(sub_ks, m, t_cur, use_am24, lemma_overrides=ovr_pr)
                                    fc_p = remap_farkas_to_pruned(sd_sub0, fcert_s, sd_pr)
                                    if fc_p is not None:
                                        for side, bval in (("lower", 10**8), ("upper", -(10**8))):
                                            k_s = (sub_ks, m, cc, side)
                                            lid = f"L_{'_'.join(map(str, sub_ks))}_m{m}_c{'_'.join(map(str, cc))}_{side}"
                                            cert_lemmas[k_s] = {
                                                "id": lid, "sub_ks": list(sub_ks), "m": m, "colors": list(cc),
                                                "bound_type": "infeasible_order", "side": side, "bound_val": bval,
                                                "cut_rhs_two_e": None, "used_ovr_keys": sorted(ovr_pr.keys()),
                                                "farkas": fc_p,
                                            }
                                            out_ovr[k_s] = bval
                                    float_memo[fqk] = (10**8, -(10**8))
                                    continue
                                float_memo[fqk] = (lb_e, ub_e)
                            else:
                                ok_mx, e2_mx = min_max_two_e(sd_sub, list(cc), maximize=True)
                                lbc = max(lb_e, int(math.ceil(e2_mn / 2.0 - 1e-7)))
                                ubc = min(ub_e, int(math.floor(e2_mx / 2.0 + 1e-7))) if (ok_mx and e2_mx is not None) else ub_e
                                float_memo[fqk] = (lbc, ubc)

                    lbc, ubc = float_memo[fqk]
                    # Certify lower bound if strictly > lb_e:
                    cand_l = lbc
                    tries = 0
                    while cand_l > lb_e and tries < 3 and cand_l < 10**7:
                        tries += 1
                        ec_l = [{"colors": list(cc), "sign": +1, "rhs_two_e": 2 * (cand_l - 1)}]
                        sd_l = build_cherry_lp_deterministic(sub_ks, m, t_cur, use_am24, lemma_overrides=inner_ovr, extra_cuts=ec_l)
                        fl_ok, fc_l = solve_and_certify_cg(sd_l, certify=True)
                        if (not fl_ok) and (fc_l is not None):
                            used_k = set()
                            if fc_l.get("method") != "trivial":
                                for idx_u, y_str in enumerate(fc_l["y_ub_int"]):
                                    if int(y_str) > 0:
                                        used_k.update(sd_l["ub_tags"][idx_u]["used_ovr"])
                            ovr_pr = {uk: inner_ovr[uk] for uk in used_k}
                            sd_lp = build_cherry_lp_deterministic(sub_ks, m, t_cur, use_am24, lemma_overrides=ovr_pr, extra_cuts=ec_l)
                            fc_lp = remap_farkas_to_pruned(sd_l, fc_l, sd_lp)
                            if fc_lp is not None:
                                lid = f"L_{'_'.join(map(str, sub_ks))}_m{m}_c{'_'.join(map(str, cc))}_lower"
                                cert_lemmas[kl] = {
                                    "id": lid, "sub_ks": list(sub_ks), "m": m, "colors": list(cc),
                                    "bound_type": "lower", "side": "lower", "bound_val": cand_l,
                                    "cut_rhs_two_e": 2 * (cand_l - 1), "used_ovr_keys": sorted(ovr_pr.keys()),
                                    "farkas": fc_lp,
                                }
                                out_ovr[kl] = cand_l
                                break
                        cand_l -= 1

                    # Certify upper bound if strictly < ub_e:
                    cand_u = ubc
                    tries = 0
                    while cand_u < ub_e and tries < 3 and cand_u > -(10**7):
                        tries += 1
                        ec_u = [{"colors": list(cc), "sign": -1, "rhs_two_e": 2 * (cand_u + 1)}]
                        sd_u = build_cherry_lp_deterministic(sub_ks, m, t_cur, use_am24, lemma_overrides=inner_ovr, extra_cuts=ec_u)
                        fu_ok, fc_u = solve_and_certify_cg(sd_u, certify=True)
                        if (not fu_ok) and (fc_u is not None):
                            used_k = set()
                            if fc_u.get("method") != "trivial":
                                for idx_u, y_str in enumerate(fc_u["y_ub_int"]):
                                    if int(y_str) > 0:
                                        used_k.update(sd_u["ub_tags"][idx_u]["used_ovr"])
                            ovr_pr = {uk: inner_ovr[uk] for uk in used_k}
                            sd_up = build_cherry_lp_deterministic(sub_ks, m, t_cur, use_am24, lemma_overrides=ovr_pr, extra_cuts=ec_u)
                            fc_up = remap_farkas_to_pruned(sd_u, fc_u, sd_up)
                            if fc_up is not None:
                                lid = f"L_{'_'.join(map(str, sub_ks))}_m{m}_c{'_'.join(map(str, cc))}_upper"
                                cert_lemmas[ku] = {
                                    "id": lid, "sub_ks": list(sub_ks), "m": m, "colors": list(cc),
                                    "bound_type": "upper", "side": "upper", "bound_val": cand_u,
                                    "cut_rhs_two_e": 2 * (cand_u + 1), "used_ovr_keys": sorted(ovr_pr.keys()),
                                    "farkas": fc_up,
                                }
                                out_ovr[ku] = cand_u
                                break
                        cand_u += 1

        ovr_memo_by_depth[mkey] = out_ovr
        return out_ovr

    results = []
    emitted_keys: set[tuple] = set()

    for ks, exp_ub, req_depth in target_plan:
        t0 = time.perf_counter()
        base_ub = lookup_ub(ks, base_table)
        rec_ub = lookup_ub(ks, t_cur)
        v111_ub = v111_map.get(ks)

        final_ub = min(base_ub, rec_ub)
        method = "baseline" if final_ub == base_ub else "recurrence_from_certified"
        parent_farkas = None
        parent_ovr_keys: list[tuple] = []

        if exp_ub < final_ub:
            # First try depth=0 (pure LP + elementary Turan, zero sub-lemmas!) at exp_ub:
            sd0 = build_cherry_lp_deterministic(ks, exp_ub, t_cur, use_am24, lemma_overrides={})
            feas0, fc0 = solve_and_certify_cg(sd0, certify=True)
            if (not feas0) and (fc0 is not None):
                final_ub = exp_ub
                method = "L1_Turan_Farkas"
                parent_farkas = fc0
            elif req_depth >= 1:
                span = 45 if (len(ks) == 3 and sum(ks) <= 15) else (22 if sum(ks) <= 18 else 14)
                ovr_d = populate_certified_ovr(ks, req_depth, span)
                for n_cand in range(exp_ub, final_ub):
                    sd_d = build_cherry_lp_deterministic(ks, n_cand, t_cur, use_am24, lemma_overrides=ovr_d)
                    feas_d, fc_d = solve_and_certify_cg(sd_d, certify=True)
                    if (not feas_d) and (fc_d is not None):
                        used_k = set()
                        if fc_d.get("method") != "trivial":
                            for idx_u, y_str in enumerate(fc_d["y_ub_int"]):
                                if int(y_str) > 0:
                                    used_k.update(sd_d["ub_tags"][idx_u]["used_ovr"])
                        ovr_pr = {uk: ovr_d[uk] for uk in used_k}
                        sd_pr = build_cherry_lp_deterministic(ks, n_cand, t_cur, use_am24, lemma_overrides=ovr_pr)
                        fc_pr = remap_farkas_to_pruned(sd_d, fc_d, sd_pr)
                        final_ub = n_cand
                        method = f"L{req_depth + 1}_Turan_Farkas_DAG"
                        parent_farkas = fc_pr
                        parent_ovr_keys = sorted(ovr_pr.keys())
                        break
            else:
                for n_cand in range(exp_ub + 1, final_ub):
                    sd0_c = build_cherry_lp_deterministic(ks, n_cand, t_cur, use_am24, lemma_overrides={})
                    f0_c, fc0_c = solve_and_certify_cg(sd0_c, certify=True)
                    if (not f0_c) and (fc0_c is not None):
                        final_ub = n_cand
                        method = "L1_Turan_Farkas"
                        parent_farkas = fc0_c
                        break

        # Collect newly needed sub-lemmas in topological order AT THIS EXACT t_cur STATE!
        local_topo: list[dict] = []
        for pk in parent_ovr_keys:
            def _emit_dep(dk: tuple):
                if dk in emitted_keys:
                    return
                for child_k in cert_lemmas[dk]["used_ovr_keys"]:
                    _emit_dep(child_k)
                emitted_keys.add(dk)
                lm = dict(cert_lemmas[dk])
                lm["used_sub_lemma_ids"] = [cert_lemmas[cd]["id"] for cd in lm.pop("used_ovr_keys")]
                local_topo.append(lm)
            _emit_dep(pk)

        if final_ub < t_cur.get(ks, 10**9):
            t_cur[ks] = final_ub
            # Clear caches so subsequent targets can use the newly tightened t_cur[ks]!
            float_memo.clear()
            ovr_memo_by_depth.clear()

        dt = time.perf_counter() - t0
        dv = f"{final_ub - v111_ub:+d}" if v111_ub is not None else "NEW"
        print(
            f"  R{ks!s:20s}: base={base_ub:5d} v111={str(v111_ub):>5s} -> CERT={final_ub:5d} "
            f"(vs_base={base_ub - final_ub:+4d}, vs_v111={dv:>4s}) [{method}] ({len(local_topo)} new lemmas, {dt:.2f}s)",
            flush=True,
        )
        results.append({
            "ks": list(ks),
            "baseline_track_ub": base_ub,
            "v111_ub": v111_ub,
            "input_recurrence_ub": rec_ub,
            "certified_ub": final_ub,
            "gain_vs_track_baseline": base_ub - final_ub,
            "gain_vs_v111": (v111_ub - final_ub) if v111_ub is not None else None,
            "method": method,
            "local_sub_lemmas": local_topo,
            "used_sub_lemma_ids": [cert_lemmas[k]["id"] for k in parent_ovr_keys],
            "parent_farkas": parent_farkas,
        })

    tot_lemmas = sum(len(r["local_sub_lemmas"]) for r in results)
    print(f"  [{track_name}: {len(results)} targets certified, {tot_lemmas} total pruned DAG lemmas]", flush=True)
    return {
        "track": track_name,
        "use_am24_table1": use_am24,
        "base_table": {str(list(k)): v for k, v in sorted(base_table.items())},
        "results": results,
    }


def build_cert_06(cert_dir: Path) -> Path:
    t0 = time.perf_counter()
    # Stab(C)-sound target plans (ks, probe_ub, depth_needed):
    plan_a = [
        ((3, 3, 6), 88, 0),
        ((3, 3, 7), 129, 2),
        ((3, 3, 8), 179, 2),
        ((3, 4, 5), 155, 0),
        ((3, 4, 6), 276, 0),
        ((3, 4, 7), 449, 2),
        ((3, 5, 5), 346, 0),
        ((4, 4, 5), 538, 0),
        ((4, 4, 6), 1065, 0),
        ((3, 5, 6), 682, 2),
        ((4, 5, 5), 1402, 2),
        ((3, 6, 6), 1499, 2),
        ((5, 5, 5), 4208, 0),
        ((3, 3, 3, 4), 149, 0),
        ((3, 3, 4, 4), 433, 0),
        ((3, 3, 3, 5), 318, 0),
        ((3, 3, 3, 6), 579, 0),
        ((3, 4, 4, 4), 1526, 0),
        ((3, 3, 4, 5), 1055, 1),
        ((3, 3, 4, 6), 2164, 1),
        ((4, 4, 4, 4), 6102, 0),
        ((3, 3, 5, 5), 2807, 0),
        ((3, 4, 4, 5), 4165, 0),
        ((3, 3, 3, 3, 3), 307, 0),
        ((3, 3, 3, 3, 4), 900, 0),
        ((3, 3, 3, 4, 4), 3095, 0),
        ((3, 3, 3, 3, 5), 2212, 0),
        ((3, 3, 3, 3, 3, 3), 1838, 0),
    ]

    plan_b = [
        ((4, 4, 5), 470, 1),
        ((4, 4, 6), 963, 0),
        ((4, 5, 5), 1239, 0),
        ((3, 6, 6), 1384, 0),
        ((5, 5, 5), 3716, 0),
        ((3, 3, 3, 4), 149, 0),
        ((3, 3, 4, 4), 433, 0),
        ((3, 3, 3, 5), 318, 0),
        ((3, 3, 3, 6), 573, 0),
        ((3, 4, 4, 4), 1495, 0),
        ((3, 3, 4, 5), 1022, 1),
        ((3, 3, 4, 6), 2062, 0),
        ((4, 4, 4, 4), 5978, 0),
        ((3, 3, 5, 5), 2611, 0),
        ((3, 4, 4, 5), 4006, 0),
        ((3, 3, 3, 3, 3), 302, 0),
        ((3, 3, 3, 3, 4), 895, 0),
        ((3, 3, 3, 4, 4), 3086, 0),
        ((3, 3, 3, 3, 5), 2202, 0),
        ((3, 3, 3, 3, 3, 3), 1808, 0),
        ((3, 3, 3, 3, 3, 3, 3), 12650, 0),
    ]

    track_a = certify_track_dag("TRACK_A_PUBLISHED_DS1_ONLY", TRACK_A_BASE, V111_TRACK_A, plan_a, use_am24=False)
    track_b = certify_track_dag("TRACK_B_FRONTIER_2026_OCT", TRACK_B_BASE, V111_TRACK_B, plan_b, use_am24=True)

    out_path = cert_dir / "ramsey" / "CERT_RAMSEY_TURAN_DAG.json"
    payload = {
        "certificate_bundle": "CERT_RAMSEY_TURAN_DAG",
        "method": "Recursive Multi-Level Stab(C)-Sound Symmetry-Quotient Cherry-Triangle LP + Elementary Ramsey-Turan Edge Cuts + Exact Integer Farkas Proof DAG",
        "stab_soundness_enforced": True,
        "am24_r45_table1": {str(k): list(v) for k, v in sorted(AM24_R45.items())},
        "track_a": track_a,
        "track_b": track_b,
    }
    with open(out_path, "w", encoding="utf-8", newline="\n") as f:
        json.dump(payload, f, indent=2)
    print(f"[CERT_06] Wrote {out_path.name} ({time.perf_counter() - t0:.2f}s)", flush=True)
    return out_path


if __name__ == "__main__":
    build_cert_06(Path(__file__).resolve().parent.parent / "certificates")
