#!/usr/bin/env python3
"""
verify_all_upper_bounds.py --
  Standalone ZERO-SHARED-CODE pure-Python-stdlib verifier for EVERY certificate in
  ramsey-vdw-upper-bounds/certificates/.

  Imports ONLY Python standard library modules (`argparse`, `fractions`, `hashlib`,
  `itertools`, `json`, `math`, `pathlib`, `time`):
    * ZERO imports from `src/`
    * ZERO `numpy`
    * ZERO `pysat` / SAT solver binaries

  Verifies from scratch:
    1. `certificates/manifest.json`: SHA-256 & byte sizes of every certificate file.
    2. `CERT_RAMSEY_TRACK_A.json`, `CERT_RAMSEY_TRACK_B.json`, `CERT_RAMSEY_2COLOR_EXCESS.json`,
       `CERT_R46_FRONTIER.json`:
       Exact int/Fraction Farkas dual checks across 100% of symmetry-reduced degree tuples
       and triangle orbits, recursive Level-2 sub-LP Farkas reconstruction, sensitivity_r3333_le_60,
       Angeltveit-McKay R(5,5) excess identity, R(5,7) <= 137 Farkas certificate, zero-R(3,6)-census
       R(4,6) <= 41 tetrahedral-excess proof, Exoo 37 witnesses, and K_36 12-conflict near-witness.
    3. `CERT_FLAG_BLOWUP_SDP.json`: Regenerates all valid (H_1..H_k)-free blow-up flags and
       integer P_num^sigma matrices, checks Q_int = L_int @ L_int^T PSDness and alpha_cert > 0.
    4. `CERT_TWOSIDED_POTTS_SOS.json`, `T6_twosided_ge2.drup`, `CERT_RADO_GALLAI_FRAMES.json`:
       2-Watched-Literal DRUP verification against deterministic binary totalizer CNF, sharp
       witness verification, exact Fraction Fejer-Riesz SOS & finite-N* bounds, and Rado frames.
    5. `CERT_1D_GALLAI_PARITY_SOS.json`, `CERT_1D_GALLAI_MAXCUT_SDP.json`:
       5-homothet even-multiplicity, brute-force window spin sums, exact Fraction SOS + boundary
       N_interval_sos_ub, and circulant M_int + big-int Cholesky-Gershgorin verification.
    6. `CERT_OFFDIAG_VDW.json` + `offdiag_*.drup`:
       2-Watched-Literal DRUP checks against deterministic totalizer CNF + SAT witness checks.
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import math
import time
from fractions import Fraction
from pathlib import Path

ROOT_DEFAULT = Path(__file__).resolve().parent


# ===========================================================================
# 1. Pure-stdlib 2-Watched-Literal RUP Verifier & Deterministic Totalizer
# ===========================================================================

def verify_rup_lines(orig_clauses: list[list[int]], proof_lines: list[str]) -> tuple[bool, int]:
    """Standalone direct-indexed 2-Watched-Literal (2WL) RUP/DRUP verifier with root-level BCP."""
    parsed_proof: list[tuple[bool, list[int]]] = []
    max_v = 0
    for cl in orig_clauses:
        for l in cl:
            av = l if l > 0 else -l
            if av > max_v:
                max_v = av
    for line in proof_lines:
        s = line.strip()
        if not s or s.startswith("c"):
            continue
        toks = s.split()
        is_del = toks[0] == "d"
        lits = [int(x) for x in (toks[1:] if is_del else toks) if x != "0"]
        for l in lits:
            av = l if l > 0 else -l
            if av > max_v:
                max_v = av
        parsed_proof.append((is_del, lits))

    off = max_v + 1
    arr_len = 2 * max_v + 3
    val = [0] * arr_len
    watches: list[list[int]] = [[] for _ in range(arr_len)]
    clauses_db: list[list[int] | None] = []
    key_to_cids: dict[tuple[int, ...], list[int]] = {}
    root_unsat = False

    def root_propagate(start_lit: int) -> None:
        nonlocal root_unsat
        if root_unsat:
            return
        cur_s = val[off + start_lit]
        if cur_s == -1:
            root_unsat = True
            return
        if cur_s == 1:
            return
        val[off + start_lit] = 1
        val[off - start_lit] = -1
        rqueue = [start_lit]
        rhead = 0
        while rhead < len(rqueue):
            p = rqueue[rhead]
            rhead += 1
            ws = watches[off - p]
            if not ws:
                continue
            w_keep = 0
            idx = 0
            n_ws = len(ws)
            while idx < n_ws:
                cid = ws[idx]
                idx += 1
                c = clauses_db[cid]
                if c is None:
                    continue
                if c[0] == -p:
                    c[0], c[1] = c[1], c[0]
                first = c[0]
                fv = val[off + first]
                if fv == 1:
                    ws[w_keep] = cid
                    w_keep += 1
                    continue
                moved = False
                for k in range(2, len(c)):
                    lk = c[k]
                    if val[off + lk] != -1:
                        c[1], c[k] = lk, c[1]
                        watches[off + lk].append(cid)
                        moved = True
                        break
                if moved:
                    continue
                ws[w_keep] = cid
                w_keep += 1
                if fv == -1:
                    while idx < n_ws:
                        ws[w_keep] = ws[idx]
                        w_keep += 1
                        idx += 1
                    del ws[w_keep:]
                    root_unsat = True
                    return
                val[off + first] = 1
                val[off - first] = -1
                rqueue.append(first)
            del ws[w_keep:]

    def add_clause(lits_seq: list[int]) -> None:
        nonlocal root_unsat
        s = set(lits_seq)
        for l in s:
            if -l in s:
                return
        key = tuple(sorted(s))
        cid = len(clauses_db)
        key_to_cids.setdefault(key, []).append(cid)
        if root_unsat:
            clauses_db.append(list(key))
            return
        for l in key:
            if val[off + l] == 1:
                clauses_db.append(list(key))
                return
        unass = [l for l in key if val[off + l] == 0]
        if len(unass) == 0:
            clauses_db.append(list(key))
            root_unsat = True
            return
        if len(unass) == 1:
            clauses_db.append(unass)
            root_propagate(unass[0])
            return
        false_lits = [l for l in key if val[off + l] == -1]
        c = unass + false_lits
        clauses_db.append(c)
        watches[off + c[0]].append(cid)
        watches[off + c[1]].append(cid)

    def del_clause(lits_seq: list[int]) -> None:
        s = set(lits_seq)
        for l in s:
            if -l in s:
                return
        key = tuple(sorted(s))
        cids = key_to_cids.get(key)
        if not cids:
            return
        cid = cids.pop()
        if not cids:
            del key_to_cids[key]
        clauses_db[cid] = None

    for cl in orig_clauses:
        add_clause(cl)

    def check_rup(lits: list[int]) -> bool:
        if root_unsat:
            return True
        n_l = len(lits)
        for i in range(n_l):
            li = lits[i]
            for j in range(i + 1, n_l):
                if li == -lits[j]:
                    return True
        trail: list[int] = []
        for l in lits:
            cur = val[off - l]
            if cur == -1:
                for ql in trail:
                    val[off + ql] = 0
                    val[off - ql] = 0
                return True
            if cur == 0:
                val[off - l] = 1
                val[off + l] = -1
                trail.append(-l)

        q_head = 0
        while q_head < len(trail):
            p = trail[q_head]
            q_head += 1
            neg_p = -p
            ws = watches[off + neg_p]
            if not ws:
                continue
            w_keep = 0
            idx = 0
            n_ws = len(ws)
            while idx < n_ws:
                cid = ws[idx]
                idx += 1
                c = clauses_db[cid]
                if c is None:
                    continue
                if c[0] == neg_p:
                    c[0], c[1] = c[1], c[0]
                first = c[0]
                fv = val[off + first]
                if fv == 1:
                    ws[w_keep] = cid
                    w_keep += 1
                    continue
                moved = False
                for k in range(2, len(c)):
                    lk = c[k]
                    if val[off + lk] != -1:
                        c[1], c[k] = lk, c[1]
                        watches[off + lk].append(cid)
                        moved = True
                        break
                if moved:
                    continue
                ws[w_keep] = cid
                w_keep += 1
                if fv == -1:
                    while idx < n_ws:
                        ws[w_keep] = ws[idx]
                        w_keep += 1
                        idx += 1
                    del ws[w_keep:]
                    for ql in trail:
                        val[off + ql] = 0
                        val[off - ql] = 0
                    return True
                val[off + first] = 1
                val[off - first] = -1
                trail.append(first)
            del ws[w_keep:]
        for ql in trail:
            val[off + ql] = 0
            val[off - ql] = 0
        return False

    n_add = 0
    derived_empty = False
    for is_del, lits in parsed_proof:
        if is_del:
            del_clause(lits)
        else:
            if not check_rup(lits):
                return False, n_add
            add_clause(lits)
            n_add += 1
            if len(lits) == 0:
                derived_empty = True
                break
    return derived_empty, n_add


def totalizer_atmost(lits: list[int], ub: int, top_id: int) -> tuple[list[list[int]], int]:
    n = len(lits)
    if ub >= n:
        return [], top_id
    if ub < 0:
        return [[]], top_id
    if ub == 0:
        return [[-int(x)] for x in lits], top_id
    clauses: list[list[int]] = []

    def _build(sub: list[int], cur_top: int) -> tuple[list[int], int]:
        if len(sub) == 1:
            return [sub[0]], cur_top
        mid = len(sub) // 2
        left_out, cur_top = _build(sub[:mid], cur_top)
        right_out, cur_top = _build(sub[mid:], cur_top)
        m_out = min(ub + 1, len(sub))
        out = [cur_top + 1 + i for i in range(m_out)]
        cur_top += m_out
        n_l = len(left_out)
        n_r = len(right_out)
        for a in range(n_l + 1):
            for b in range(n_r + 1):
                s = a + b
                if 1 <= s <= m_out:
                    cl: list[int] = []
                    if a > 0:
                        cl.append(-left_out[a - 1])
                    if b > 0:
                        cl.append(-right_out[b - 1])
                    cl.append(out[s - 1])
                    clauses.append(cl)
        return out, cur_top

    root_out, new_top = _build([int(x) for x in lits], top_id)
    clauses.append([-root_out[ub]])
    return clauses, new_top


def totalizer_atleast(lits: list[int], lb: int, top_id: int) -> tuple[list[list[int]], int]:
    if lb <= 0:
        return [], top_id
    n = len(lits)
    if lb > n:
        return [[]], top_id
    return totalizer_atmost([-int(x) for x in lits], n - lb, top_id)


# ===========================================================================
# 2. Manifest Check
# ===========================================================================

def verify_manifest(cert_root: Path) -> int:
    man_path = cert_root / "manifest.json"
    assert man_path.exists(), f"Missing {man_path}"
    manifest = json.loads(man_path.read_text(encoding="utf-8"))
    entries = manifest["files"]
    listed = set()
    for rel, info in entries.items():
        p = cert_root / rel
        assert p.exists(), f"Manifest references missing file: {rel}"
        data = p.read_bytes()
        assert len(data) == info["bytes"], f"Size mismatch for {rel}: {len(data)} != {info['bytes']}"
        h = hashlib.sha256(data).hexdigest()
        assert h == info["sha256"], f"SHA-256 mismatch for {rel}: {h} != {info['sha256']}"
        listed.add(p.resolve())

    on_disk = {
        p.resolve()
        for p in cert_root.rglob("*")
        if p.is_file() and p.resolve() != man_path.resolve()
    }
    assert on_disk == listed, f"Unlisted or extra files in certificates/: {on_disk ^ listed}"
    return len(entries)


# ===========================================================================
# 3. Classical Ramsey Exact Farkas & Excess Verification
# ===========================================================================

def _canon_ks(ks: tuple[int, ...]) -> tuple[int, ...]:
    return tuple(sorted(int(k) for k in ks))


def _lookup_ub(ks: tuple[int, ...], table: dict[tuple[int, ...], int]) -> int:
    ks = _canon_ks(ks)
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
        _lookup_ub(tuple(ks[i] - (1 if i == a else 0) for i in range(r)), table)
        for a in range(r)
    ]
    s = sum(x - 1 for x in subs)
    n_parity = s + 1
    if (n_parity % 2 == 1) and any(((x - 1) % 2 == 1) for x in subs):
        return s + 1
    return s + 2


def _get_groups(ks: tuple[int, ...], stab_colors: tuple[int, ...] | None = None) -> list[list[int]]:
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
    if len(ks) == 3 and ks[a] == 3 and b != a:
        oth_c = [c for c in range(3) if c != a and c != b][0]
        tot_m = (m * (m - 1)) // 2
        if ks[b] == 3:
            ub = min(ub, (m * m) // 4)
        if ks[oth_c] == 3:
            lb = max(lb, tot_m - (m * m) // 4)
    return lb, ub


def _get_group_perms(groups: list[list[int]], r: int) -> list[tuple[int, ...]]:
    g_perms = [list(itertools.permutations(g)) for g in groups]
    prod = 1
    for gp in g_perms:
        prod *= len(gp)
    if prod <= 720:
        out = []
        for combo in itertools.product(*g_perms):
            p = [0] * r
            for g_orig, g_perm in zip(groups, combo):
                for a, b in zip(g_orig, g_perm):
                    p[a] = b
            out.append(tuple(p))
        return out
    return [tuple(range(r))]


def _gen_sym_tuples(n: int, caps: tuple[int, ...], groups: list[list[int]]) -> list[tuple[int, ...]]:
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


def _build_sub_bounds_from_certs(
    ks: tuple[int, ...],
    table: dict[tuple[int, ...], int],
    cert_list: list[dict],
) -> dict:
    r = len(ks)
    caps = tuple(
        _lookup_ub(tuple(ks[i] - (1 if i == a else 0) for i in range(r)), table) - 1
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
            _lookup_ub(tuple(sub_ks[i] - (1 if i == j else 0) for i in range(sub_r)), table) - 1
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


def _verify_cherry_farkas_cert(
    ks: tuple[int, ...],
    n: int,
    table: dict[tuple[int, ...], int],
    fcert: dict,
    sub_edge_bounds: dict | None = None,
    extra_ub_constraints: list[dict] | None = None,
    stab_colors: tuple[int, ...] | None = None,
) -> None:
    r = len(ks)
    caps = tuple(
        _lookup_ub(tuple(ks[i] - (1 if i == a else 0) for i in range(r)), table) - 1
        for a in range(r)
    )
    if sum(caps) < n - 1:
        assert fcert.get("method") == "trivial"
        return

    groups = _get_groups(ks, stab_colors=stab_colors)
    tups = _gen_sym_tuples(n, caps, groups)
    if not tups:
        assert fcert.get("method") == "trivial"
        return

    assert fcert.get("method") != "trivial", f"Unexpected trivial marker for non-empty {ks} n={n}"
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
    orbs_map: dict[tuple, int] = {}
    tri_orb: dict[tuple[int, int, int], int] = {}
    orb_sizes: list[int] = []
    for t in tris:
        per_g: list[list[int]] = [[] for _ in range(ng)]
        for x in t:
            per_g[gid[x]].append(x)
        key_parts = []
        for lst in per_g:
            cnts: dict[int, int] = {}
            for x in lst:
                cnts[x] = cnts.get(x, 0) + 1
            key_parts.append(tuple(sorted(cnts.values())))
        ok_t = tuple(key_parts)
        if ok_t not in orbs_map:
            orbs_map[ok_t] = len(orbs_map)
            orb_sizes.append(0)
        oid = orbs_map[ok_t]
        tri_orb[t] = oid
        orb_sizes[oid] += 1

    nt = len(tups)
    ntr = len(orbs_map)
    assert fcert["nt_checked"] == nt, f"nt mismatch for {ks} n={n}: {fcert['nt_checked']} != {nt}"
    assert fcert["ntr_checked"] == ntr

    sum_d = [[0] * r for _ in range(nt)]
    sum_dd1 = [[0] * r for _ in range(nt)]
    sum_dab = [[[0] * r for _ in range(r)] for _ in range(nt)]
    for j, tp in enumerate(tups):
        g_sum = [sum(tp[idx] for idx in g) for g in groups]
        g_sum2 = [sum(tp[idx] * tp[idx] for idx in g) for g in groups]
        g_dd1 = [sum(tp[idx] * (tp[idx] - 1) for idx in g) for g in groups]
        sd_j = sum_d[j]
        sdd_j = sum_dd1[j]
        sdab_j = sum_dab[j]
        for a in range(r):
            ga = gid[a]
            mult_a = W // sz[ga]
            sd_j[a] = mult_a * g_sum[ga]
            sdd_j[a] = mult_a * g_dd1[ga]
        for a in range(r):
            ga = gid[a]
            for b in range(a + 1, r):
                gb = gid[b]
                if ga == gb:
                    sdab_j[a][b] = (W // (sz[ga] * (sz[ga] - 1))) * (g_sum[ga] * g_sum[ga] - g_sum2[ga])
                else:
                    sdab_j[a][b] = (W // (sz[ga] * sz[gb])) * g_sum[ga] * g_sum[gb]

    eq_tup_rows: list[list[int]] = []
    eq_tri_rows: list[list[int]] = []
    eq_rhs: list[int] = []
    seen_eq: set[tuple] = set()

    eq_tup_rows.append([1] * nt)
    eq_tri_rows.append([0] * ntr)
    eq_rhs.append(1)

    eq_tup_rows.append([0] * nt)
    eq_tri_rows.append([6 * sz_o for sz_o in orb_sizes])
    eq_rhs.append((n - 1) * (n - 2))

    for a in range(r):
        t_row = [0] * ntr
        for b in range(r):
            key = tuple(sorted((a, a, b)))
            if key in tri_orb:
                t_row[tri_orb[key]] -= 2 * W * (3 if b == a else 1)
        col_a = [sum_dd1[j][a] for j in range(nt)]
        sig = (tuple(col_a), tuple(t_row), 0)
        if sig not in seen_eq:
            seen_eq.add(sig)
            eq_tup_rows.append(col_a)
            eq_tri_rows.append(t_row)
            eq_rhs.append(0)

    for a in range(r):
        for b in range(a + 1, r):
            t_row = [0] * ntr
            for c in range(r):
                key = tuple(sorted((a, b, c)))
                if key in tri_orb:
                    t_row[tri_orb[key]] -= W * (2 if (c == a or c == b) else 1)
            col_ab = [sum_dab[j][a][b] for j in range(nt)]
            sig = (tuple(col_ab), tuple(t_row), 0)
            if sig not in seen_eq:
                seen_eq.add(sig)
                eq_tup_rows.append(col_ab)
                eq_tri_rows.append(t_row)
                eq_rhs.append(0)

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
                sc.append(_lookup_ub(tuple(sks), table) - 1)
        sub_caps.append(sc)

    ub_tup_rows: list[list[int]] = []
    ub_tri_rows: list[list[int]] = []
    ub_rhs: list[int] = []
    seen_ub: set[tuple] = set()

    def _add_ub(rt: list[int], rz: list[int], rv: int):
        sig = (tuple(rt), tuple(rz), rv)
        if sig not in seen_ub:
            seen_ub.add(sig)
            ub_tup_rows.append(rt)
            ub_tri_rows.append(rz)
            ub_rhs.append(rv)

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
            lb_vec = [0] * (m_hi + 1)
            ub_vec = [0] * (m_hi + 1)
            for m in range(m_hi + 1):
                if sub_edge_bounds is not None and (a, b, m) in sub_edge_bounds:
                    lb, ub = sub_edge_bounds[(a, b, m)]
                else:
                    ub = (m * min(max(0, m - 1), cap_b)) // 2
                    lb = (m * max(0, (m - 1) - cap_others) + 1) // 2
                    lb, ub = _apply_mantel_2col(ks, a, b, m, lb, ub)
                lb_vec[m] = lb
                ub_vec[m] = ub
            neg_acc_u = [0] * nt
            acc_l = [0] * nt
            for j, tp in enumerate(tups):
                su = 0
                sl = 0
                for idx_g in groups[ga]:
                    mc = tp[idx_g]
                    su += ub_vec[mc]
                    sl += lb_vec[mc]
                neg_acc_u[j] = -mult_g * su
                acc_l[j] = mult_g * sl
            tr_u = [0] * ntr
            tr_u[tri_orb[key]] = W * mult
            tr_l = [0] * ntr
            tr_l[tri_orb[key]] = -W * mult
            _add_ub(neg_acc_u, tr_u, 0)
            _add_ub(acc_l, tr_l, 0)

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
            lb_vec = [m_dict[m][0] for m in range(m_hi + 1)]
            ub_vec = [m_dict[m][1] for m in range(m_hi + 1)]
            neg_acc_u = [0] * nt
            acc_l = [0] * nt
            for j, tp in enumerate(tups):
                su = 0
                sl = 0
                for idx_g in groups[ga]:
                    mc = tp[idx_g]
                    su += ub_vec[mc]
                    sl += lb_vec[mc]
                neg_acc_u[j] = -mult_g * su
                acc_l[j] = mult_g * sl
            tr_u = [0] * ntr
            tr_u[tri_orb[key1]] += W * m1
            tr_u[tri_orb[key2]] += W * m2
            tr_l = [0] * ntr
            tr_l[tri_orb[key1]] -= W * m1
            tr_l[tri_orb[key2]] -= W * m2
            _add_ub(neg_acc_u, tr_u, 0)
            _add_ub(acc_l, tr_l, 0)

    if extra_ub_constraints:
        for ec in extra_ub_constraints:
            cols_s = ec["colors"]
            sgn = int(ec["sign"])
            rhs_two_e = int(ec["rhs_two_e"])
            row_t = [sgn * n * sum(sum_d[j][b] for b in cols_s) for j in range(nt)]
            ub_tup_rows.append(row_t)
            ub_tri_rows.append([0] * ntr)
            ub_rhs.append(sgn * W * rhs_two_e)

    Y_ub = [int(v) for v in fcert["y_ub_int"]]
    Y_eq = [int(v) for v in fcert["y_eq_int"]]
    assert len(Y_ub) == len(ub_tup_rows), f"Y_ub len mismatch on {ks} n={n}: {len(Y_ub)} != {len(ub_tup_rows)}"
    assert len(Y_eq) == len(eq_tup_rows), f"Y_eq len mismatch on {ks} n={n}: {len(Y_eq)} != {len(eq_tup_rows)}"
    assert all(y >= 0 for y in Y_ub), f"Negative dual Y_ub on {ks} n={n}"

    rc_tup = [0] * nt
    for i, yv in enumerate(Y_ub):
        if yv:
            row = ub_tup_rows[i]
            for j, a_v in enumerate(row):
                if a_v:
                    rc_tup[j] += yv * a_v
    for i, yv in enumerate(Y_eq):
        if yv:
            row = eq_tup_rows[i]
            for j, a_v in enumerate(row):
                if a_v:
                    rc_tup[j] += yv * a_v
    assert min(rc_tup) >= 0, f"Negative rc_tup={min(rc_tup)} on {ks} n={n}"

    rc_tri = [0] * ntr
    for i, yv in enumerate(Y_ub):
        if yv:
            row = ub_tri_rows[i]
            for j, a_v in enumerate(row):
                if a_v:
                    rc_tri[j] += yv * a_v
    for i, yv in enumerate(Y_eq):
        if yv:
            row = eq_tri_rows[i]
            for j, a_v in enumerate(row):
                if a_v:
                    rc_tri[j] += yv * a_v
    assert min(rc_tri) >= 0, f"Negative rc_tri={min(rc_tri)} on {ks} n={n}"

    rhs_dot = sum(ub_rhs[i] * Y_ub[i] for i in range(len(Y_ub))) + sum(
        eq_rhs[i] * Y_eq[i] for i in range(len(Y_eq))
    )
    assert rhs_dot < 0 and str(rhs_dot) == str(fcert["rhs_dot_int"]), (
        f"Invalid rhs_dot on {ks} n={n}: computed {rhs_dot}, cert {fcert['rhs_dot_int']}"
    )


def _verify_track_data(data: dict, override_base: dict[tuple[int, ...], int] | None = None, is_sensitivity: bool = False) -> int:
    if not is_sensitivity:
        base_table = {tuple(json.loads(k)): int(v) for k, v in data["base_table"].items()}
        results = data["results"]
    else:
        base_table = override_base
        results = data

    t_cur = dict(base_table)
    checked = 0
    for rec in results:
        ks = tuple(int(v) for v in rec["ks"])
        base_direct = _lookup_ub(ks, base_table)
        cur_in = _lookup_ub(ks, t_cur)
        assert rec["baseline_track_ub"] == base_direct
        assert rec["input_ub"] == cur_in
        cert_ub = int(rec["certified_ub"])
        assert cert_ub <= cur_in
        assert rec["gain_vs_track_baseline"] == base_direct - cert_ub
        method = rec["method"]
        if method in ("L1_LP", "L2_LP"):
            assert cert_ub < cur_in
            sb = None
            if method == "L2_LP":
                sub_certs = rec["referenced_sub_certs"]
                for sc in sub_certs:
                    sk = tuple(int(v) for v in sc["sub_ks"])
                    m_val = int(sc["m"])
                    cols = [int(v) for v in sc["colors"]]
                    sc_stab = tuple(int(v) for v in sc.get("stab_colors", cols))
                    bt = sc["bound_type"]
                    bval = int(sc["bound_val"])
                    if bt == "infeasible_order":
                        _verify_cherry_farkas_cert(sk, m_val, t_cur, sc["farkas"], stab_colors=sc_stab)
                    elif bt == "lower":
                        assert int(sc["cut_rhs_two_e"]) == 2 * (bval - 1)
                        _verify_cherry_farkas_cert(
                            sk, m_val, t_cur, sc["farkas"],
                            extra_ub_constraints=[{"colors": cols, "sign": +1, "rhs_two_e": 2 * (bval - 1)}],
                            stab_colors=sc_stab,
                        )
                    elif bt == "upper":
                        assert int(sc["cut_rhs_two_e"]) == 2 * (bval + 1)
                        _verify_cherry_farkas_cert(
                            sk, m_val, t_cur, sc["farkas"],
                            extra_ub_constraints=[{"colors": cols, "sign": -1, "rhs_two_e": 2 * (bval + 1)}],
                            stab_colors=sc_stab,
                        )
                    else:
                        raise AssertionError(f"Unknown bound_type {bt}")
                sb = _build_sub_bounds_from_certs(ks, t_cur, sub_certs)
            _verify_cherry_farkas_cert(ks, cert_ub, t_cur, rec["parent_farkas"], sub_edge_bounds=sb)
            checked += 1
        elif method == "recurrence_from_certified":
            assert cert_ub == cur_in and cert_ub < base_direct
        elif method == "baseline":
            assert cert_ub == cur_in == base_direct
        else:
            raise AssertionError(f"Unknown Ramsey method: {method}")

        if cert_ub < t_cur.get(ks, 10**9):
            t_cur[ks] = cert_ub
    return checked


def verify_ramsey_all(ramsey_dir: Path) -> dict[str, int]:
    track_a = json.loads((ramsey_dir / "CERT_RAMSEY_TRACK_A.json").read_text(encoding="utf-8"))
    n_a = _verify_track_data(track_a)

    track_b = json.loads((ramsey_dir / "CERT_RAMSEY_TRACK_B.json").read_text(encoding="utf-8"))
    n_b = _verify_track_data(track_b)
    base_b = {tuple(json.loads(k)): int(v) for k, v in track_b["base_table"].items()}
    base_b[(3, 3, 3, 3)] = 60
    n_sens = _verify_track_data(track_b["sensitivity_r3333_le_60"], override_base=base_b, is_sensitivity=True)

    # 2-colour Angeltveit-McKay excess & R(5,7) <= 137 Farkas check
    excess = json.loads((ramsey_dir / "CERT_RAMSEY_2COLOR_EXCESS.json").read_text(encoding="utf-8"))
    r45_e = {24: 132, 23: 122, 22: 114, 21: 107, 20: 100, 19: 92, 18: 85, 17: 79, 16: 72}
    for n in (49, 48, 47, 46):
        rec = excess["r55_excess_audit"][str(n)]
        exs = []
        for d in range(n - 25, 25):
            m = n - 1 - d
            if m in r45_e and d in r45_e:
                ex_lb = Fraction(m * (m - 1), 2) - Fraction(r45_e[m]) - Fraction(r45_e[d]) - Fraction(d * (n - 2 * d), 2)
                exs.append(ex_lb)
        assert Fraction(rec["min_excess_lb"]) == min(exs)
        assert rec["refutes_n_by_excess"] == (min(exs) > 0)

    base_a = {tuple(json.loads(k)): int(v) for k, v in track_a["base_table"].items()}
    pre_census_base = {**base_a, (5, 7): 143, (5, 8): 216, (6, 7): 298}
    r57 = excess["two_color_cherry_lp_audit"]["[5, 7]"]
    assert r57["l1_lp_ub"] == 137 and r57["farkas"] is not None
    _verify_cherry_farkas_cert((5, 7), 137, pre_census_base, r57["farkas"])
    r67 = excess["two_color_cherry_lp_audit"]["[6, 7]"]
    assert r67["l1_lp_ub"] == 288 and r67["farkas"] is not None
    t2_pre = {**pre_census_base, (5, 7): 137}
    _verify_cherry_farkas_cert((6, 7), 288, t2_pre, r67["farkas"])

    rig = excess["r335_k56_rigidity"]
    assert rig["N"] == 56 and rig["forced_degree_triple"] == [13, 13, 29]
    assert rig["global_edges"] == {"R": 364, "B": 364, "G": 812}
    assert rig["pointwise_NR_edges"] == {"R": 0, "B": 26, "G": 52}
    assert rig["forced_global_triangles"] == {
        "RRR": 0, "BBB": 0, "RRB": 1456, "BBR": 1456,
        "RRG": 2912, "BBG": 2912, "RBG": 3640,
        "GGR": 5824, "GGB": 5824, "GGG": 3696,
    }
    assert rig["avg_NG_edges"] == {"R": 104, "B": 104, "G": 198}
    assert rig["avg_cross_NR_NB_edges"] == {"R": 52, "B": 52, "G": 65}
    return {"track_a_lp": n_a, "track_b_lp": n_b, "sens_60_lp": n_sens, "two_col_r57": 137, "two_col_r67": 288, "r335_k56": 56}


# ===========================================================================
# 3b. R(4,6) Frontier: Zero-R(3,6)-Census Tetrahedral+Excess UB, Exoo 37, & K_36
# ===========================================================================

def _g6_to_adj(s: str) -> tuple[int, list[int]]:
    b = s.strip().encode("ascii")
    assert b[0] != 126
    n = b[0] - 63
    bits = [(c - 63) >> sh & 1 for c in b[1:] for sh in range(5, -1, -1)]
    adj = [0] * n
    k = 0
    for j in range(1, n):
        for i in range(j):
            if bits[k]:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
            k += 1
    return n, adj


def _count_cliques_bitmask(adj: list[int], n: int, k: int) -> int:
    all_m = (1 << n) - 1
    total = 0

    def rec(need: int, mask: int) -> int:
        if need == 1:
            return mask.bit_count()
        if mask.bit_count() < need:
            return 0
        acc = 0
        mm = mask
        while mm.bit_count() >= need:
            lb = mm & -mm
            v = lb.bit_length() - 1
            mm ^= lb
            nxt = mm & adj[v]
            acc += nxt.bit_count() if need == 2 else rec(need - 1, nxt)
        return acc

    for v in range(n - k + 1):
        gt_m = all_m ^ ((1 << (v + 1)) - 1)
        total += rec(k - 1, adj[v] & gt_m)
    return total


def _canon_graph_wl(adj: list[int], n: int) -> int:
    colors = [adj[i].bit_count() for i in range(n)]

    def refine(cols: list[int]) -> list[int]:
        while True:
            sigs = [
                (cols[i], tuple(sorted(cols[j] for j in range(n) if (adj[i] >> j) & 1)))
                for i in range(n)
            ]
            uniq = {s: idx for idx, s in enumerate(sorted(set(sigs)))}
            new_cols = [uniq[s] for s in sigs]
            if len(set(new_cols)) == len(set(cols)):
                return new_cols
            cols = new_cols

    best: int | None = None

    def search(cols: list[int]) -> None:
        nonlocal best
        cols = refine(cols)
        buckets: dict[int, list[int]] = {}
        for v, c in enumerate(cols):
            buckets.setdefault(c, []).append(v)
        if len(buckets) == n:
            order = [buckets[c][0] for c in sorted(buckets)]
            code = 0
            for a in range(n):
                row = adj[order[a]]
                for b in range(a + 1, n):
                    code = (code << 1) | ((row >> order[b]) & 1)
            if best is None or code < best:
                best = code
            return
        tc = min((c for c, vs in buckets.items() if len(vs) > 1), key=lambda c: (len(buckets[c]), c))
        for v in buckets[tc]:
            search([c * 2 + (1 if u == v else 0) for u, c in enumerate(cols)])

    search(colors)
    assert best is not None
    return best


def verify_r46_frontier(ramsey_dir: Path) -> dict[str, int]:
    p = ramsey_dir / "CERT_R46_FRONTIER.json"
    data = json.loads(p.read_text(encoding="utf-8"))

    # 1. Verify unique R(4,5,23, e=101) graph
    n23, adj23 = _g6_to_adj(data["r45_23_101_g6"])
    comp23 = [((1 << n23) - 1) ^ (1 << v) ^ adj23[v] for v in range(n23)]
    assert n23 == 23 and sum(a.bit_count() for a in adj23) // 2 == 101
    assert _count_cliques_bitmask(adj23, n23, 4) == 0
    assert _count_cliques_bitmask(comp23, n23, 5) == 0
    t3_101 = _count_cliques_bitmask(adj23, n23, 3)
    assert t3_101 == int(data["r45_23_101_t3"]) == 96

    # 2. Independently recompute zero-R(3,6)-census Tetrahedral + Edge-Excess proof at n=42, n=41
    emin_35 = {int(k): int(v) for k, v in data["emin_35"].items()}
    assert emin_35 == {0: 0, 1: 0, 2: 0, 3: 0, 4: 0, 5: 1, 6: 2, 7: 3, 8: 4, 9: 7, 10: 10, 11: 15, 12: 20, 13: 26}
    r45_e = {int(k): (int(v[0]), int(v[1])) for k, v in data["r45_e_bounds"].items()}
    dp_by_m: dict[int, dict[int, int]] = {}
    for m, (elo, ehi) in r45_e.items():
        if m < 21:
            continue
        d_lo_m, d_hi_m = max(0, m - 18), min(13, m - 1)
        dp: dict[tuple[int, int], int] = {(0, 0): 0}
        for _ in range(m):
            ndp: dict[tuple[int, int], int] = {}
            for (cnt, ds), val in dp.items():
                for d_i in range(d_lo_m, d_hi_m + 1):
                    ns = ds + d_i
                    if ns <= 2 * ehi:
                        nv = val + emin_35[d_i]
                        kk = (cnt + 1, ns)
                        if kk not in ndp or nv < ndp[kk]:
                            ndp[kk] = nv
            dp = ndp
        dp_by_m[m] = {em: (dp[(m, 2 * em)] + 2) // 3 for em in range(elo, ehi + 1) if (m, 2 * em) in dp}

    proofs = data["zero_r36_census_tetrahedral_excess_proofs"]
    for n in (42, 41):
        rec_n = proofs[str(n)]
        d_lo = max(0, n - 25)
        d_hi = min(17, n - 1)
        for c_str, c_rec in rec_n.items():
            c_val = int(c_str)
            worst = None
            for d in range(d_lo, d_hi + 1):
                m = n - 1 - d
                elo, ehi = r45_e[m]
                for ep in range(0, (5 * d) // 2 + 1):
                    q_div, r_mod = divmod(2 * ep, 5)
                    c2p_ub = q_div * 10 + (r_mod * (r_mod - 1) // 2)
                    for em in range(elo, ehi + 1):
                        t3_lb = t3_101 if (m == 23 and em == 101) else dp_by_m[m][em]
                        ex2 = Fraction(em - ep) - Fraction(d * (n - 2 * d), 2)
                        tau3_lb = Fraction(t3_lb) + (Fraction(d - 2) - Fraction(n - 3, 3)) * ep - Fraction(c2p_ub)
                        w_val = c_val * ex2 + tau3_lb
                        if worst is None or w_val < worst:
                            worst = w_val
            assert worst is not None and worst > 0
            assert worst == Fraction(int(c_rec["W_num"]), int(c_rec["W_den"]))

    # 3. Verify all 37 Exoo (4,6,35) witnesses, pairwise non-isomorphism, and sum_ex2 == sum_tau3 == 0
    exoo_g6s = data["exoo_37_k35_g6"]
    assert len(exoo_g6s) == 37
    codes: set[int] = set()
    for g6 in exoo_g6s:
        nv, adj = _g6_to_adj(g6)
        assert nv == 35
        comp = [((1 << nv) - 1) ^ (1 << v) ^ adj[v] for v in range(nv)]
        assert _count_cliques_bitmask(adj, nv, 4) == 0
        assert _count_cliques_bitmask(comp, nv, 6) == 0
        codes.add(_canon_graph_wl(adj, nv))
        s_ex2 = Fraction(0)
        s_tau3 = Fraction(0)
        for v in range(nv):
            dv = adj[v].bit_count()
            p_vs = [u for u in range(nv) if (adj[v] >> u) & 1]
            m_vs = [u for u in range(nv) if u != v and not ((adj[v] >> u) & 1)]
            pa = [0] * len(p_vs)
            for i in range(len(p_vs)):
                for j in range(i + 1, len(p_vs)):
                    if (adj[p_vs[i]] >> p_vs[j]) & 1:
                        pa[i] |= 1 << j
                        pa[j] |= 1 << i
            ma = [0] * len(m_vs)
            for i in range(len(m_vs)):
                for j in range(i + 1, len(m_vs)):
                    if (adj[m_vs[i]] >> m_vs[j]) & 1:
                        ma[i] |= 1 << j
                        ma[j] |= 1 << i
            ep = sum(a.bit_count() for a in pa) // 2
            c2p = sum(a.bit_count() * (a.bit_count() - 1) // 2 for a in pa)
            em = sum(a.bit_count() for a in ma) // 2
            tm = _count_cliques_bitmask(ma, len(m_vs), 3)
            s_ex2 += Fraction(em - ep) - Fraction(dv * (nv - 2 * dv), 2)
            s_tau3 += Fraction(tm) + (Fraction(dv - 2) - Fraction(nv - 3, 3)) * ep - Fraction(c2p)
        assert s_ex2 == 0 and s_tau3 == 0
    assert len(codes) == 37

    # 4. Verify best K_36 near-witness exact conflict count
    nw = data["best_k36_near_witness"]
    n36 = int(nw["n"])
    assert n36 == 36
    adj36 = [int(x) for x in nw["adj_r"]]
    assert len(adj36) == 36
    for u in range(36):
        assert 0 <= adj36[u] < (1 << 36) and not ((adj36[u] >> u) & 1)
        for v in range(u + 1, 36):
            assert ((adj36[u] >> v) & 1) == ((adj36[v] >> u) & 1)
    comp36 = [((1 << 36) - 1) ^ (1 << v) ^ adj36[v] for v in range(36)]
    r4_36 = _count_cliques_bitmask(adj36, 36, 4)
    b6_36 = _count_cliques_bitmask(comp36, 36, 6)
    bk4_36 = _count_cliques_bitmask(comp36, 36, 4)
    assert r4_36 == int(nw["red_k4_conflicts"]) and b6_36 == int(nw["blue_k6_conflicts"])
    assert r4_36 + b6_36 == int(nw["total_conflicts"]) <= 12
    assert bk4_36 == int(nw["blue_k4"])

    return {
        "r46_ub_tau3_verified": 41,
        "exoo_37_unique_verified": len(codes),
        "k36_min_conflicts": r4_36 + b6_36,
    }


# ===========================================================================
# 4. Blow-Up Flag Algebra SDP Verification
# ===========================================================================

def _set_partitions(n: int) -> list[list[list[int]]]:
    if n == 0:
        return [[]]
    first = n - 1
    out = []
    for part in _set_partitions(n - 1):
        for i in range(len(part)):
            new_p = [g[:] for g in part]
            new_p[i].append(first)
            out.append(new_p)
        out.append(part + [[first]])
    return out


def _has_subgraph(adj: list[list[int]], color: int, gname: str) -> bool:
    p = len(adj)
    if gname == "K3":
        return any(
            adj[a][b] == color and adj[a][c] == color and adj[b][c] == color
            for a in range(p) for b in range(a + 1, p) for c in range(b + 1, p)
        )
    if gname == "C4":
        for a, b, c, d in itertools.combinations(range(p), 4):
            if (adj[a][b] == color and adj[b][c] == color and adj[c][d] == color and adj[d][a] == color):
                return True
            if (adj[a][b] == color and adj[b][d] == color and adj[d][c] == color and adj[c][a] == color):
                return True
            if (adj[a][c] == color and adj[c][b] == color and adj[b][d] == color and adj[d][a] == color):
                return True
        return False
    if gname == "K4-":
        for sub in itertools.combinations(range(p), 4):
            if sum(1 for i in range(4) for j in range(i + 1, 4) if adj[sub[i]][sub[j]] == color) >= 5:
                return True
        return False
    if gname == "K4":
        return any(
            all(adj[sub[i]][sub[j]] == color for i in range(4) for j in range(i + 1, 4))
            for sub in itertools.combinations(range(p), 4)
        )
    raise ValueError(gname)


def _canon_graph_tuple(adj: list[list[int]], perms: list[tuple[int, ...]]) -> tuple[int, ...]:
    n = len(adj)
    best = None
    for perm in perms:
        cur = tuple(adj[perm[i]][perm[j]] for i in range(n) for j in range(i + 1, n))
        if best is None or cur < best:
            best = cur
    return best


def verify_flag_blowup_sdp(ramsey_dir: Path) -> int:
    data = json.loads((ramsey_dir / "CERT_FLAG_BLOWUP_SDP.json").read_text(encoding="utf-8"))
    results = data["results"]
    for entry in results:
        l = int(entry["l"])
        targets = entry["targets"]
        k = len(targets)
        color_sym = bool(entry["color_sym"])
        L_bits = int(entry["L_bits"])
        scale_sq = 1 << (2 * L_bits)

        perms_l = list(itertools.permutations(range(l)))
        color_perms = (
            list(itertools.permutations(range(1, k + 1)))
            if (color_sym and len(set(targets)) == 1)
            else [tuple(range(1, k + 1))]
        )
        seen: set[tuple[int, ...]] = set()
        flags: list[list[list[int]]] = []
        for parts in _set_partitions(l):
            p = len(parts)
            n_pairs = p * (p - 1) // 2
            if n_pairs == 0:
                adj_full = [[0] * l for _ in range(l)]
                ck = _canon_graph_tuple(adj_full, perms_l)
                if ck not in seen:
                    seen.add(ck)
                    flags.append(adj_full)
                continue
            pair_list = [(i, j) for i in range(p) for j in range(i + 1, p)]
            for cols in itertools.product(range(1, k + 1), repeat=n_pairs):
                adj_red = [[0] * p for _ in range(p)]
                for (u, v), c in zip(pair_list, cols):
                    adj_red[u][v] = c
                    adj_red[v][u] = c
                if any(_has_subgraph(adj_red, ci, gname) for ci, gname in enumerate(targets, start=1)):
                    continue
                v_to_part = [0] * l
                for pi, grp in enumerate(parts):
                    for v in grp:
                        v_to_part[v] = pi
                adj_full = [
                    [0 if (a == b or v_to_part[a] == v_to_part[b]) else adj_red[v_to_part[a]][v_to_part[b]] for b in range(l)]
                    for a in range(l)
                ]
                best = None
                for cp in color_perms:
                    cmap = [0] + list(cp)
                    adj_c = [[cmap[adj_full[i][j]] for j in range(l)] for i in range(l)]
                    ck = _canon_graph_tuple(adj_c, perms_l)
                    if best is None or ck < best:
                        best = ck
                if best not in seen:
                    seen.add(best)
                    adj_can = [[0] * l for _ in range(l)]
                    pos = 0
                    for i in range(l):
                        for j in range(i + 1, l):
                            adj_can[i][j] = best[pos]
                            adj_can[j][i] = best[pos]
                            pos += 1
                    flags.append(adj_can)

        N = len(flags)
        assert N == entry["num_flags"]
        comb_l2 = l * (l - 1) // 2
        d0_num = [sum(1 for a in range(l) for b in range(a + 1, l) if F[a][b] == 0) for F in flags]

        # Reconstruct P_num per (s, sig_key) matching type_certs
        by_s: dict[int, list[dict]] = {}
        for tc in entry["type_certs"]:
            by_s.setdefault(int(tc["s"]), []).append(tc)

        total_tr_frac = [Fraction(0) for _ in range(N)]
        for s, tcs in by_s.items():
            m = (l + s) // 2
            assert 2 * m - s == l
            denom = math.perm(l, s) * math.comb(l - s, m - s)
            perms_m_root = [tuple(range(s)) + rest for rest in itertools.permutations(range(s, m))]
            type_ext_map: dict[tuple[int, ...], dict[tuple[int, ...], int]] = {}
            for F in flags:
                for theta in itertools.permutations(range(l), s):
                    sk = tuple(F[theta[a]][theta[b]] for a in range(s) for b in range(a + 1, s))
                    if sk not in type_ext_map:
                        type_ext_map[sk] = {}
                    rem = [v for v in range(l) if v not in theta]
                    for S1 in itertools.combinations(rem, m - s):
                        v1 = list(theta) + list(S1)
                        adj1 = [[F[v1[a]][v1[b]] for b in range(m)] for a in range(m)]
                        ck1 = _canon_graph_tuple(adj1, perms_m_root)
                        if ck1 not in type_ext_map[sk]:
                            type_ext_map[sk][ck1] = len(type_ext_map[sk])

            for tc in tcs:
                sk = tuple(int(v) for v in tc["sig_key"])
                p = len(type_ext_map[sk])
                assert p == int(tc["p"]) and denom == int(tc["denom"])
                L_int = [[int(v) for v in row] for row in tc["L_int"]]
                assert len(L_int) == p
                ncols = len(L_int[0])
                Q_int = [
                    [sum(L_int[a][k_i] * L_int[b][k_i] for k_i in range(ncols)) for b in range(p)]
                    for a in range(p)
                ]
                for fi, F in enumerate(flags):
                    P_mat = [[0] * p for _ in range(p)]
                    for theta in itertools.permutations(range(l), s):
                        sk_cur = tuple(F[theta[a]][theta[b]] for a in range(s) for b in range(a + 1, s))
                        if sk_cur != sk:
                            continue
                        tset = set(theta)
                        rem = [v for v in range(l) if v not in tset]
                        for S1 in itertools.combinations(rem, m - s):
                            s1set = set(S1)
                            S2 = [v for v in rem if v not in s1set]
                            v1 = list(theta) + list(S1)
                            v2 = list(theta) + list(S2)
                            adj1 = [[F[v1[a]][v1[b]] for b in range(m)] for a in range(m)]
                            adj2 = [[F[v2[a]][v2[b]] for b in range(m)] for a in range(m)]
                            i1 = type_ext_map[sk][_canon_graph_tuple(adj1, perms_m_root)]
                            i2 = type_ext_map[sk][_canon_graph_tuple(adj2, perms_m_root)]
                            P_mat[i1][i2] += 1
                            P_mat[i2][i1] += 1
                    tr_int = sum(Q_int[a][b] * (P_mat[a][b] // 2) for a in range(p) for b in range(p))
                    total_tr_frac[fi] += Fraction(tr_int, scale_sq * denom)

        alpha_cert = min(Fraction(d0_num[fi], comb_l2) - total_tr_frac[fi] for fi in range(N))
        assert alpha_cert == Fraction(int(entry["alpha_cert_num"]), int(entry["alpha_cert_den"]))
        expected_ub = ((alpha_cert.denominator // alpha_cert.numerator) + 1) if alpha_cert > 0 else None
        assert expected_ub == entry["ramsey_ub"]
    return len(results)


def verify_ramsey_turan_dag(ramsey_dir: Path) -> int:
    """Pure-stdlib verifier for CERT_RAMSEY_TURAN_DAG.json (Recursive Stab(C) Ramsey-Turan Farkas DAG)."""
    c = json.loads((ramsey_dir / "CERT_RAMSEY_TURAN_DAG.json").read_text(encoding="utf-8"))
    checks = 0

    clean_track_a = {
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
    clean_track_b = {
        **clean_track_a,
        (3, 3, 3, 3): 61,
        (3, 3, 6): 86,
        (3, 3, 7): 125, (3, 3, 8): 173, (3, 3, 9): 241, (3, 3, 10): 309,
        (3, 3, 11): 401, (3, 3, 12): 505, (3, 3, 13): 620, (3, 3, 14): 748, (3, 3, 15): 892,
        (3, 4, 4): 73, (3, 4, 5): 137, (3, 4, 6): 247, (3, 4, 7): 409, (3, 4, 8): 626,
        (3, 5, 5): 316, (3, 5, 6): 622,
        (4, 4, 4): 198,
        (3, 3, 4, 4): 442, (3, 4, 4, 4): 1521, (4, 4, 4, 4): 6082,
    }
    clean_am24 = {
        24: (116, 132), 23: (101, 122), 22: (88, 114), 21: (77, 107),
        20: (68, 100), 19: (57, 92), 18: (50, 85), 17: (41, 79), 16: (32, 72),
        15: (27, 66), 14: (22, 60), 13: (17, 53), 12: (12, 48), 11: (10, 40),
        10: (8, 33), 9: (6, 27), 8: (4, 21), 7: (3, 16), 6: (2, 12),
        5: (1, 8), 4: (0, 5), 3: (0, 3), 2: (0, 1), 1: (0, 0), 0: (0, 0),
    }

    def ub_lookup_indep(ks: tuple[int, ...], tbl: dict[tuple[int, ...], int]) -> int:
        ks = tuple(sorted(int(x) for x in ks))
        if not ks or ks[0] <= 1:
            return 1
        gt2 = tuple(x for x in ks if x > 2)
        if not gt2:
            return 2
        if len(gt2) == 1:
            return gt2[0]
        if gt2 in tbl:
            return tbl[gt2]
        r = len(gt2)
        subs = [ub_lookup_indep(tuple(gt2[i] - (1 if i == a else 0) for i in range(r)), tbl) for a in range(r)]
        s = sum(x - 1 for x in subs)
        if ((s + 1) % 2 == 1) and any(((x - 1) % 2 == 1) for x in subs):
            return s + 1
        return s + 2

    def turan_lb_indep(m: int, alpha_max: int) -> int:
        if m <= 1:
            return 0
        if alpha_max <= 0:
            return 10**8
        if alpha_max >= m:
            return 0
        q, rem = divmod(m, alpha_max)
        return (alpha_max - rem) * (q * (q - 1) // 2) + rem * ((q + 1) * q // 2)

    def canon_cols_indep(sub_ks: tuple[int, ...], cols: tuple[int, ...]) -> tuple[int, ...]:
        cks = tuple(sorted(sub_ks[c] for c in cols))
        used: set[int] = set()
        out = []
        for ck in cks:
            for idx_i, val in enumerate(sub_ks):
                if val == ck and idx_i not in used:
                    used.add(idx_i)
                    out.append(idx_i)
                    break
        return tuple(sorted(out))

    def elem_bounds_indep(sub_ks, m, cols, sub_caps, tbl, use_am):
        if m <= 1:
            return (0, 0)
        tot_e = m * (m - 1) // 2
        cb = sum(sub_caps[c] for c in cols)
        co = sum(sub_caps) - cb
        lb = (m * max(0, (m - 1) - co) + 1) // 2
        ub = (m * min(max(0, m - 1), cb)) // 2

        comp = tuple(sub_ks[i] for i in range(len(sub_ks)) if i not in cols and sub_ks[i] > 2)
        rc = ub_lookup_indep(comp, tbl) if comp else 2
        lb = max(lb, turan_lb_indep(m, rc - 1))

        sel = tuple(sub_ks[i] for i in cols if sub_ks[i] > 2)
        rs = ub_lookup_indep(sel, tbl) if sel else 2
        ub = min(ub, tot_e - turan_lb_indep(m, rs - 1))

        ub_s = sum(tot_e - turan_lb_indep(m, sub_ks[c] - 1) for c in cols)
        ub = min(ub, ub_s)

        if use_am and sub_ks == (4, 5) and m in clean_am24:
            lo0, hi0 = clean_am24[m]
            if cols == (0,):
                lb, ub = max(lb, lo0), min(ub, hi0)
            elif cols == (1,):
                lb, ub = max(lb, tot_e - hi0), min(ub, tot_e - lo0)
        return (lb, ub)

    def enum_sym_tups_indep(n: int, caps: tuple[int, ...], groups: list[list[int]]) -> list[tuple[int, ...]]:
        r = len(caps)
        gcaps = [sum(caps[i] for i in g) for g in groups]
        ng = len(groups)
        scaps = [0] * (ng + 1)
        for gi in range(ng - 1, -1, -1):
            scaps[gi] = scaps[gi + 1] + gcaps[gi]

        def rec_g(gi: int, rem: int, cur: list[int]):
            if gi == ng:
                if rem == 0:
                    yield tuple(cur)
                return
            g = groups[gi]
            cg = caps[g[0]]
            mg = len(g)
            for tg in range(max(0, rem - scaps[gi + 1]), min(mg * cg, rem) + 1):
                def rec_p(pos: int, mv: int, left: int, buf: list[int]):
                    rs = mg - pos
                    if pos == mg:
                        if left == 0:
                            for ix, vv in zip(g, buf):
                                cur[ix] = vv
                            yield from rec_g(gi + 1, rem - sum(buf), cur)
                        return
                    for vv in range(max(mv, left - (rs - 1) * cg), min(cg, left // rs) + 1):
                        buf.append(vv)
                        yield from rec_p(pos + 1, vv, left - vv, buf)
                        buf.pop()
                yield from rec_p(0, 0, tg, [])

        return list(rec_g(0, n - 1, [0] * r))

    def verify_farkas_system_indep(ks, n, tbl, use_am, ovr, extra_cuts, fc):
        r = len(ks)
        caps = tuple(ub_lookup_indep(tuple(ks[i] - (1 if i == a else 0) for i in range(r)), tbl) - 1 for a in range(r))
        if fc.get("method") == "trivial":
            if sum(caps) < n - 1:
                return
            by_k: dict[tuple, list[int]] = {}
            ecs_t = extra_cuts or []
            for i, kv in enumerate(ks):
                by_k.setdefault((kv, caps[i], tuple((i in ec["colors"]) for ec in ecs_t), False), []).append(i)
            grps = [by_k[kv] for kv in sorted(by_k)]
            assert not enum_sym_tups_indep(n, caps, grps), f"Trivial Farkas claim invalid for {ks} n={n}"
            return

        by_k = {}
        ecs_nt = extra_cuts or []
        for i, kv in enumerate(ks):
            by_k.setdefault((kv, caps[i], tuple((i in ec["colors"]) for ec in ecs_nt), False), []).append(i)
        groups = [by_k[kv] for kv in sorted(by_k)]
        tups = enum_sym_tups_indep(n, caps, groups)
        assert tups, f"Unexpected empty tups on non-trivial Farkas {ks} n={n}"

        g_perms = [list(itertools.permutations(g)) for g in groups]
        pc = 1
        for gp in g_perms:
            pc *= len(gp)
        if pc <= 720:
            perms = []
            for combo in itertools.product(*g_perms):
                p = [0] * r
                for go, gp in zip(groups, combo):
                    for a, b in zip(go, gp):
                        p[a] = b
                perms.append(tuple(p))
        else:
            perms = [tuple(range(r))]
        P = len(perms)

        tris = [(a, b, c_i) for a in range(r) for b in range(a, r) for c_i in range(b, r) if not (a == b == c_i and ks[a] == 3)]
        orbs_map: dict[tuple[int, ...], int] = {}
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

        nt, ntr = len(tups), len(orbs_map)
        assert nt == fc["nt_checked"] and ntr == fc["ntr_checked"], f"Tuple/triangle count mismatch on {ks} n={n}"

        sum_d = [[0] * r for _ in range(nt)]
        sum_dd1 = [[0] * r for _ in range(nt)]
        sum_dab = [[[0] * r for _ in range(r)] for _ in range(nt)]
        for p in perms:
            for j, tup in enumerate(tups):
                pa = [tup[p[a]] for a in range(r)]
                sd_j = sum_d[j]
                sdd_j = sum_dd1[j]
                sdab_j = sum_dab[j]
                for a in range(r):
                    va = pa[a]
                    sd_j[a] += va
                    sdd_j[a] += va * (va - 1)
                    for b in range(a + 1, r):
                        sdab_j[a][b] += va * pa[b]

        eq_tup: list[list[int]] = []
        eq_tri: list[list[int]] = []
        eq_rhs: list[int] = []
        seen_eq: set[tuple] = set()
        eq_tup.append([1] * nt)
        eq_tri.append([0] * ntr)
        eq_rhs.append(1)
        eq_tup.append([0] * nt)
        eq_tri.append([6 * sz for sz in orb_sizes])
        eq_rhs.append((n - 1) * (n - 2))

        for a in range(r):
            tr = [0] * ntr
            for b in range(r):
                key = tuple(sorted((a, a, b)))
                if key in tri_orb:
                    tr[tri_orb[key]] -= 2 * P * (3 if b == a else 1)
            col_a = [sum_dd1[j][a] for j in range(nt)]
            sig = (tuple(col_a), tuple(tr), 0)
            if sig not in seen_eq:
                seen_eq.add(sig)
                eq_tup.append(col_a)
                eq_tri.append(tr)
                eq_rhs.append(0)
        for a in range(r):
            for b in range(a + 1, r):
                tr = [0] * ntr
                for c_i in range(r):
                    key = tuple(sorted((a, b, c_i)))
                    if key in tri_orb:
                        tr[tri_orb[key]] -= P * (2 if (c_i == a or c_i == b) else 1)
                col_ab = [sum_dab[j][a][b] for j in range(nt)]
                sig = (tuple(col_ab), tuple(tr), 0)
                if sig not in seen_eq:
                    seen_eq.add(sig)
                    eq_tup.append(col_ab)
                    eq_tri.append(tr)
                    eq_rhs.append(0)

        ub_tup: list[list[int]] = []
        ub_tri: list[list[int]] = []
        ub_rhs: list[int] = []
        seen_ub: set[tuple] = set()

        def add_u(rt: list[int], rtr: list[int], rv: int) -> None:
            sig = (tuple(rt), tuple(rtr), int(rv))
            if sig not in seen_ub:
                seen_ub.add(sig)
                ub_tup.append(rt)
                ub_tri.append(rtr)
                ub_rhs.append(rv)

        for a in range(r):
            m_hi = caps[a]
            if ks[a] == 3:
                act = [b for b in range(r) if b != a]
                sk_raw = tuple(ks[b] for b in act)
            else:
                act = list(range(r))
                sk_raw = tuple(ks[b] - (1 if b == a else 0) for b in range(r))
            ord_s = sorted(range(len(sk_raw)), key=lambda i: sk_raw[i])
            sub_ks = tuple(sk_raw[i] for i in ord_s)
            inv_o = {act[oi]: pos for pos, oi in enumerate(ord_s)}
            sub_r = len(sub_ks)
            sub_caps = [ub_lookup_indep(tuple(sub_ks[i] - (1 if i == j else 0) for i in range(sub_r)), tbl) - 1 for j in range(sub_r)]

            def v_bnds(cs):
                cc = canon_cols_indep(sub_ks, cs)
                lv = [0] * (m_hi + 1)
                uv = [0] * (m_hi + 1)
                for m_i in range(m_hi + 1):
                    lb, ub = elem_bounds_indep(sub_ks, m_i, cc, sub_caps, tbl, use_am)
                    kl, ku = (sub_ks, m_i, cc, "lower"), (sub_ks, m_i, cc, "upper")
                    if kl in ovr and ovr[kl] > lb:
                        lb = min(10**8, ovr[kl])
                    if ku in ovr and ovr[ku] < ub:
                        ub = max(-10**8, ovr[ku])
                    lv[m_i] = min(10**8, lb)
                    uv[m_i] = max(-10**8, ub)
                return lv, uv

            for b in act:
                ib = inv_o[b]
                if sub_caps[ib] == 0:
                    continue
                key = tuple(sorted((a, a, b)))
                if key not in tri_orb:
                    continue
                lv, uv = v_bnds((ib,))
                au = [0] * nt
                al = [0] * nt
                for p in perms:
                    pa_col = p[a]
                    for j, tup in enumerate(tups):
                        mc_col = tup[pa_col]
                        au[j] += uv[mc_col]
                        al[j] += lv[mc_col]
                tru = [0] * ntr
                tru[tri_orb[key]] = P * (3 if b == a else 1)
                add_u([-x for x in au], tru, 0)
                add_u(al, [-x for x in tru], 0)

            if sub_r >= 3:
                for i1 in range(len(act)):
                    for i2 in range(i1 + 1, len(act)):
                        b1, b2 = act[i1], act[i2]
                        k1, k2 = tuple(sorted((a, a, b1))), tuple(sorted((a, a, b2)))
                        if k1 not in tri_orb or k2 not in tri_orb:
                            continue
                        c1, c2 = sorted([inv_o[b1], inv_o[b2]])
                        lv, uv = v_bnds((c1, c2))
                        au = [0] * nt
                        al = [0] * nt
                        for p in perms:
                            pa_col = p[a]
                            for j, tup in enumerate(tups):
                                mc_col = tup[pa_col]
                                au[j] += uv[mc_col]
                                al[j] += lv[mc_col]
                        tru = [0] * ntr
                        tru[tri_orb[k1]] += P * (3 if b1 == a else 1)
                        tru[tri_orb[k2]] += P * (3 if b2 == a else 1)
                        add_u([-x for x in au], tru, 0)
                        add_u(al, [-x for x in tru], 0)

            if sub_r >= 5:
                for i1 in range(len(act)):
                    for i2 in range(i1 + 1, len(act)):
                        for i3 in range(i2 + 1, len(act)):
                            bs = (act[i1], act[i2], act[i3])
                            kts = [tuple(sorted((a, a, bx))) for bx in bs]
                            if any(kt not in tri_orb for kt in kts):
                                continue
                            cs = tuple(sorted(inv_o[bx] for bx in bs))
                            lv, uv = v_bnds(cs)
                            au = [0] * nt
                            al = [0] * nt
                            for p in perms:
                                pa_col = p[a]
                                for j, tup in enumerate(tups):
                                    mc_col = tup[pa_col]
                                    au[j] += uv[mc_col]
                                    al[j] += lv[mc_col]
                            tru = [0] * ntr
                            for bx, kt in zip(bs, kts):
                                tru[tri_orb[kt]] += P * (3 if bx == a else 1)
                            add_u([-x for x in au], tru, 0)
                            add_u(al, [-x for x in tru], 0)

        if extra_cuts:
            for ec in extra_cuts:
                sgn = int(ec["sign"])
                r2e = int(ec["rhs_two_e"])
                rt = [0] * nt
                for b in ec["colors"]:
                    for j in range(nt):
                        rt[j] += sgn * n * sum_d[j][b]
                ub_tup.append(rt)
                ub_tri.append([0] * ntr)
                ub_rhs.append(sgn * P * r2e)

        if not ub_tup:
            ub_tup.append([0] * nt)
            ub_tri.append([0] * ntr)
            ub_rhs.append(0)

        Y_ub = [int(s) for s in fc["y_ub_int"]]
        Y_eq = [int(s) for s in fc["y_eq_int"]]
        assert len(Y_ub) == len(ub_rhs) and len(Y_eq) == len(eq_rhs)
        assert all(y >= 0 for y in Y_ub)

        rc_tup = [0] * nt
        for i, yv in enumerate(Y_ub):
            if yv:
                row = ub_tup[i]
                for j, a_v in enumerate(row):
                    if a_v:
                        rc_tup[j] += yv * a_v
        for i, yv in enumerate(Y_eq):
            if yv:
                row = eq_tup[i]
                for j, a_v in enumerate(row):
                    if a_v:
                        rc_tup[j] += yv * a_v

        rc_tri = [0] * ntr
        for i, yv in enumerate(Y_ub):
            if yv:
                row = ub_tri[i]
                for j, a_v in enumerate(row):
                    if a_v:
                        rc_tri[j] += yv * a_v
        for i, yv in enumerate(Y_eq):
            if yv:
                row = eq_tri[i]
                for j, a_v in enumerate(row):
                    if a_v:
                        rc_tri[j] += yv * a_v

        assert min(rc_tup) >= 0 and min(rc_tri) >= 0, f"Farkas dual feasibility violated on {ks} n={n}"
        rhs_dot = sum(int(ub_rhs[i]) * Y_ub[i] for i in range(len(Y_ub))) + sum(int(eq_rhs[i]) * Y_eq[i] for i in range(len(Y_eq)))
        assert rhs_dot < 0 and rhs_dot == int(fc["rhs_dot_int"]), f"Farkas RHS dot invalid on {ks} n={n}: {rhs_dot}"

    for tkey, base_clean, use_am in [
        ("track_a", clean_track_a, False),
        ("track_b", clean_track_b, True),
    ]:
        tdata = c[tkey]
        assert bool(tdata["use_am24_table1"]) == use_am
        t_cur = dict(base_clean)
        verified_ovr: dict[tuple, int] = {}
        id_to_key: dict[str, tuple] = {}

        for res in tdata["results"]:
            ks = tuple(res["ks"])
            for lm in res["local_sub_lemmas"]:
                lid = lm["id"]
                sk = tuple(lm["sub_ks"])
                m_v = int(lm["m"])
                cols = tuple(lm["colors"])
                bt = lm["bound_type"]
                side = lm["side"]
                bval = int(lm["bound_val"])
                ovr_lm = {}
                for dep_id in lm["used_sub_lemma_ids"]:
                    assert dep_id in id_to_key
                    dk = id_to_key[dep_id]
                    ovr_lm[dk] = verified_ovr[dk]
                if bt == "infeasible_order":
                    ec = None
                elif bt == "lower":
                    ec = [{"colors": list(cols), "sign": +1, "rhs_two_e": 2 * (bval - 1)}]
                elif bt == "upper":
                    ec = [{"colors": list(cols), "sign": -1, "rhs_two_e": 2 * (bval + 1)}]
                else:
                    raise AssertionError(f"Unknown bound_type {bt}")
                verify_farkas_system_indep(sk, m_v, t_cur, use_am, ovr_lm, ec, lm["farkas"])
                k_lm = (sk, m_v, cols, side)
                verified_ovr[k_lm] = bval
                id_to_key[lid] = k_lm
                checks += 1

            base_ub = ub_lookup_indep(ks, base_clean)
            rec_ub = ub_lookup_indep(ks, t_cur)
            cert_ub = int(res["certified_ub"])
            assert base_ub == int(res["baseline_track_ub"])
            if res["method"] in ("baseline", "recurrence_from_certified"):
                assert cert_ub >= min(base_ub, rec_ub)
            else:
                ovr_p = {}
                for dep_id in res["used_sub_lemma_ids"]:
                    assert dep_id in id_to_key
                    dk = id_to_key[dep_id]
                    ovr_p[dk] = verified_ovr[dk]
                verify_farkas_system_indep(ks, cert_ub, t_cur, use_am, ovr_p, None, res["parent_farkas"])
            if cert_ub < t_cur.get(ks, 10**9):
                t_cur[ks] = cert_ub
            checks += 1
    return checks


def verify_flag_5vertex_overlap_sos(ramsey_dir: Path) -> int:
    """Pure-stdlib exact rational verifier for CERT_FLAG_5VERTEX_OVERLAP_SOS.json."""
    c = json.loads((ramsey_dir / "CERT_FLAG_5VERTEX_OVERLAP_SOS.json").read_text(encoding="utf-8"))
    checks = 0
    perms5 = list(itertools.permutations(range(5)))
    pair5 = {(i, j): idx for idx, (i, j) in enumerate(itertools.combinations(range(5), 2))}

    def canon5(mask: int) -> int:
        return min(
            sum(
                (1 << pair5[(i, j)])
                for i in range(5) for j in range(i + 1, 5)
                if (mask >> pair5[(min(perm[i], perm[j]), max(perm[i], perm[j]))]) & 1
            )
            for perm in perms5
        )

    graphs5 = sorted({canon5(m) for m in range(1 << 10)})
    assert graphs5 == c["graphs5_canonical_masks"] and len(graphs5) == 34

    def ed(mask: int, u: int, w: int) -> int:
        return (mask >> pair5[(min(u, w), max(u, w))]) & 1

    def f1(mask: int, v: int, a: int, b: int) -> int:
        return 2 * (ed(mask, v, a) + ed(mask, v, b)) + ed(mask, a, b)

    T1_0 = [[[0] * 6 for _ in range(6)] for _ in range(34)]
    T1_1 = [[[0] * 6 for _ in range(6)] for _ in range(34)]
    T1_2 = [[[0] * 6 for _ in range(6)] for _ in range(34)]
    T3_0 = [[[[0] * 8 for _ in range(8)] for _ in range(34)] for _ in range(4)]
    T3_1 = [[[[0] * 8 for _ in range(8)] for _ in range(34)] for _ in range(4)]
    binom_d = [[Fraction(0)] * 34 for _ in range(5)]

    for h, mask in enumerate(graphs5):
        for k in range(5):
            hits = sum(
                1 for v in range(5) for Sk in itertools.combinations([x for x in range(5) if x != v], k)
                if all(ed(mask, v, x) == 1 for x in Sk)
            )
            binom_d[k][h] = Fraction(hits, 5 * math.comb(4, k))
        for v in range(5):
            rem = [x for x in range(5) if x != v]
            for W1 in itertools.combinations(rem, 2):
                W2 = [x for x in rem if x not in W1]
                T1_0[h][f1(mask, v, W1[0], W1[1])][f1(mask, v, W2[0], W2[1])] += 1
        for S4 in itertools.combinations(range(5), 4):
            for v in S4:
                rem3 = [x for x in S4 if x != v]
                for w0 in rem3:
                    oth = [x for x in rem3 if x != w0]
                    for w1, w2 in ((oth[0], oth[1]), (oth[1], oth[0])):
                        T1_1[h][f1(mask, v, w0, w1)][f1(mask, v, w0, w2)] += 1
        for S3 in itertools.combinations(range(5), 3):
            for v in S3:
                W = [x for x in S3 if x != v]
                id_f = f1(mask, v, W[0], W[1])
                T1_2[h][id_f][id_f] += 1
        for a, b, cp in itertools.permutations(range(5), 3):
            eab, eac, ebc = ed(mask, a, b), ed(mask, a, cp), ed(mask, b, cp)
            se = eab + eac + ebc
            tt = 0 if se == 0 else (1 if (se == 1 and eab == 1) else (2 if (se == 2 and eab == 1 and eac == 1) else (3 if se == 3 else -1)))
            if tt < 0:
                continue
            rem2 = [x for x in range(5) if x not in (a, b, cp)]
            for u1, u2 in ((rem2[0], rem2[1]), (rem2[1], rem2[0])):
                T3_0[tt][h][ed(mask, a, u1) + 2 * ed(mask, b, u1) + 4 * ed(mask, cp, u1)][ed(mask, a, u2) + 2 * ed(mask, b, u2) + 4 * ed(mask, cp, u2)] += 1
        for S4 in itertools.combinations(range(5), 4):
            for a, b, cp in itertools.permutations(S4, 3):
                eab, eac, ebc = ed(mask, a, b), ed(mask, a, cp), ed(mask, b, cp)
                se = eab + eac + ebc
                tt = 0 if se == 0 else (1 if (se == 1 and eab == 1) else (2 if (se == 2 and eab == 1 and eac == 1) else (3 if se == 3 else -1)))
                if tt < 0:
                    continue
                u1 = [x for x in S4 if x not in (a, b, cp)][0]
                idx_f = ed(mask, a, u1) + 2 * ed(mask, b, u1) + 4 * ed(mask, cp, u1)
                T3_1[tt][h][idx_f][idx_f] += 1

    STIR2 = [[1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 1, 2, 0, 0], [0, 1, 6, 6, 0], [0, 1, 14, 36, 24]]

    for key, rec in c["certificates"].items():
        mode = rec["mode"]
        N = rec["N"]
        if mode == "degree_interval_empty":
            assert rec["d_min"] > rec["d_max"], f"{key}: degree interval not empty"
            checks += 1
            continue
        if mode == "handshaking_parity":
            assert N % 2 == 1 and rec["d_min"] == rec["d_max"] and rec["d_min"] % 2 == 1, f"{key}: handshaking parity invalid"
            checks += 1
            continue

        sc, ti, j4 = rec["s_clique"], rec["t_indep"], rec["forbid_j4"]
        d_min, d_max = rec["d_min"], rec["d_max"]
        allowed = []
        for h, m in enumerate(graphs5):
            if j4 and any(sum(ed(m, u, w) for u, w in itertools.combinations(S, 2)) >= 5 for S in itertools.combinations(range(5), 4)):
                continue
            if (not j4) and sc <= 5 and any(all(ed(m, u, w) == 1 for u, w in itertools.combinations(S, 2)) for S in itertools.combinations(range(5), sc)):
                continue
            if ti <= 5 and any(all(ed(m, u, w) == 0 for u, w in itertools.combinations(S, 2)) for S in itertools.combinations(range(5), ti)):
                continue
            allowed.append(h)

        cb = [[Fraction(math.comb(N - 1, k)) * binom_d[k][h] for h in range(34)] for k in range(5)]
        dpow = [[sum(STIR2[mp][k] * cb[k][h] for k in range(5)) for h in range(34)] for mp in range(5)]
        fs1, fs2 = Fraction(1, N - 4), Fraction(1, math.comb(N - 3, 2))

        payoffs = [Fraction(0) for _ in allowed]
        tot_w = Fraction(0)
        for term in rec["sos_rank1_terms"]:
            lam_int = term["lam_int"]
            assert lam_int > 0, f"{key}: non-positive SOS weight"
            w_eff = Fraction(lam_int, term["L_DEN"] * term["sc_int"] * term["V_DEN"] * term["V_DEN"])
            tot_w += w_eff
            v = term["v_int"]
            kind = term["kind"]
            if kind == "M1":
                for idx_h, h in enumerate(allowed):
                    qf = Fraction(0)
                    for i in range(6):
                        for j in range(6):
                            m_ij = Fraction(T1_0[h][i][j] + T1_0[h][j][i], 2) + fs1 * Fraction(T1_1[h][i][j] + T1_1[h][j][i], 2) + fs2 * T1_2[h][i][j]
                            qf += v[i] * v[j] * m_ij
                    payoffs[idx_h] += w_eff * qf
            elif kind == "M3":
                tt = term["tt"]
                for idx_h, h in enumerate(allowed):
                    qf = Fraction(0)
                    for i in range(8):
                        for j in range(8):
                            m_ij = Fraction(T3_0[tt][h][i][j] + T3_0[tt][h][j][i], 2) + fs1 * T3_1[tt][h][i][j]
                            qf += v[i] * v[j] * m_ij
                    payoffs[idx_h] += w_eff * qf
            elif kind == "POLY2":
                c0, c1, c2 = term["c0"], term["c1"], term["c2"]
                for d_test in range(d_min, d_max + 1):
                    assert c0 + c1 * d_test + c2 * d_test * d_test >= 0, f"{key}: localizer negative at d={d_test}"
                mid_q = Fraction(term["mid_2x"], 2)
                span_q = Fraction(term["span_2x"], 2)
                for idx_h, h in enumerate(allowed):
                    Pr = [c0 * dpow[r][h] + c1 * dpow[r + 1][h] + c2 * dpow[r + 2][h] for r in range(3)]
                    m00 = Pr[0]
                    m01 = (Pr[1] - mid_q * Pr[0]) / span_q
                    m11 = (Pr[2] - 2 * mid_q * Pr[1] + mid_q * mid_q * Pr[0]) / (span_q * span_q)
                    qf = v[0] * v[0] * m00 + 2 * v[0] * v[1] * m01 + v[1] * v[1] * m11
                    payoffs[idx_h] += w_eff * qf
            else:
                raise AssertionError(f"Unknown term kind {kind}")

        assert tot_w > 0 and max(payoffs) < 0, f"{key}: failed to refute all allowed 5-graphs"
        assert max(payoffs) == Fraction(int(rec["exact_worst_payoff_num"]), int(rec["exact_worst_payoff_den"]))
        checks += 1
    return checks


# ===========================================================================
# 5. Two-Sided Potts, RUP Proof, Finite-N*, and Rado Verification
# ===========================================================================

def _build_two_sided_Tm3(m: int, max_scale_up: int | None = None, max_scale_dn: int | None = None):
    if max_scale_up is None:
        max_scale_up = m
    if max_scale_dn is None:
        max_scale_dn = m // 2
    cells = [(a, b, m - a - b) for a in range(m + 1) for b in range(m + 1 - a)]
    idx = {v: i for i, v in enumerate(cells)}
    ups = []
    for s in range(1, max_scale_up + 1):
        rem = m - s
        for a in range(rem + 1):
            for b in range(rem + 1 - a):
                c = rem - a - b
                ups.append((s, (a, b, c), idx[(a + s, b, c)], idx[(a, b + s, c)], idx[(a, b, c + s)]))
    dns = []
    for s in range(1, max_scale_dn + 1):
        rem = m - 2 * s
        if rem < 0:
            break
        for x1 in range(rem + 1):
            for x2 in range(rem + 1 - x1):
                x3 = rem - x1 - x2
                u1, u2, u3 = s + x1, s + x2, s + x3
                dns.append((s, (u1, u2, u3), idx[(u1, u2, u3 - s)], idx[(u1, u2 - s, u3)], idx[(u1 - s, u2, u3)]))
    return cells, idx, ups, dns


def verify_twosided_potts_and_rado(vdw_dir: Path, check_drups: bool = True) -> dict:
    data = json.loads((vdw_dir / "CERT_TWOSIDED_POTTS_SOS.json").read_text(encoding="utf-8"))

    # Check sharp witnesses for T6 (2 rb) and T7 (5 rb)
    for key, exp_m, exp_rb in [("T6", 6, 2), ("T7", 7, 5)]:
        rec = data[key]
        assert rec["m"] == exp_m and rec["min_rainbows"] == exp_rb
        cells, idx, ups, dns = _build_two_sided_Tm3(exp_m, exp_m, exp_m // 2)
        col = rec["sharp_witness_coloring"]
        assert len(col) == len(cells) and all(c in (0, 1, 2) for c in col)
        corners = [(p, q, r) for (_, _, p, q, r) in ups] + [(p, q, r) for (_, _, p, q, r) in dns]
        mono = sum(1 for (p, q, r) in corners if col[p] == col[q] == col[r])
        rb = sum(1 for (p, q, r) in corners if len({col[p], col[q], col[r]}) == 3)
        assert mono == 0 and rb == exp_rb

    steps6 = int(data["T6"]["rup_steps"])
    if check_drups:
        # Check standalone T6 RUP proof against pure-stdlib deterministic CNF
        cells6, idx6, ups6, dns6 = _build_two_sided_Tm3(6, 6, 3)
        V6 = len(cells6)
        corners6 = [(p, q, r) for (_, _, p, q, r) in ups6] + [(p, q, r) for (_, _, p, q, r) in dns6]
        M6 = len(corners6)
        cls6: list[list[int]] = [[3 * idx6[(0, 0, 6)] + 0 + 1]]
        for i in range(V6):
            c0, c1, c2 = 3 * i + 1, 3 * i + 2, 3 * i + 3
            cls6.extend([[c0, c1, c2], [-c0, -c1], [-c0, -c2], [-c1, -c2]])
        for p, q, r in corners6:
            for c in range(3):
                cls6.append([-(3 * p + c + 1), -(3 * q + c + 1), -(3 * r + c + 1)])
        rb_base = 3 * V6 + 1
        rb_vars = [rb_base + k for k in range(M6)]
        for k, (p, q, r) in enumerate(corners6):
            rv = rb_vars[k]
            for c0, c1, c2 in itertools.permutations((0, 1, 2)):
                cls6.append([-(3 * p + c0 + 1), -(3 * q + c1 + 1), -(3 * r + c2 + 1), rv])
        c_tot6, _ = totalizer_atmost(rb_vars, 1, rb_base + M6 - 1)
        cls6.extend(c_tot6)

        drup6_lines = (vdw_dir / data["T6"]["drup_file"]).read_text(encoding="utf-8").splitlines()
        ok_rup6, steps6 = verify_rup_lines(cls6, drup6_lines)
        assert ok_rup6 and steps6 == int(data["T6"]["rup_steps"])

    # Check exhaustive S_3-(1<->2)-canonical cube-split RUP proofs for T_7^(3)+/- >= 5
    rec7 = data["T7"]
    assert rec7.get("all_cubes_rup_verified") is True
    split_coords = [tuple(c) for c in rec7["split_coords"]]
    leaf_by_prefix = {tuple(int(v) for v in lf["prefix"]): lf for lf in rec7["cube_proofs"]}
    assert len(leaf_by_prefix) == len(rec7["cube_proofs"]) == int(rec7["num_cubes"])
    unvisited = set(leaf_by_prefix.keys())
    ordered_leaves: list[tuple[tuple[int, ...], dict]] = []

    def _collect_cover_leaves(depth: int, prefix: tuple[int, ...]) -> None:
        if prefix in leaf_by_prefix:
            unvisited.discard(prefix)
            assert len(prefix) == depth
            ordered_leaves.append((prefix, leaf_by_prefix[prefix]))
            return
        assert depth < len(split_coords), f"Uncovered T7 split branch: {prefix}"
        cols_need = (0, 1) if all(x == 0 for x in prefix) else (0, 1, 2)
        for cv_next in cols_need:
            _collect_cover_leaves(depth + 1, prefix + (cv_next,))

    _collect_cover_leaves(0, ())
    assert not unvisited

    verified_t7_steps = sum(int(lf["rup_steps"]) for _, lf in ordered_leaves)
    if check_drups:
        cells7, idx7, ups7, dns7 = _build_two_sided_Tm3(7, 7, 3)
        V7 = len(cells7)
        corners7 = [(p, q, r) for (_, _, p, q, r) in ups7] + [(p, q, r) for (_, _, p, q, r) in dns7]
        M7 = len(corners7)
        cls7_base: list[list[int]] = [[3 * idx7[(0, 0, 7)] + 0 + 1]]
        for i in range(V7):
            c0, c1, c2 = 3 * i + 1, 3 * i + 2, 3 * i + 3
            cls7_base.extend([[c0, c1, c2], [-c0, -c1], [-c0, -c2], [-c1, -c2]])
        for p, q, r in corners7:
            for c in range(3):
                cls7_base.append([-(3 * p + c + 1), -(3 * q + c + 1), -(3 * r + c + 1)])
        rb_base7 = 3 * V7 + 1
        rb_vars7 = [rb_base7 + k for k in range(M7)]
        for k, (p, q, r) in enumerate(corners7):
            rv = rb_vars7[k]
            for c0, c1, c2 in itertools.permutations((0, 1, 2)):
                cls7_base.append([-(3 * p + c0 + 1), -(3 * q + c1 + 1), -(3 * r + c2 + 1), rv])
        c_tot7, _ = totalizer_atmost(rb_vars7, 4, rb_base7 + M7 - 1)
        cls7_base.extend(c_tot7)

        verified_t7_steps = 0
        for prefix, lf in ordered_leaves:
            cube_units = [[3 * idx7[split_coords[i]] + prefix[i] + 1] for i in range(len(prefix))]
            lines_c = (vdw_dir / lf["drup_file"]).read_text(encoding="utf-8").splitlines()
            ok_c, st_c = verify_rup_lines(cls7_base + cube_units, lines_c)
            assert ok_c and st_c == int(lf["rup_steps"]), f"T7 cube RUP failed: {lf['drup_file']}"
            verified_t7_steps += st_c

    assert verified_t7_steps == int(rec7["total_rup_steps"])

    # Check exact Fraction Potts Fejer-Riesz SOS & finite-N* thresholds
    sos_res = {}
    for entry in data["twosided_potts_sos_certs"]:
        m = int(entry["m"])
        _, _, ups, dns = _build_two_sided_Tm3(m, m, m // 2)
        C_tot = len(ups) + len(dns)
        assert C_tot == int(entry["C_tot"])
        sc_up: dict[int, int] = {}
        sc_dn: dict[int, int] = {}
        for s, *_ in ups:
            sc_up[s] = sc_up.get(s, 0) + 1
        for s, *_ in dns:
            sc_dn[s] = sc_dn.get(s, 0) + 1
        bonus = Fraction(int(entry["min_rainbows"]), 2 * C_tot)
        assert bonus == Fraction(int(entry["bonus_num"]), int(entry["bonus_den"]))

        K = int(entry["K"])
        D = int(entry["D"])
        assert K == m * D and int(entry["kappa_sym_pm_ub"]) == K - 1
        den_c = int(entry["den_c"])
        c_ints = [int(v) for v in entry["c_ints"]]
        assert len(c_ints) == D and all(x >= 0 for x in c_ints) and sum(c_ints) == den_c
        den_q = int(entry["den_q"])
        q_ints = [int(v) for v in entry["q_ints"]]
        assert len(q_ints) == K + 1
        q_frac = [Fraction(x, den_q) for x in q_ints]

        p_exact = [Fraction(0)] * K
        for d in range(1, D + 1):
            cd = Fraction(c_ints[d - 1], den_c)
            for s, cnt in sc_up.items():
                if s * d <= K:
                    p_exact[s * d - 1] += cd * Fraction(cnt + sc_dn.get(s, 0), C_tot)
        t_exact = []
        l1_err = Fraction(0)
        for k in range(1, K + 1):
            corr_k = sum((q_frac[j] * q_frac[j + k] for j in range(K + 1 - k)), Fraction(0))
            tk = corr_k if corr_k >= p_exact[k - 1] else p_exact[k - 1]
            t_exact.append(tk)
            l1_err += abs(tk - corr_k)
        half_q0_sq = sum((x * x for x in q_frac), Fraction(0)) / 2
        sos_rhs = half_q0_sq + l1_err
        assert sos_rhs < bonus

        def fin_margin(N: int) -> Fraction:
            denom_N = (N + 1) * (N + 2) // 2
            t_cov = Fraction(0)
            for d in range(1, D + 1):
                if c_ints[d - 1] == 0:
                    continue
                u1 = (N - m * d + 2) * (N - m * d + 1) // 2 if N >= m * d else 0
                u2 = (N - 2 * m * d + 2) * (N - 2 * m * d + 1) // 2 if N >= 2 * m * d else 0
                t_cov += Fraction(c_ints[d - 1], den_c) * Fraction(u1 + u2, 2 * denom_N)
            t_bdy = Fraction(0)
            for k_i in range(K):
                k = k_i + 1
                if N >= k and t_exact[k_i] != 0:
                    b_cnt = k * (N - k + 1) - k * (k - 1) // 2
                    t_bdy += t_exact[k_i] * Fraction(b_cnt, 2 * denom_N)
            return bonus * t_cov - t_bdy - sos_rhs

        N_star = int(entry["HJ_sym_pm_K_ub"])
        assert fin_margin(N_star) > 0 and fin_margin(N_star - 1) <= 0
        sos_res[entry["gadget"]] = N_star

    # Check Rado Gallai projection frames & unconstrained sharp witnesses consistency
    rado = json.loads((vdw_dir / "CERT_RADO_GALLAI_FRAMES.json").read_text(encoding="utf-8"))

    def _has_mono_distinct_sol(col: list[int], a_vec: list[int], rhs_c: int) -> bool:
        N = len(col)
        k_l = len(a_vec)
        for xs in itertools.product(range(1, N + 1), repeat=k_l):
            if len(set(xs)) < k_l:
                continue
            lv = sum(a_vec[i] * xs[i] for i in range(k_l))
            if (lv % rhs_c) == 0:
                z = lv // rhs_c
                if 1 <= z <= N and (z not in xs):
                    if len({col[v - 1] for v in xs} | {col[z - 1]}) == 1:
                        return True
        return False

    for item in rado["rado_3color_3term"]:
        M = int(item["M_simplex"])
        assert M == sos_res["T7_twosided"]
        a, b, c = int(item["a"]), int(item["b"]), int(item["c"])
        assert a + b == c and item["weights"] == [0, c, b]
        assert int(item["restricted_step_rado_ub"]) == max(item["weights"]) * M + 1
        wit_r = item["sharp_witness_coloring"]
        assert len(wit_r) == int(item["sharp_witness_N"]) == int(item["unconstrained_distinct_rado_exact"]) - 1
        assert not _has_mono_distinct_sol(wit_r, [a, b], c)
    for item in rado["rado_2color_4term"]:
        a_vec = [int(x) for x in item["a"]]
        w_vec = [int(x) for x in item["weights"]]
        c_val = int(item["c"])
        assert sum(a_vec) == c_val and len(w_vec) == 4 and len(set(w_vec)) == 4 and min(w_vec) == 0
        assert sum(ai * wi for ai, wi in zip(a_vec, w_vec[:3])) == c_val * w_vec[3]
        assert int(item["restricted_step_rado_ub"]) == max(w_vec) * int(item["hj_sym_4_2"]) + 1
        wit_r = item["sharp_witness_coloring"]
        assert len(wit_r) == int(item["sharp_witness_N"]) == int(item["unconstrained_distinct_rado_exact"]) - 1
        assert not _has_mono_distinct_sol(wit_r, [int(x) for x in item["a"]], int(item["c"]))

    upd = rado["universal_pullbacks_and_dichotomy"]
    pcd = upd["pair_correlation_dichotomy"]
    ising_mono = sorted({(sum(x) * sum(x) - 4) // 2 for x in itertools.product((-1, 1), repeat=4) if abs(sum(x)) == 4})
    ising_nonmono = sorted({(sum(x) * sum(x) - 4) // 2 for x in itertools.product((-1, 1), repeat=4) if abs(sum(x)) < 4})
    assert pcd["ising_4pt_mono"] == ising_mono == [6]
    assert pcd["ising_4pt_nonmono"] == ising_nonmono == [-2, 0]
    potts_mono = sorted({
        sum((2 if a0 == b0 else -1) for a0, b0 in ((c0, c1), (c0, c2), (c1, c2)))
        for c0, c1, c2 in itertools.product((0, 1, 2), repeat=3) if c0 == c1 == c2
    })
    potts_nonmono = sorted({
        sum((2 if a0 == b0 else -1) for a0, b0 in ((c0, c1), (c0, c2), (c1, c2)))
        for c0, c1, c2 in itertools.product((0, 1, 2), repeat=3) if not (c0 == c1 == c2)
    })
    assert pcd["two_potts_3pt_mono"] == potts_mono == [6]
    assert pcd["two_potts_3pt_nonmono"] == potts_nonmono == [-3, 0]
    for pb in upd["one_sided_simplex_pullbacks"]:
        pat = pb["pattern"]
        assert len(pat) == 3 and pat[0] == 0 and 0 < pat[1] < pat[2] and math.gcd(pat[1], pat[2]) == 1
        assert int(pb["gallai_ub"]) == pat[2] * int(pb["hj_ub"]) + 1
    return {"T6_rup_steps": steps6, "T7_cubes": len(leaf_by_prefix), "T7_rup_steps": verified_t7_steps, **sos_res}


# ===========================================================================
# 6. 1D Gallai Parity SOS & Cyclic Max-Cut SDP Verification
# ===========================================================================

def _verify_5homothet_and_window_exact(S: tuple[int, ...], w_opt: int | None):
    g_lines = [[r + s for s in S] for r in S] + [[2 * s for s in S]]
    mults: dict[int, int] = {}
    for ln in g_lines:
        for pt in ln:
            mults[pt] = mults.get(pt, 0) + 1
    assert all(v % 2 == 0 for v in mults.values())
    if w_opt is None:
        return None
    lines_w = [
        [u + d * s for s in S]
        for d in range(1, (w_opt - 1) // S[3] + 1)
        for u in range(w_opt - d * S[3])
    ]
    best_spin = -10**9
    for mask in range(1 << w_opt):
        x = [1 if ((mask >> i) & 1) else -1 for i in range(w_opt)]
        ok = True
        sp = 0
        for ln in lines_w:
            s_ln = sum(x[p] for p in ln)
            if abs(s_ln) == 4:
                ok = False
                break
            sp += (s_ln * s_ln - 4) // 2
        if ok and sp > best_spin:
            best_spin = sp
    assert best_spin < 0
    win_lags: dict[int, int] = {}
    for ln in lines_w:
        for i in range(4):
            for j in range(i + 1, 4):
                lag = ln[j] - ln[i]
                win_lags[lag] = win_lags.get(lag, 0) + 1
    return {"w": w_opt, "max_spin": best_spin, "lags": win_lags, "lines": lines_w}


def verify_1d_gallai_sos_and_sdp(vdw_dir: Path) -> dict[str, int]:
    sos_data = json.loads((vdw_dir / "CERT_1D_GALLAI_PARITY_SOS.json").read_text(encoding="utf-8"))
    sdp_data = json.loads((vdw_dir / "CERT_1D_GALLAI_MAXCUT_SDP.json").read_text(encoding="utf-8"))

    for entry in sos_data["parity_sos_certs"] + sos_data.get("min_N_sos_certs", []):
        S = tuple(int(v) for v in entry["S"])
        D = int(entry["D"])
        K = int(entry["K"])
        assert K == 2 * S[3] * D and int(entry["kappa_G_ub"]) == 2 * D - 1
        win_info = _verify_5homothet_and_window_exact(S, entry["win_w"])
        if win_info is not None:
            assert win_info["max_spin"] == int(entry["win_max_spin"])

        single_lags: dict[int, int] = {}
        for i in range(4):
            for j in range(i + 1, 4):
                lag = S[j] - S[i]
                single_lags[lag] = single_lags.get(lag, 0) + 1
        gad_lags: dict[int, int] = {}
        for _r in S:
            for k, v in single_lags.items():
                gad_lags[k] = gad_lags.get(k, 0) + v
        for k, v in single_lags.items():
            gad_lags[2 * k] = gad_lags.get(2 * k, 0) + v

        den_c = int(entry["den_c"])
        c_ints = [int(v) for v in entry["c_ints"]]
        r_ints = [int(v) for v in entry["r_ints"]]
        meta_c = entry["meta_c"]
        assert all(x >= 0 for x in c_ints) and sum(c_ints) == den_c
        assert len(r_ints) == 2 * D and all(x >= 0 for x in r_ints)

        t_exact = [Fraction(0)] * K
        B_bdy = Fraction(0)
        for ci, (kind, d) in enumerate(meta_c):
            d = int(d)
            if c_ints[ci] == 0:
                continue
            cw = Fraction(c_ints[ci], den_c)
            if kind == "5hom":
                L_span = 2 * d * S[3]
                miss_sum = sum(
                    L_span - (S[j] - S[i]) * d for _r in S for i in range(4) for j in range(i + 1, 4)
                ) + sum(L_span - 2 * (S[j] - S[i]) * d for i in range(4) for j in range(i + 1, 4))
                B_bdy += cw * (2 * L_span + miss_sum)
                for lag, cnt in gad_lags.items():
                    t_exact[lag * d - 1] += cw * cnt
            elif kind == "win":
                ws = Fraction(2, -win_info["max_spin"])
                L_span = d * (win_info["w"] - 1)
                miss_sum = sum(
                    L_span - (ln[j] - ln[i]) * d for ln in win_info["lines"] for i in range(4) for j in range(i + 1, 4)
                )
                B_bdy += cw * (2 * L_span + ws * miss_sum)
                for lag, cnt in win_info["lags"].items():
                    t_exact[lag * d - 1] += cw * cnt * ws
            else:
                raise AssertionError(f"Unknown gadget kind {kind}")

        for m_idx, rv in enumerate(r_ints, start=1):
            if rv == 0:
                continue
            rw = Fraction(rv, den_c)
            L_span = m_idx * S[3]
            miss_sum = sum(L_span - (S[j] - S[i]) * m_idx for i in range(4) for j in range(i + 1, 4))
            B_bdy += rw * miss_sum
            for lag, cnt in single_lags.items():
                t_exact[lag * m_idx - 1] += rw * cnt

        den_q = int(entry["den_q"])
        q_frac = [Fraction(int(v), den_q) for v in entry["q_ints"]]
        assert len(q_frac) == K + 1
        q0_sq = sum((x * x for x in q_frac), Fraction(0))
        l1_err = Fraction(0)
        for k in range(1, K + 1):
            corr_k = sum((q_frac[j] * q_frac[j + k] for j in range(K + 1 - k)), Fraction(0))
            l1_err += abs(t_exact[k - 1] - corr_k)
        rhs_bound = Fraction(1, 2) * q0_sq + l1_err
        assert rhs_bound < Fraction(2)
        margin = Fraction(2) - rhs_bound
        assert B_bdy == Fraction(int(entry["B_bdy_num"]), int(entry["B_bdy_den"]))
        assert int(entry["N_interval_sos_ub"]) == int(B_bdy // margin) + 1

    # Verify Cyclic Z_N Max-Cut SDP Cholesky-Gershgorin big-int certificates
    sos_w_by_name = {e["name"]: e for e in sos_data["parity_sos_certs"]}
    for rec in sdp_data["maxcut_sdp_certs"]:
        S = tuple(int(v) for v in rec["S"])
        w_opt = sos_w_by_name[rec["name"]]["win_w"]
        win_info = _verify_5homothet_and_window_exact(S, w_opt) if w_opt is not None else None
        cert = rec["cyclic_maxcut_sdp"]
        assert cert is not None and cert["domain"] == "cyclic_Z_N"
        N = int(cert["N_sdp"])
        M_int = [[0] * N for _ in range(N)]
        B_rhs_int = 0
        for gw in cert["group_weights"]:
            kind = gw["kind"]
            d = int(gw["d"])
            wt = int(gw["weight"])
            neg_rhs = int(gw["neg_rhs"])
            assert wt >= 0 and int(gw["count"]) == N
            if kind == "5hom":
                assert neg_rhs == 2
                lines = [[(r * d + d * s) % N for s in S] for r in S] + [[(2 * d * s) % N for s in S]]
            elif kind == "win":
                assert neg_rhs == -win_info["max_spin"]
                lines = [[(d * p) % N for p in ln] for ln in win_info["lines"]]
            elif kind == "single":
                assert neg_rhs == 0
                lines = [[(d * s) % N for s in S]]
            else:
                raise AssertionError(f"Unknown kind {kind}")
            for ln in lines:
                assert len(set(ln)) == 4
                for i in range(4):
                    ai = ln[i]
                    for j in range(i + 1, 4):
                        aj = ln[j]
                        assert ai != aj
                        for u in range(N):
                            ua = (u + ai) % N
                            ub = (u + aj) % N
                            M_int[ua][ub] += wt
                            M_int[ub][ua] += wt
            B_rhs_int += wt * 2 * N * neg_rhs

        assert all(M_int[i][i] == 0 for i in range(N))
        assert B_rhs_int == int(cert["B_rhs_int"]) and B_rhs_int > 0

        L_bits = int(cert["L_bits"])
        L_sq = 1 << (2 * L_bits)
        D_den = int(cert["D_den"])
        d_num = [int(v) for v in cert["d_num"]]
        L_int = [[int(v) for v in row] for row in cert["L_int"]]
        assert len(d_num) == N and len(L_int) == N
        for i in range(N):
            assert len(L_int[i]) == i + 1

        # Exact L * L^T + Gershgorin bound
        tr_D = Fraction(0)
        for i in range(N):
            li = L_int[i]
            row_abs = Fraction(0)
            for j in range(N):
                lj = L_int[j]
                lim = min(i, j) + 1
                llt_ij = sum(li[k] * lj[k] for k in range(lim))
                target_ij = Fraction(d_num[i], D_den) if i == j else Fraction(M_int[i][j])
                row_abs += abs(Fraction(llt_ij, L_sq) - target_ij)
            tr_D += Fraction(d_num[i], D_den) + row_abs
        assert tr_D == Fraction(int(cert["tr_D_cert_num"]), int(cert["tr_D_cert_den"]))
        assert tr_D < Fraction(B_rhs_int)

    return {
        "sos_patterns": len(sos_data["parity_sos_certs"]),
        "min_N_sos_patterns": len(sos_data.get("min_N_sos_certs", [])),
        "maxcut_patterns": len(sdp_data["maxcut_sdp_certs"]),
    }


def _verify_zerotv_gadget_and_drup(
    vdw_dir: Path,
    ncol: int,
    S: tuple[int, ...],
    m: int,
    smax: int,
    b_forced: int,
    sharp_witness: list[int],
    drup_file: str | None = None,
    pivots_used: list[int] | None = None,
    cube_proofs: list[dict] | None = None,
    expected_rup_steps: int = 0,
    check_drups: bool = True,
    verified_cache: dict | None = None,
) -> list[tuple[int, ...]]:
    if ncol == 3:
        _, p, q = S
        homs = [(u, u + p * s, u + q * s) for s in range(1, min(smax, (m - 1) // q) + 1) for u in range(m - q * s)]
    else:
        _, p1, p2, p3 = S
        homs = [(u, u + p1 * s, u + p2 * s, u + p3 * s) for s in range(1, min(smax, (m - 1) // p3) + 1) for u in range(m - p3 * s)]
    C = len(homs)

    # 1. Verify sharp SAT witness
    assert len(sharp_witness) == m
    if ncol == 3:
        assert all(x in (0, 1, 2) for x in sharp_witness)
        assert sum(1 for a, b, c in homs if sharp_witness[a] == sharp_witness[b] == sharp_witness[c]) == 0
        assert sum(1 for a, b, c in homs if len({sharp_witness[a], sharp_witness[b], sharp_witness[c]}) == 3) == b_forced
    else:
        assert all(x in (-1, 1) for x in sharp_witness)
        assert sum(1 for vs in homs if abs(sum(sharp_witness[v] for v in vs)) == 4) == 0
        assert sum(1 for vs in homs if sum(sharp_witness[v] for v in vs) == 0) == b_forced

    if not check_drups:
        return homs

    cache_key = (
        ncol, S, m, smax, b_forced,
        drup_file or "",
        tuple(int(p) for p in pivots_used) if pivots_used else (),
        int(expected_rup_steps),
    )
    if verified_cache is not None and cache_key in verified_cache:
        assert verified_cache[cache_key] == int(expected_rup_steps)
        return homs

    # 2. Reconstruct deterministic gadget UNSAT CNF (b <= b_forced - 1)
    cls_u: list[list[int]] = []
    if ncol == 3:
        def cv(pt: int, col: int) -> int:
            return 3 * pt + col + 1
        cls_u.extend([[cv(0, 0)], [-cv(0, 1)], [-cv(0, 2)], [-cv(1, 2)]])
        for i in range(m):
            cls_u.extend([[cv(i, 0), cv(i, 1), cv(i, 2)], [-cv(i, 0), -cv(i, 1)], [-cv(i, 0), -cv(i, 2)], [-cv(i, 1), -cv(i, 2)]])
        for a, b, c in homs:
            for col in range(3):
                cls_u.append([-cv(a, col), -cv(b, col), -cv(c, col)])
        ind_base = 3 * m + 1
        ind_vars = [ind_base + k for k in range(C)]
        for k, (a, b, c) in enumerate(homs):
            rv = ind_vars[k]
            for c0, c1, c2 in itertools.permutations((0, 1, 2)):
                cls_u.append([-cv(a, c0), -cv(b, c1), -cv(c, c2), rv])
        top_id = ind_base + C - 1
    else:
        cls_u.append([1])
        for a, b, c, d in homs:
            va, vb, vc, vd = a + 1, b + 1, c + 1, d + 1
            cls_u.append([va, vb, vc, vd])
            cls_u.append([-va, -vb, -vc, -vd])
        ind_base = m + 1
        ind_vars = [ind_base + k for k in range(C)]
        for k, (a, b, c, d) in enumerate(homs):
            bv = ind_vars[k]
            xs = [a + 1, b + 1, c + 1, d + 1]
            for neg_pair in itertools.combinations(range(4), 2):
                cls_u.append([(xs[i] if i in neg_pair else -xs[i]) for i in range(4)] + [bv])
        top_id = ind_base + C - 1
    card_cls, _ = totalizer_atmost(ind_vars, b_forced - 1, top_id)
    cls_u.extend(card_cls)

    if drup_file:
        lines = (vdw_dir / drup_file).read_text(encoding="utf-8").splitlines()
        ok_g, st_g = verify_rup_lines(cls_u, lines)
        assert ok_g and st_g == int(expected_rup_steps), f"Zero-TV gadget DRUP failed for {drup_file}"
        tot_st = st_g
    else:
        assert pivots_used is not None and cube_proofs is not None
        pivots = [int(p) for p in pivots_used]
        leaf_map = {tuple((int(a[0]), int(a[1])) for a in lf["assignments"]): lf for lf in cube_proofs}
        unvis = set(leaf_map.keys())

        def _check_gad_cover(depth: int, pref: tuple[tuple[int, int], ...]):
            if pref in leaf_map:
                unvis.discard(pref)
                return
            assert depth < len(pivots)
            pv = pivots[depth]
            for val in ((0, 1, 2) if ncol == 3 else (0, 1)):
                _check_gad_cover(depth + 1, pref + ((pv, val),))

        _check_gad_cover(0, ())
        assert not unvis
        tot_st = 0
        for pref, lf in leaf_map.items():
            units = [
                [3 * pv + val + 1] if ncol == 3 else ([(pv + 1) if val == 1 else -(pv + 1)])
                for pv, val in pref
            ]
            lines = (vdw_dir / lf["drup_file"]).read_text(encoding="utf-8").splitlines()
            ok_c, st_c = verify_rup_lines(cls_u + units, lines)
            assert ok_c and st_c == int(lf["rup_steps"])
            tot_st += st_c
        assert tot_st == int(expected_rup_steps)

    if verified_cache is not None:
        verified_cache[cache_key] = tot_st
    return homs


def verify_zerotv_cholesky_sdp(vdw_dir: Path, check_drups: bool = True, verified_cache: dict | None = None) -> int:
    data = json.loads((vdw_dir / "CERT_1D_ZEROTV_CHOLESKY_SDP.json").read_text(encoding="utf-8"))
    certs = data["zerotv_sdp_certs"]
    for rec in certs:
        S = tuple(int(v) for v in rec["S"])
        ncol = int(rec["n_colors"])
        m = int(rec["m"])
        smax = int(rec["smax"])
        b_forced = int(rec["b_forced"])

        homs = _verify_zerotv_gadget_and_drup(
            vdw_dir=vdw_dir,
            ncol=ncol,
            S=S,
            m=m,
            smax=smax,
            b_forced=b_forced,
            sharp_witness=rec["sharp_witness"],
            drup_file=rec.get("drup_file"),
            pivots_used=rec.get("pivots_used"),
            cube_proofs=rec.get("cube_proofs"),
            expected_rup_steps=int(rec["rup_steps"]),
            check_drups=check_drups,
            verified_cache=verified_cache,
        )
        C = len(homs)
        assert C == int(rec["C_homothets"])

        # 3. Reconstruct exact Q_int matrix + banded Gershgorin bound in Fraction arithmetic
        N = int(rec["N_sdp"])
        D = int(rec["D"])
        S_r = int(rec.get("S_r", 0))
        bw = int(rec["bandwidth"])
        sym_denom = int(rec["sym_denom"])
        C_DEN = int(rec["C_DEN"])
        P_DEN = int(rec["P_DEN"])
        L_DEN = int(rec["L_DEN"])
        Q_DEN = int(rec["Q_DEN"])
        assert Q_DEN == sym_denom * C * C_DEN * P_DEN
        assert sym_denom == (6 if ncol == 3 else 12)
        bonus = Fraction(b_forced, (2 if ncol == 3 else 3) * C)
        assert bonus == Fraction(int(rec["bonus_num"]), int(rec["bonus_den"]))

        c_ints = [int(v) for v in rec["c_ints"]]
        assert len(c_ints) == D and all(x >= 0 for x in c_ints) and sum(c_ints) == C_DEN
        r_ints = [int(v) for v in rec.get("r_ints", [])]
        assert len(r_ints) == S_r and all(x >= 0 for x in r_ints)

        Q_int = [[0] * N for _ in range(N)]
        p_by_d = rec["p_ints_by_d"]
        d_nz = 0
        for d in range(1, D + 1):
            cd = c_ints[d - 1]
            if cd == 0:
                continue
            d_nz = max(d_nz, d)
            L_u = N - d * (m - 1)
            pv = [int(v) for v in p_by_d[str(d)]]
            assert len(pv) == L_u and all(x >= 0 for x in pv) and sum(pv) == P_DEN
            for u, pu in enumerate(pv):
                wb = cd * pu
                for vs in homs:
                    for ia in range(len(vs)):
                        va = u + d * vs[ia]
                        for ib in range(ia + 1, len(vs)):
                            vb = u + d * vs[ib]
                            Q_int[va][vb] += wb
                            Q_int[vb][va] += wb

        single_pairs = [(S[i], S[j]) for i in range(len(S)) for j in range(i + 1, len(S))]
        p_r_by_s = rec.get("p_r_ints_by_s", {})
        s_r_nz = 0
        for s in range(1, S_r + 1):
            rs = r_ints[s - 1]
            if rs == 0:
                continue
            s_r_nz = max(s_r_nz, s)
            L_u = N - s * S[-1]
            pv = [int(v) for v in p_r_by_s[str(s)]]
            assert len(pv) == L_u and all(x >= 0 for x in pv) and sum(pv) == P_DEN
            for u, pu in enumerate(pv):
                wb = rs * pu
                for p0, q0 in single_pairs:
                    va, vb = u + s * p0, u + s * q0
                    Q_int[va][vb] += wb
                    Q_int[vb][va] += wb

        max_lag_h = max(vs[-1] - vs[0] for vs in homs)
        assert bw >= min(N - 1, max(d_nz * max_lag_h, s_r_nz * S[-1]))

        d_num = [int(v) for v in rec["d_num"]]
        assert len(d_num) == N and all(x >= 1 for x in d_num)
        L_band = [[int(v) for v in row] for row in rec["L_band"]]
        assert len(L_band) == N
        for i in range(N):
            assert len(L_band[i]) == i - max(0, i - bw) + 1

        L2 = L_DEN * L_DEN
        tot_err = 0
        for i in range(N):
            ri = L_band[i]
            i0 = max(0, i - bw)
            di = d_num[i]
            q_row = Q_int[i]
            for j in range(i0, i + 1):
                rj = L_band[j]
                j0 = max(0, j - bw)
                off = i0 - j0
                llt_ij = sum(a * b for a, b in zip(ri, rj[off:]))
                tgt = di if i == j else q_row[j]
                err = abs(tgt * L2 - Q_DEN * llt_ij)
                tot_err += err if i == j else 2 * err
        tr_cert = Fraction(sum(d_num), Q_DEN) + Fraction(tot_err, Q_DEN * L2)
        assert tr_cert == Fraction(int(rec["tr_D_cert_num"]), int(rec["tr_D_cert_den"]))
        assert tr_cert < bonus, f"Zero-TV SDP Gershgorin bound not < bonus for {rec['name']}"

    return len(certs)


def verify_fused_sos_and_3dcube_pullback(
    vdw_dir: Path,
    check_drups: bool = True,
    verified_cache: dict | None = None,
) -> dict:
    """Pure-stdlib exact rational & 2WL DRUP verifier for CERT_FUSED_SOS_AND_3DCUBE_PULLBACK.json."""
    c = json.loads((vdw_dir / "CERT_FUSED_SOS_AND_3DCUBE_PULLBACK.json").read_text(encoding="utf-8"))
    fused = c["fused_cepstral_sos_certificates"]
    assert "G3_013" not in fused and "G3_014" not in fused, "Unsound G3_013/G3_014 must not be present"
    assert len(fused) == 11

    for name, rec in fused.items():
        S = tuple(int(v) for v in rec["S"])
        nc = int(rec["n_colors"])
        M_step = int(rec["M_step"])
        assert int(rec["kappa_gal_ub"]) == M_step - 1, f"{name}: kappa_gal_ub != M_step - 1"
        K_tot, K_slack = int(rec["K_tot"]), int(rec["K_slack"])
        assert K_slack <= M_step, f"{name}: K_slack exceeds M_step"
        C_DEN, Q_DEN = int(rec["C_DEN"]), int(rec["Q_DEN"])
        c_int = [int(v) for v in rec["c_int"]]
        r_int = [int(v) for v in rec["r_int"]]
        q_int = [int(v) for v in rec["q_int"]]
        assert all(x >= 0 for x in c_int) and sum(c_int) == C_DEN
        assert all(x >= 0 for x in r_int) and len(r_int) == K_slack
        assert len(q_int) == K_tot + 1

        s_lags: dict[int, int] = {}
        for a, b in itertools.combinations(S, 2):
            s_lags[b - a] = s_lags.get(b - a, 0) + 1
        assert {str(k): v for k, v in sorted(s_lags.items())} == rec["single_lags"]

        t_ex = [Fraction(0)] * K_tot
        off = 0
        for gm in rec["gadgets"]:
            kind = gm["kind"]
            d_max = int(gm["d_max"])
            nrm = Fraction(int(gm["norm_num"]), int(gm["norm_den"]))
            if kind == "5hom":
                assert nc == 2 and len(S) == 4 and 2 * d_max <= M_step and nrm == Fraction(2)
                lines5 = [[r_s + s for s in S] for r_s in S] + [[2 * s for s in S]]
                vmult: dict[int, int] = {}
                for ln in lines5:
                    for pt in ln:
                        vmult[pt] = vmult.get(pt, 0) + 1
                assert all(v % 2 == 0 for v in vmult.values())
                glags: dict[int, int] = {}
                for ln in lines5:
                    for a, b in itertools.combinations(ln, 2):
                        glags[b - a] = glags.get(b - a, 0) + 1
            elif kind in ("potts_window", "sat_win"):
                m_w = int(gm["m"])
                smax = int(gm["smax"])
                bf = int(gm["b_forced"])
                assert smax * d_max <= M_step
                exp_nrm = Fraction(3 * bf, 2) if nc == 3 else Fraction(2 * bf, 1)
                assert nrm == exp_nrm
                homs = _verify_zerotv_gadget_and_drup(
                    vdw_dir=vdw_dir,
                    ncol=nc,
                    S=S,
                    m=m_w,
                    smax=smax,
                    b_forced=bf,
                    sharp_witness=gm["sharp_witness"],
                    drup_file=gm.get("drup_file"),
                    pivots_used=gm.get("pivots_used"),
                    cube_proofs=gm.get("cube_proofs"),
                    expected_rup_steps=int(gm["rup_steps"]),
                    check_drups=check_drups,
                    verified_cache=verified_cache,
                )
                glags = {}
                for ln in homs:
                    for a, b in itertools.combinations(ln, 2):
                        glags[b - a] = glags.get(b - a, 0) + 1
            elif kind == "bf_win":
                assert nc == 2 and len(S) == 4
                m_w = int(gm["m"])
                smax = int(gm["smax"])
                assert smax * d_max <= M_step and m_w <= 16
                homs_bf = [
                    [u + s0 * s for s in S]
                    for s0 in range(1, min(smax, (m_w - 1) // S[-1]) + 1)
                    for u in range(m_w - S[-1] * s0)
                ]
                best_sp = -(10**9)
                for mask in range(1 << m_w):
                    xv = [1 if ((mask >> i) & 1) else -1 for i in range(m_w)]
                    ok = True
                    sp = 0
                    for ln in homs_bf:
                        ss = xv[ln[0]] + xv[ln[1]] + xv[ln[2]] + xv[ln[3]]
                        if abs(ss) == 4:
                            ok = False
                            break
                        sp += (ss * ss - 4) // 2
                    if ok and sp > best_sp:
                        best_sp = sp
                assert nrm == Fraction(-best_sp, 1), f"{name}: bf_win max_spin mismatch"
                glags = {}
                for ln in homs_bf:
                    for a, b in itertools.combinations(ln, 2):
                        glags[b - a] = glags.get(b - a, 0) + 1
            else:
                raise AssertionError(f"Unknown gadget kind {kind}")

            assert {str(k): v for k, v in sorted(glags.items())} == gm["lags"]
            for d in range(1, d_max + 1):
                cv = c_int[off + d - 1]
                if cv:
                    w = Fraction(cv, C_DEN) / nrm
                    for lag_k, cnt in glags.items():
                        t_ex[d * lag_k - 1] += w * cnt
            off += d_max
        assert off == len(c_int)

        s_norm = sum(s_lags.values())
        for m_i, rv in enumerate(r_int, start=1):
            if rv:
                w = Fraction(rv, C_DEN * s_norm)
                for lag_k, cnt in s_lags.items():
                    t_ex[m_i * lag_k - 1] += w * cnt

        sum_q2 = sum(x * x for x in q_int)
        Q2_DEN = Q_DEN * Q_DEN
        l1_err = Fraction(0)
        for k in range(1, K_tot + 1):
            auto_k = sum(q_int[j] * q_int[j + k] for j in range(K_tot + 1 - k))
            l1_err += abs(t_ex[k - 1] - Fraction(auto_k, Q2_DEN))
        mgn = Fraction(1) - (Fraction(sum_q2, 2 * Q2_DEN) + l1_err)
        assert mgn > 0 and mgn == Fraction(int(rec["exact_margin_num"]), int(rec["exact_margin_den"]))

    pb = c["simplex_to_cube_and_rado_pullbacks"]
    pb_checks = 0
    assert int(pb["universal_3color_kappa_gal_ub"]["universal_bound"]) == 132
    assert int(pb["cube_grid_corner_CR_grid_4_2"]["bound"]) == 36 + 1
    pb_checks += 2
    for r4 in pb["rado_4term_2color_pullbacks"]:
        a_vec = [int(x) for x in r4["a"]]
        w_vec = [int(x) for x in r4["pullback_tuple"]]
        c_val = int(r4["c"])
        assert sum(a_vec) == c_val and len(w_vec) == 4 and len(set(w_vec)) == 4 and min(w_vec) == 0
        assert sum(ai * wi for ai, wi in zip(a_vec, w_vec[:3])) == c_val * w_vec[3]
        assert int(r4["rado_ub"]) == max(w_vec) * int(r4["hj_sym_4_2"]) + 1
        pb_checks += 1
    for fb in pb["frame_pullback_bounds"]:
        assert int(fb["pullback_ub"]) == 2 * int(fb["hj_sym_3_r"]) + 1
        pb_checks += 1
    for r3 in pb["rado_3term_3color_improvements"]:
        c_val = int(r3["c"])
        assert int(r3["hj_sym_pm_3_3"]) == 144
        assert int(r3["hj_sym_3_3"]) == 229
        assert int(r3["rado_ub"]) == c_val * 144 + 1 <= c_val * 229 + 1
        pb_checks += 1

    return {"fused_sos": len(fused), "pullback_checks": pb_checks}


# ===========================================================================
# 7. Off-Diagonal Van der Waerden & r_3 Verification
# ===========================================================================

def _is_3ap_free(S: list[int]) -> bool:
    sset = set(S)
    s_sorted = sorted(sset)
    for i in range(len(s_sorted)):
        for j in range(i + 1, len(s_sorted)):
            if 2 * s_sorted[j] - s_sorted[i] in sset:
                return False
    return True


def _all_3aps(N: int) -> list[tuple[int, int, int]]:
    return [
        (a, a + d, a + 2 * d)
        for a in range(1, N + 1)
        for d in range(1, (N - a) // 2 + 1)
    ]


def verify_offdiag_vdw(vdw_dir: Path, check_drups: bool = True) -> dict[str, int]:
    data = json.loads((vdw_dir / "CERT_OFFDIAG_VDW.json").read_text(encoding="utf-8"))
    n_sat = 0
    n_drup = 0

    for rec in data["calibrations"] + data["frontier_checks"]:
        st = rec["status"]
        N = int(rec["N"])
        r = int(rec["r"])
        target = int(rec["target_sum"])
        assert target == N - (r - 2)
        if st == "SAT":
            A = rec["witness_A"]
            B = rec["witness_B"]
            assert all(1 <= x <= N for x in A + B)
            assert len(set(A) & set(B)) == 0
            assert len(A) + len(B) >= target
            assert _is_3ap_free(A) and _is_3ap_free(B)
            n_sat += 1
        elif st == "UNSAT" and rec.get("drup_file"):
            if check_drups:
                cls: list[list[int]] = [[-x, -(N + x)] for x in range(1, N + 1)]
                if rec.get("sym_break_swap"):
                    cls.insert(0, [-(N + 1)])
                for x, y, z in _all_3aps(N):
                    cls.append([-x, -y, -z])
                    cls.append([-(N + x), -(N + y), -(N + z)])
                c_cls, _ = totalizer_atleast(list(range(1, 2 * N + 1)), target, 2 * N)
                cls.extend(c_cls)
                drup_lines = (vdw_dir / rec["drup_file"]).read_text(encoding="utf-8").splitlines()
                ok, steps = verify_rup_lines(cls, drup_lines)
                assert ok and steps == int(rec["rup_steps"]), f"DRUP failed for {rec['drup_file']}"
            n_drup += 1

    for rec in data["r3_extremal_checks"]:
        if rec["status"] == "SAT" and rec["witness"] is not None:
            w = rec["witness"]
            assert len(w) >= int(rec["tested_ub"]) + 1 and _is_3ap_free(w)

    calib_unsat_by_r = {
        int(rec["r"]): rec for rec in data["calibrations"] if rec["status"] == "UNSAT"
    }
    for cd in data.get("collision_deficits", []):
        r_v = int(cd["r"])
        n_ex = int(cd["exact_w"])
        assert calib_unsat_by_r[r_v]["N"] == n_ex and calib_unsat_by_r[r_v].get("drup_file")
        assert int(cd["two_r3"]) == 2 * int(cd["r3_at_N"])
        assert int(cd["disjoint_packing_ub"]) == int(calib_unsat_by_r[r_v]["target_sum"]) - 1
        assert int(cd["collision_deficit_lb"]) == int(cd["two_r3"]) - int(cd["disjoint_packing_ub"])

    # 1. Monolithic reflection-cut DRUP r_3(50) <= 16
    rc50 = data["r3_50_refcut_cert"]
    assert int(rc50["N"]) == 50 and int(rc50["k_ub"]) == 16
    assert int(rc50["half_h"]) == 25 and int(rc50["b_half_ub"]) == 8
    if check_drups:
        cls50: list[list[int]] = [[-x, -y, -z] for (x, y, z) in _all_3aps(50)]
        c50a, top50 = totalizer_atleast(list(range(1, 51)), 17, 50)
        cls50.extend(c50a)
        c50b, _ = totalizer_atmost(list(range(1, 26)), 8, top50)
        cls50.extend(c50b)
        lines50 = (vdw_dir / rc50["drup_file"]).read_text(encoding="utf-8").splitlines()
        ok50, st50 = verify_rup_lines(cls50, lines50)
        assert ok50 and st50 == int(rc50["rup_steps"])

    # 2. 4-Block composition-split DRUP r_3(70) <= 20
    bc70 = data["r3_70_block_cert"]
    assert int(bc70["N"]) == 70 and int(bc70["k_ub"]) == 20
    assert int(bc70["half_h"]) == 35 and int(bc70["b_half_ub"]) == 10
    assert bc70["blocks"] == [[1, 17], [18, 35], [36, 53], [54, 70]]
    blocks70 = [list(range(a, b + 1)) for a, b in bc70["blocks"]]
    B1, B2, B3, B4 = blocks70
    R70 = list(range(36, 71))

    base_map = {(int(b["L"]), int(b["u"])): b for b in bc70["base_lemmas"]}
    assert set(base_map.keys()) == {(18, 8), (35, 13), (36, 14)}
    tot70_steps = sum(int(b["rup_steps"]) for b in bc70["base_lemmas"])
    tot70_files = len(bc70["base_lemmas"])
    if check_drups:
        for (L, u), b in base_map.items():
            cls_l = [[-x, -y, -z] for (x, y, z) in _all_3aps(L)]
            c_l, _ = totalizer_atleast(list(range(1, L + 1)), u + 1, L)
            cls_l.extend(c_l)
            lines_l = (vdw_dir / b["drup_file"]).read_text(encoding="utf-8").splitlines()
            ok_l, st_l = verify_rup_lines(cls_l, lines_l)
            assert ok_l and st_l == int(b["rup_steps"]), f"Base lemma failed: {b['drup_file']}"

    pair_cases = bc70["pair_cases"]
    assert len(pair_cases) == int(bc70["num_pair_cases"])
    pair_map = {(int(p["c1"]), int(p["c2"])): p for p in pair_cases}
    expected_pairs = {(c1, c2) for c1 in range(9) for c2 in range(9) if 8 <= c1 + c2 <= 10}
    assert set(pair_map.keys()) == expected_pairs

    aps70 = [[-x, -y, -z] for (x, y, z) in _all_3aps(70)]
    for (c1, c2), prec in pair_map.items():
        rem = 21 - (c1 + c2)
        lb34 = rem - 8
        mode = prec["mode"]
        if mode == "envelope":
            if check_drups:
                cls_env = list(aps70)
                top = 70
                if c1 > 0:
                    cb, top = totalizer_atleast(B1, c1, top)
                    cls_env.extend(cb)
                if c2 > 0:
                    cb, top = totalizer_atleast(B2, c2, top)
                    cls_env.extend(cb)
                cb, top = totalizer_atleast(R70, rem, top)
                cls_env.extend(cb)
                cb, top = totalizer_atleast(B3, lb34, top)
                cls_env.extend(cb)
                cb, top = totalizer_atleast(B4, lb34, top)
                cls_env.extend(cb)
                lines_e = (vdw_dir / prec["drup_file"]).read_text(encoding="utf-8").splitlines()
                ok_e, st_e = verify_rup_lines(cls_env, lines_e)
                assert ok_e and st_e == int(prec["rup_steps"]), f"Envelope failed: {prec['drup_file']}"
            tot70_steps += int(prec["rup_steps"])
            tot70_files += 1
        elif mode == "split_c3_c4":
            subs = prec["subcases"]
            sub_map = {(int(s["c3"]), int(s["c4"])): s for s in subs}
            expected_subs = {
                (c3, rem - c3)
                for c3 in range(rem - 8, 9)
                if 0 <= rem - c3 <= 8 and c2 + c3 <= 14
            }
            assert len(subs) == len(sub_map) and set(sub_map.keys()) == expected_subs
            for (c3, c4), srec in sub_map.items():
                if check_drups:
                    cls_s = list(aps70)
                    top_s = 70
                    for blk, cc in ((B1, c1), (B2, c2), (B3, c3), (B4, c4)):
                        if cc > 0:
                            cb, top_s = totalizer_atleast(blk, cc, top_s)
                            cls_s.extend(cb)
                    lines_s = (vdw_dir / srec["drup_file"]).read_text(encoding="utf-8").splitlines()
                    ok_s, st_s = verify_rup_lines(cls_s, lines_s)
                    assert ok_s and st_s == int(srec["rup_steps"]), f"Subcase failed: {srec['drup_file']}"
                tot70_steps += int(srec["rup_steps"])
                tot70_files += 1
        else:
            raise AssertionError(f"Unknown r3(70) pair mode: {mode}")

    assert tot70_files == int(bc70["total_drup_files"]) and tot70_steps == int(bc70["total_rup_steps"])

    # 3. Verify exact high-r theorems & high-r intervals
    cert_ub_by_ref = {
        "r3_50_refcut_cert": (int(rc50["N"]), int(rc50["k_ub"])),
        "r3_70_block_cert": (int(bc70["N"]), int(bc70["k_ub"])),
    }
    high_r_checked = 0
    for hr in data.get("exact_high_r_offdiag", []):
        r_h = int(hr["r"])
        exact_w = int(hr["exact_w"])
        N_sat = int(hr["N_sat"])
        assert N_sat < exact_w
        A = hr["witness_A"]
        B = hr["witness_B"]
        assert all(1 <= x <= N_sat for x in A + B)
        assert len(set(A) & set(B)) == 0
        assert _is_3ap_free(A) and _is_3ap_free(B)
        assert len(A) + len(B) >= N_sat - (r_h - 2)
        c_N, c_kub = cert_ub_by_ref[hr["cert_ref"]]
        assert exact_w <= c_N and int(hr["r3_ub_used"]) == c_kub
        assert 2 * c_kub < exact_w - (r_h - 2)
        high_r_checked += 1

    for hi in data.get("high_r_intervals", []):
        r_i = int(hi["r"])
        w_lb = int(hi["w_lb"])
        w_ub = int(hi["w_ub"])
        N_sat = int(hi["N_sat"])
        assert N_sat < w_lb <= w_ub
        A = hi["witness_A"]
        B = hi["witness_B"]
        assert all(1 <= x <= N_sat for x in A + B)
        assert len(set(A) & set(B)) == 0
        assert _is_3ap_free(A) and _is_3ap_free(B)
        assert len(A) + len(B) >= N_sat - (r_i - 2)
        c_N, c_kub = cert_ub_by_ref[hi["cert_ref"]]
        assert w_ub <= c_N and int(hi["r3_ub_used"]) == c_kub
        assert 2 * c_kub < w_ub - (r_i - 2)

    return {
        "sat_witnesses": n_sat,
        "drup_proofs": n_drup,
        "collision_deficits": len(data.get("collision_deficits", [])),
        "r3_70_files": tot70_files,
        "high_r_exact": high_r_checked,
        "high_r_intervals": len(data.get("high_r_intervals", [])),
    }


# ===========================================================================
# Main Entrypoint
# ===========================================================================

def verify_all(root_dir: Path = ROOT_DEFAULT) -> dict:
    t0 = time.perf_counter()
    cert_dir = root_dir / "certificates"
    ramsey_dir = cert_dir / "ramsey"
    vdw_dir = cert_dir / "vdw"

    n_man = verify_manifest(cert_dir)
    print(f"[PASS] manifest.json SHA-256 & sizes verified ({n_man} files)", flush=True)

    r_stats = verify_ramsey_all(ramsey_dir)
    print(f"[PASS] Classical Ramsey Track A/B & 2-colour excess Farkas verified ({r_stats})", flush=True)

    r46_stats = verify_r46_frontier(ramsey_dir)
    print(f"[PASS] R(4,6) frontier tetrahedral UB, Exoo 37 witnesses & K_36 near-witness verified ({r46_stats})", flush=True)

    f_cnt = verify_flag_blowup_sdp(ramsey_dir)
    print(f"[PASS] Blow-up Flag Algebra zero-float SDP verified ({f_cnt} targets)", flush=True)

    rdag_cnt = verify_ramsey_turan_dag(ramsey_dir)
    print(f"[PASS] Ramsey-Turan Stab(C) Farkas DAG verified ({rdag_cnt} checks)", flush=True)

    f5_cnt = verify_flag_5vertex_overlap_sos(ramsey_dir)
    print(f"[PASS] 5-vertex hypergeometric overlap Flag-SOS verified ({f5_cnt} targets)", flush=True)

    p_stats = verify_twosided_potts_and_rado(vdw_dir, check_drups=True)
    print(f"[PASS] Two-Sided Potts RUP/SOS/finite-N* & Rado verified ({p_stats})", flush=True)

    g_stats = verify_1d_gallai_sos_and_sdp(vdw_dir)
    print(f"[PASS] 1D Gallai Parity SOS & Cyclic Z_N Max-Cut SDP verified ({g_stats})", flush=True)

    ztv_cache: dict = {}
    ztv_cnt = verify_zerotv_cholesky_sdp(vdw_dir, check_drups=True, verified_cache=ztv_cache)
    print(f"[PASS] Banded Zero-TV 1D Cholesky-Gershgorin SDP verified ({ztv_cnt} patterns)", flush=True)

    fused_stats = verify_fused_sos_and_3dcube_pullback(vdw_dir, check_drups=True, verified_cache=ztv_cache)
    print(f"[PASS] Fused Cepstral SOS (11 sound patterns, incl. G_0127 & 125-cube G_0128) & 3D/Rado Pullbacks verified ({fused_stats})", flush=True)

    o_stats = verify_offdiag_vdw(vdw_dir, check_drups=True)
    print(f"[PASS] Off-Diagonal VdW witnesses & DRUP proofs verified ({o_stats})", flush=True)

    dt = round(time.perf_counter() - t0, 2)
    print(f"\nALL CERTIFICATES VERIFIED CLEANLY IN {dt:.2f}s (ZERO SHARED CODE, STDLIB ONLY).", flush=True)
    return {
        "manifest_files": n_man,
        "ramsey": r_stats,
        "r46_frontier": r46_stats,
        "flag_sdp_targets": f_cnt,
        "ramsey_turan_dag_checks": rdag_cnt,
        "flag_5vertex_sos_targets": f5_cnt,
        "potts_rado": p_stats,
        "gallai_1d": g_stats,
        "zerotv_patterns": ztv_cnt,
        "fused_sos_pullbacks": fused_stats,
        "offdiag_vdw": o_stats,
        "elapsed_s": dt,
    }


def verify_ramsey_only(root_dir: Path) -> dict:
    t0 = time.perf_counter()
    ramsey_dir = root_dir / "certificates" / "ramsey"
    r_stats = verify_ramsey_all(ramsey_dir)
    print(f"[PASS] Classical Ramsey Track A/B & 2-colour excess Farkas verified ({r_stats})", flush=True)
    r46_stats = verify_r46_frontier(ramsey_dir)
    print(f"[PASS] R(4,6) frontier tetrahedral UB, Exoo 37 witnesses & K_36 near-witness verified ({r46_stats})", flush=True)
    f_cnt = verify_flag_blowup_sdp(ramsey_dir)
    print(f"[PASS] Blow-up Flag Algebra zero-float SDP verified ({f_cnt} targets)", flush=True)
    rdag_cnt = verify_ramsey_turan_dag(ramsey_dir)
    print(f"[PASS] Ramsey-Turan Stab(C) Farkas DAG verified ({rdag_cnt} checks)", flush=True)
    f5_cnt = verify_flag_5vertex_overlap_sos(ramsey_dir)
    print(f"[PASS] 5-vertex hypergeometric overlap Flag-SOS verified ({f5_cnt} targets)", flush=True)
    dt = round(time.perf_counter() - t0, 2)
    print(f"\nRAMSEY CERTIFICATES VERIFIED IN {dt:.2f}s (STDLIB ONLY).", flush=True)
    return {
        "ramsey": r_stats,
        "r46_frontier": r46_stats,
        "flag_sdp_targets": f_cnt,
        "ramsey_turan_dag_checks": rdag_cnt,
        "flag_5vertex_sos_targets": f5_cnt,
        "elapsed_s": dt,
    }


def verify_additive_json_only(root_dir: Path) -> dict:
    t0 = time.perf_counter()
    vdw_dir = root_dir / "certificates" / "vdw"
    p_stats = verify_twosided_potts_and_rado(vdw_dir, check_drups=False)
    print(f"[PASS] Two-Sided Potts SOS/finite-N* & Rado verified (JSON/witness mode) ({p_stats})", flush=True)
    g_stats = verify_1d_gallai_sos_and_sdp(vdw_dir)
    print(f"[PASS] 1D Gallai Parity SOS & Cyclic Z_N Max-Cut SDP verified ({g_stats})", flush=True)
    fused_stats = verify_fused_sos_and_3dcube_pullback(vdw_dir, check_drups=False)
    print(f"[PASS] Fused Cepstral SOS & 3D/Rado Pullbacks verified (JSON/witness mode) ({fused_stats})", flush=True)
    o_stats = verify_offdiag_vdw(vdw_dir, check_drups=False)
    print(f"[PASS] Off-Diagonal VdW witnesses & exact bounds verified (JSON/witness mode) ({o_stats})", flush=True)
    dt = round(time.perf_counter() - t0, 2)
    print(f"\nADDITIVE JSON CERTIFICATES VERIFIED IN {dt:.2f}s (STDLIB ONLY).", flush=True)
    return {"potts_rado": p_stats, "gallai_1d": g_stats, "fused_sos_pullbacks": fused_stats, "offdiag_vdw": o_stats, "elapsed_s": dt}


def write_manifest(cert_root: Path) -> Path:
    man_path = cert_root / "manifest.json"
    entries = {}
    for p in sorted(cert_root.rglob("*"), key=lambda q: q.relative_to(cert_root).as_posix()):
        if not p.is_file() or p.resolve() == man_path.resolve():
            continue
        rel = p.relative_to(cert_root).as_posix()
        data = p.read_bytes()
        entries[rel] = {
            "bytes": len(data),
            "sha256": hashlib.sha256(data).hexdigest(),
        }
    out = {
        "schema": "ramsey-vdw-upper-bounds/certificates-manifest/v1",
        "files": entries,
    }
    man_path.write_bytes((json.dumps(out, indent=2) + "\n").encode("utf-8"))
    print(f"Wrote {man_path} ({len(entries)} files).", flush=True)
    return man_path


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--root", type=Path, default=ROOT_DEFAULT)
    ap.add_argument("--write-manifest", action="store_true")
    ap.add_argument("--ramsey-only", action="store_true")
    ap.add_argument("--additive-json-only", action="store_true")
    args = ap.parse_args()
    if args.ramsey_only:
        verify_ramsey_only(args.root)
        return 0
    if args.additive_json_only:
        verify_additive_json_only(args.root)
        return 0
    if args.write_manifest:
        write_manifest(args.root / "certificates")
    verify_all(args.root)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
