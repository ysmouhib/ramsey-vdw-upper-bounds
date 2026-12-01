#!/usr/bin/env python3
"""
verify_all_upper_bounds.py --
  Standalone ZERO-SHARED-CODE pure-Python-stdlib verifier for EVERY certificate in
  ramsey-vdw-upper-bounds/certificates/.

  Imports ONLY Python standard library modules (`argparse`, `fractions`, `hashlib`,
  `itertools`, `json`, `math`, `pathlib`, `sys`, `time`):
    * ZERO imports from `src/`
    * ZERO `numpy`
    * ZERO `pysat` / SAT solver binaries

  Verifies from scratch:
    1. `certificates/manifest.json`: SHA-256 & byte sizes of every certificate file.
    2. `CERT_RAMSEY_TRACK_A.json`, `CERT_RAMSEY_TRACK_B.json`, `CERT_RAMSEY_2COLOR_EXCESS.json`:
       Exact int/Fraction Farkas dual checks across 100% of symmetry-reduced degree tuples
       and triangle orbits, recursive Level-2 sub-LP Farkas reconstruction, sensitivity_r3333_le_60,
       Angeltveit-McKay R(5,5) excess identity, and R(5,7) <= 137 Farkas certificate.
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


def _get_groups(ks: tuple[int, ...]) -> list[list[int]]:
    by_k: dict[int, list[int]] = {}
    for i, k in enumerate(ks):
        by_k.setdefault(k, []).append(i)
    return [by_k[k] for k in sorted(by_k)]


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
) -> None:
    r = len(ks)
    caps = tuple(
        _lookup_ub(tuple(ks[i] - (1 if i == a else 0) for i in range(r)), table) - 1
        for a in range(r)
    )
    if sum(caps) < n - 1:
        assert fcert.get("method") == "trivial"
        return

    groups = _get_groups(ks)
    tups = _gen_sym_tuples(n, caps, groups)
    if not tups:
        assert fcert.get("method") == "trivial"
        return

    assert fcert.get("method") != "trivial", f"Unexpected trivial marker for non-empty {ks} n={n}"
    perms = _get_group_perms(groups, r)
    P = len(perms)

    tris = [
        (a, b, c)
        for a in range(r)
        for b in range(a, r)
        for c in range(b, r)
        if not (a == b == c and ks[a] == 3)
    ]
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
    assert fcert["nt_checked"] == nt, f"nt mismatch for {ks} n={n}: {fcert['nt_checked']} != {nt}"
    assert fcert["ntr_checked"] == ntr

    sum_d = [[0] * r for _ in range(nt)]
    sum_dd1 = [[0] * r for _ in range(nt)]
    sum_dab = [[[0] * r for _ in range(r)] for _ in range(nt)]
    for j, tp in enumerate(tups):
        sd_j = sum_d[j]
        sdd_j = sum_dd1[j]
        sdab_j = sum_dab[j]
        for p in perms:
            perm_tp = [tp[p[idx]] for idx in range(r)]
            for a in range(r):
                val = perm_tp[a]
                sd_j[a] += val
                sdd_j[a] += val * (val - 1)
                for b in range(a + 1, r):
                    sdab_j[a][b] += val * perm_tp[b]

    eq_tup_rows: list[list[int]] = []
    eq_tri_rows: list[list[int]] = []
    eq_rhs: list[int] = []
    seen_eq: set[tuple] = set()

    eq_tup_rows.append([1] * nt)
    eq_tri_rows.append([0] * ntr)
    eq_rhs.append(1)

    eq_tup_rows.append([0] * nt)
    eq_tri_rows.append([6 * sz for sz in orb_sizes])
    eq_rhs.append((n - 1) * (n - 2))

    for a in range(r):
        t_row = [0] * ntr
        for b in range(r):
            key = tuple(sorted((a, a, b)))
            if key in tri_orb:
                t_row[tri_orb[key]] -= 2 * P * (3 if b == a else 1)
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
                    t_row[tri_orb[key]] -= P * (2 if (c == a or c == b) else 1)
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
                lb_vec[m] = lb
                ub_vec[m] = ub
            neg_acc_u = [0] * nt
            acc_l = [0] * nt
            for j, tp in enumerate(tups):
                su = 0
                sl = 0
                for p in perms:
                    mc = tp[p[a]]
                    su += ub_vec[mc]
                    sl += lb_vec[mc]
                neg_acc_u[j] = -su
                acc_l[j] = sl
            tr_u = [0] * ntr
            tr_u[tri_orb[key]] = P * mult
            tr_l = [0] * ntr
            tr_l[tri_orb[key]] = -P * mult
            _add_ub(neg_acc_u, tr_u, 0)
            _add_ub(acc_l, tr_l, 0)

    if sub_edge_bounds is not None:
        for (_tag, a, b1, b2, m_dict) in sub_edge_bounds.get("__pairs__", []):
            key1 = tuple(sorted((a, a, b1)))
            key2 = tuple(sorted((a, a, b2)))
            if key1 not in tri_orb or key2 not in tri_orb:
                continue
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
                for p in perms:
                    mc = tp[p[a]]
                    su += ub_vec[mc]
                    sl += lb_vec[mc]
                neg_acc_u[j] = -su
                acc_l[j] = sl
            tr_u = [0] * ntr
            tr_u[tri_orb[key1]] += P * m1
            tr_u[tri_orb[key2]] += P * m2
            tr_l = [0] * ntr
            tr_l[tri_orb[key1]] -= P * m1
            tr_l[tri_orb[key2]] -= P * m2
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
            ub_rhs.append(sgn * P * rhs_two_e)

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
                    bt = sc["bound_type"]
                    bval = int(sc["bound_val"])
                    if bt == "infeasible_order":
                        _verify_cherry_farkas_cert(sk, m_val, t_cur, sc["farkas"])
                    elif bt == "lower":
                        assert int(sc["cut_rhs_two_e"]) == 2 * (bval - 1)
                        _verify_cherry_farkas_cert(
                            sk, m_val, t_cur, sc["farkas"],
                            extra_ub_constraints=[{"colors": cols, "sign": +1, "rhs_two_e": 2 * (bval - 1)}],
                        )
                    elif bt == "upper":
                        assert int(sc["cut_rhs_two_e"]) == 2 * (bval + 1)
                        _verify_cherry_farkas_cert(
                            sk, m_val, t_cur, sc["farkas"],
                            extra_ub_constraints=[{"colors": cols, "sign": -1, "rhs_two_e": 2 * (bval + 1)}],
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
    return {"track_a_lp": n_a, "track_b_lp": n_b, "sens_60_lp": n_sens, "two_col_r57": 137, "two_col_r67": 288}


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


def verify_twosided_potts_and_rado(vdw_dir: Path) -> dict:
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
        assert sum(item["a"]) == int(item["c"])
        assert int(item["restricted_step_rado_ub"]) == max(item["weights"]) * int(item["hj_sym_4_2"]) + 1
        wit_r = item["sharp_witness_coloring"]
        assert len(wit_r) == int(item["sharp_witness_N"]) == int(item["unconstrained_distinct_rado_exact"]) - 1
        assert not _has_mono_distinct_sol(wit_r, [int(x) for x in item["a"]], int(item["c"]))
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


def verify_offdiag_vdw(vdw_dir: Path) -> dict[str, int]:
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
            cls: list[list[int]] = [[-x, -(N + x)] for x in range(1, N + 1)]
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
    return {"sat_witnesses": n_sat, "drup_proofs": n_drup, "collision_deficits": len(data.get("collision_deficits", []))}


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

    f_cnt = verify_flag_blowup_sdp(ramsey_dir)
    print(f"[PASS] Blow-up Flag Algebra zero-float SDP verified ({f_cnt} targets)", flush=True)

    p_stats = verify_twosided_potts_and_rado(vdw_dir)
    print(f"[PASS] Two-Sided Potts RUP/SOS/finite-N* & Rado verified ({p_stats})", flush=True)

    g_stats = verify_1d_gallai_sos_and_sdp(vdw_dir)
    print(f"[PASS] 1D Gallai Parity SOS & Cyclic Z_N Max-Cut SDP verified ({g_stats})", flush=True)

    o_stats = verify_offdiag_vdw(vdw_dir)
    print(f"[PASS] Off-Diagonal VdW witnesses & DRUP proofs verified ({o_stats})", flush=True)

    dt = round(time.perf_counter() - t0, 2)
    print(f"\nALL CERTIFICATES VERIFIED CLEANLY IN {dt:.2f}s (ZERO SHARED CODE, STDLIB ONLY).", flush=True)
    return {
        "manifest_files": n_man,
        "ramsey": r_stats,
        "flag_sdp_targets": f_cnt,
        "potts_rado": p_stats,
        "gallai_1d": g_stats,
        "offdiag_vdw": o_stats,
        "elapsed_s": dt,
    }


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
    args = ap.parse_args()
    if args.write_manifest:
        write_manifest(args.root / "certificates")
    verify_all(args.root)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
