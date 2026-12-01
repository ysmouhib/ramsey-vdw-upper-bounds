#!/usr/bin/env python3
"""
flag_blowup_sdp.py --
  Zero-float Lidicky-Pfender (arXiv:1704.03592) Blow-Up Flag Algebra SDP solver & certifier.
  For any Ramsey target (H_1, ..., H_k):
    - Enumerates all valid (H_1,...,H_k)-free blow-up flags F_l of order l
      (equivalence classes of color 0; reduced graph on parts avoids H_c in color c),
    - Builds exact integer-numerator type-averaged product matrices P^sigma(F_i) / denom_sigma
      for small rooted types sigma of order s with 2*m - s = l,
    - Solves the cutting-plane Dual Flag Algebra SDP via eigendecomposition cuts in pure NumPy LP,
    - Recovers primal PSD matrices Q_sigma = L_int @ L_int^T / 2^(2*L_bits) (exact Gram matrix =>
      unconditionally PSD!) and verifies in exact Fraction arithmetic:
        d_0(F_i) - sum_sigma tr(Q_sigma * P^sigma(F_i)) >= alpha_cert  for ALL F_i in F_l,
      implying R(H_1, ..., H_k) <= floor(1 / alpha_cert) + 1 (since n > 1/alpha_cert).

Output:
  certificates/ramsey/CERT_FLAG_BLOWUP_SDP.json
"""
from __future__ import annotations

import itertools
import json
import math
import sys
import time
from fractions import Fraction
from pathlib import Path
import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
from core_exact import solve_lp_numpy

ROOT = Path(__file__).resolve().parent.parent
CERT_DIR = ROOT / "certificates" / "ramsey"
CERT_DIR.mkdir(parents=True, exist_ok=True)


def set_partitions(n: int) -> list[list[list[int]]]:
    """Generate all set partitions of {0, ..., n-1}."""
    if n == 0:
        return [[]]
    first = n - 1
    out = []
    for part in set_partitions(n - 1):
        for i in range(len(part)):
            new_p = [g[:] for g in part]
            new_p[i].append(first)
            out.append(new_p)
        out.append(part + [[first]])
    return out


def has_subgraph(adj: list[list[int]], color: int, graph_name: str) -> bool:
    """Exact check whether vertices of reduced graph `adj` contain `graph_name` in `color`."""
    p = len(adj)
    if graph_name == "K3":
        if p < 3:
            return False
        for a in range(p):
            for b in range(a + 1, p):
                if adj[a][b] != color:
                    continue
                for c in range(b + 1, p):
                    if adj[a][c] == color and adj[b][c] == color:
                        return True
        return False
    if graph_name == "C4":
        if p < 4:
            return False
        for a, b, c, d in itertools.combinations(range(p), 4):
            # Any 4-cycle among {a,b,c,d}: 3 possible cyclic orders (a-b-c-d, a-b-d-c, a-c-b-d)
            if (adj[a][b] == color and adj[b][c] == color and adj[c][d] == color and adj[d][a] == color):
                return True
            if (adj[a][b] == color and adj[b][d] == color and adj[d][c] == color and adj[c][a] == color):
                return True
            if (adj[a][c] == color and adj[c][b] == color and adj[b][d] == color and adj[d][a] == color):
                return True
        return False
    if graph_name == "K4-":
        if p < 4:
            return False
        for sub in itertools.combinations(range(p), 4):
            cnt = 0
            for i in range(4):
                for j in range(i + 1, 4):
                    if adj[sub[i]][sub[j]] == color:
                        cnt += 1
            if cnt >= 5:
                return True
        return False
    if graph_name == "K4":
        if p < 4:
            return False
        for a, b, c, d in itertools.combinations(range(p), 4):
            if (
                adj[a][b] == color and adj[a][c] == color and adj[a][d] == color
                and adj[b][c] == color and adj[b][d] == color and adj[c][d] == color
            ):
                return True
        return False
    raise ValueError(f"Unknown subgraph: {graph_name}")


def canon_graph_tuple(adj: list[list[int]], perms: list[tuple[int, ...]], fixed_s: int = 0) -> tuple[int, ...]:
    """Canonical upper-triangle edge tuple under vertex permutations fixing [0..fixed_s-1]."""
    n = len(adj)
    best = None
    for perm in perms:
        cur = []
        for i in range(n):
            pi = perm[i]
            row = adj[pi]
            for j in range(i + 1, n):
                cur.append(row[perm[j]])
        t = tuple(cur)
        if best is None or t < best:
            best = t
    return best


def generate_valid_blowup_flags(l: int, targets: list[str], color_sym: bool = False) -> list[list[list[int]]]:
    """Generate all isomorphism classes of (H_1..H_k)-free blow-up flags on l vertices."""
    k = len(targets)
    parts_list = set_partitions(l)
    perms_l = list(itertools.permutations(range(l)))
    color_perms = list(itertools.permutations(range(1, k + 1))) if (color_sym and len(set(targets)) == 1) else [tuple(range(1, k + 1))]

    seen: set[tuple[int, ...]] = set()
    flags: list[list[list[int]]] = []

    for parts in parts_list:
        p = len(parts)
        n_pairs = p * (p - 1) // 2
        if n_pairs == 0:
            adj_full = [[0] * l for _ in range(l)]
            key = canon_graph_tuple(adj_full, perms_l)
            if key not in seen:
                seen.add(key)
                flags.append(adj_full)
            continue

        pair_list = [(i, j) for i in range(p) for j in range(i + 1, p)]
        for cols in itertools.product(range(1, k + 1), repeat=n_pairs):
            adj_red = [[0] * p for _ in range(p)]
            for (u, v), c in zip(pair_list, cols):
                adj_red[u][v] = c
                adj_red[v][u] = c
            bad = False
            for c_idx, gname in enumerate(targets, start=1):
                if has_subgraph(adj_red, c_idx, gname):
                    bad = True
                    break
            if bad:
                continue

            # Expand to l-vertex blowup matrix
            v_to_part = [0] * l
            for pi, grp in enumerate(parts):
                for v in grp:
                    v_to_part[v] = pi
            adj_full = [[0] * l for _ in range(l)]
            for a in range(l):
                pa = v_to_part[a]
                for b in range(a + 1, l):
                    pb = v_to_part[b]
                    col = 0 if pa == pb else adj_red[pa][pb]
                    adj_full[a][b] = col
                    adj_full[b][a] = col

            # Canonicalize (optionally also across color_perms if all targets equal)
            best = None
            for cp in color_perms:
                cmap = [0] + list(cp)
                adj_c = [[cmap[adj_full[i][j]] for j in range(l)] for i in range(l)]
                ck = canon_graph_tuple(adj_c, perms_l)
                if best is None or ck < best:
                    best = ck
            if best not in seen:
                seen.add(best)
                # Rebuild adj from best key for deterministic canonical ordering
                adj_can = [[0] * l for _ in range(l)]
                pos = 0
                for i in range(l):
                    for j in range(i + 1, l):
                        adj_can[i][j] = best[pos]
                        adj_can[j][i] = best[pos]
                        pos += 1
                flags.append(adj_can)

    return flags


def solve_blowup_flag_sdp(
    name: str,
    targets: list[str],
    l: int,
    type_sizes: list[int],
    L_bits: int = 24,
    max_cuts: int = 55,
    color_sym: bool = False,
) -> dict:
    t0 = time.perf_counter()
    k = len(targets)
    flags = generate_valid_blowup_flags(l, targets, color_sym=color_sym)
    N = len(flags)
    comb_l2 = l * (l - 1) // 2

    # Compute exact color-0 density d0_num[i] / comb_l2 for each flag F_i
    d0_num = [
        sum(1 for a in range(l) for b in range(a + 1, l) if F[a][b] == 0)
        for F in flags
    ]
    d0_f = np.array([num / float(comb_l2) for num in d0_num], dtype=np.float64)

    # Extract rooted types sigma of size s in type_sizes such that 2*m - s = l
    types_data = []
    for s in type_sizes:
        assert (l + s) % 2 == 0, f"l={l}, s={s} must have same parity"
        m = (l + s) // 2
        perms_m_root = [tuple(range(s)) + rest for rest in itertools.permutations(range(s, m))]
        perms_s = list(itertools.permutations(range(s)))

        # Discover all realized s-types and their rooted m-extensions inside valid flags
        type_map: dict[tuple[int, ...], int] = {}
        type_ext_map: dict[int, dict[tuple[int, ...], int]] = {}
        type_ext_adjs: dict[int, list[list[list[int]]]] = {}

        denom = math.perm(l, s) * math.comb(l - s, m - s)

        # Pass 1: enumerate all (sigma, rooted m-flag) realized in F_l
        for F in flags:
            for theta in itertools.permutations(range(l), s):
                # Canonicalize sigma? Actually in Flag Algebra, a type sigma has fixed vertex labels 0..s-1!
                sig_adj = [[F[theta[a]][theta[b]] for b in range(s)] for a in range(s)]
                # Key sigma strictly by upper triangle (fixed vertex ordering)
                sig_key = tuple(sig_adj[a][b] for a in range(s) for b in range(a + 1, s))
                # Wait: vertex-isomorphic sigmas yield equivalent algebras; use canonical sigma under S_s or raw!
                # Even cleaner: canonicalize sigma under S_s? No, fixed label theta iterates over all orderings anyway!
                # Wait: grouping symmetric sigmas (only keep canonical ordered sigma with s<=2: for s=1 empty; for s=2 fixed pair (0,1) IS symmetric!) reduces #types!
                if sig_key not in type_map:
                    tid = len(type_map)
                    type_map[sig_key] = tid
                    type_ext_map[tid] = {}
                    type_ext_adjs[tid] = []
                tid = type_map[sig_key]
                rem = [v for v in range(l) if v not in theta]
                for S1 in itertools.combinations(rem, m - s):
                    verts1 = list(theta) + list(S1)
                    adj1 = [[F[verts1[a]][verts1[b]] for b in range(m)] for a in range(m)]
                    ck1 = canon_graph_tuple(adj1, perms_m_root, fixed_s=s)
                    if ck1 not in type_ext_map[tid]:
                        type_ext_map[tid][ck1] = len(type_ext_adjs[tid])
                        type_ext_adjs[tid].append(adj1)

        # Pass 2: build exact integer numerator matrices P_num[tid][flag_idx] (p x p symmetric!)
        for sig_key, tid in sorted(type_map.items(), key=lambda kv: kv[1]):
            p = len(type_ext_adjs[tid])
            if p <= 1:
                continue
            mats = [np.zeros((p, p), dtype=np.int64) for _ in range(N)]
            for fi, F in enumerate(flags):
                mat = mats[fi]
                for theta in itertools.permutations(range(l), s):
                    sk = tuple(F[theta[a]][theta[b]] for a in range(s) for b in range(a + 1, s))
                    if sk != sig_key:
                        continue
                    theta_set = set(theta)
                    rem = [v for v in range(l) if v not in theta_set]
                    for S1 in itertools.combinations(rem, m - s):
                        S1_set = set(S1)
                        S2 = [v for v in rem if v not in S1_set]
                        v1 = list(theta) + list(S1)
                        v2 = list(theta) + list(S2)
                        adj1 = [[F[v1[a]][v1[b]] for b in range(m)] for a in range(m)]
                        adj2 = [[F[v2[a]][v2[b]] for b in range(m)] for a in range(m)]
                        i1 = type_ext_map[tid][canon_graph_tuple(adj1, perms_m_root, fixed_s=s)]
                        i2 = type_ext_map[tid][canon_graph_tuple(adj2, perms_m_root, fixed_s=s)]
                        mat[i1, i2] += 1
                        mat[i2, i1] += 1
                # Notice each pair was added twice -> divide by 2!
                mat //= 2
            types_data.append({
                "s": s,
                "m": m,
                "sig_key": list(sig_key),
                "p": p,
                "denom": denom,
                "mats_int": mats,
                "mats_f": np.array([mt / float(denom) for mt in mats], dtype=np.float64),  # (N, p, p)
            })

    # Solver 1: Fast bounded cutting-plane LP (max_cuts=18, max_iter=1800) for sharp exact bounds;
    # Solver 2: Primal-Dual PSD Saddle-Point (tr <= 80.0, 3500 iters) if LP terminates early or fails.
    def _eval_alpha(Qs_try):
        mv = 1e9
        for fi in range(N):
            val = d0_f[fi] - sum(float(np.sum(Qs_try[ti] * types_data[ti]["mats_f"][fi])) for ti in range(len(types_data)))
            if val < mv:
                mv = val
        return mv

    Q_lp = None
    alpha_lp = -1e9
    A_eq = np.ones((1, N), dtype=np.float64)
    b_eq = np.array([1.0], dtype=np.float64)
    cuts = []
    for ti, td in enumerate(types_data):
        p = td["p"]
        for i in range(p):
            u = np.zeros(p, dtype=np.float64); u[i] = 1.0
            cuts.append((ti, u))
        cuts.append((ti, np.ones(p, dtype=np.float64) / math.sqrt(p)))
    last_y = None
    lp_ok = True
    if N <= 20:
        for rnd in range(18):
            rows = []
            for ti, u in cuts:
                mf = types_data[ti]["mats_f"]
                rows.append(-np.einsum("a,nab,b->n", u, mf, u))
            A_ub = np.vstack(rows)
            b_ub = np.full(len(rows), 1e-11, dtype=np.float64)
            res = solve_lp_numpy(d0_f, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, max_iter=1800, tol=1e-8)
            if not res.success:
                lp_ok = False
                break
            x_lp = np.maximum(0.0, res.x)
            x_lp /= np.sum(x_lp)
            last_y = res.y_std
            added = 0
            for ti, td in enumerate(types_data):
                M_x = np.tensordot(x_lp, td["mats_f"], axes=(0, 0))
                M_x = 0.5 * (M_x + M_x.T)
                evals, evecs = np.linalg.eigh(M_x)
                for j in range(len(evals)):
                    if evals[j] < -1e-7:
                        cuts.append((ti, evecs[:, j].copy()))
                        added += 1
            if added == 0:
                break
    if last_y is not None and len(last_y) >= len(cuts):
        m_ub = len(cuts)
        y_raw = last_y[:m_ub]
        for sgn in (-1.0, +1.0):
            lam = np.maximum(0.0, sgn * y_raw)
            Qs_try = [np.zeros((td["p"], td["p"]), dtype=np.float64) for td in types_data]
            for idx_c, (ti, u) in enumerate(cuts):
                if lam[idx_c] > 0.0:
                    Qs_try[ti] += lam[idx_c] * np.outer(u, u)
            av = _eval_alpha(Qs_try)
            if av > alpha_lp:
                alpha_lp = av
                Q_lp = Qs_try

    # Saddle-point solver with tr_max = 80.0 and proper M-norm step scaling
    Qs = [np.zeros((td["p"], td["p"]), dtype=np.float64) for td in types_data]
    Q_sum = [np.zeros((td["p"], td["p"]), dtype=np.float64) for td in types_data]
    x = np.full(N, 1.0 / N, dtype=np.float64)
    M_scale = max(1e-9, max(float(np.max(np.abs(td["mats_f"]))) for td in types_data) if types_data else 1.0)
    n_iters = 3500
    avg_start = 1200
    avg_cnt = 0
    for it in range(1, n_iters + 1):
        inv_s = 1.0 / math.sqrt(it)
        v = d0_f.copy()
        for ti, td in enumerate(types_data):
            v -= np.tensordot(td["mats_f"], Qs[ti], axes=((1, 2), (0, 1)))
        v_span = max(1e-9, float(np.max(v) - np.min(v)))
        eta_x = 4.0 * inv_s / v_span
        x = x * np.exp(-np.minimum(50.0, eta_x * (v - np.min(v))))
        x /= np.sum(x)
        eta_Q = 0.8 * inv_s
        for ti, td in enumerate(types_data):
            G_t = np.tensordot(x, td["mats_f"], axes=(0, 0))
            S_t = 0.5 * ((Qs[ti] - eta_Q * G_t) + (Qs[ti] - eta_Q * G_t).T)
            evals, evecs = np.linalg.eigh(S_t)
            lam_p = np.maximum(0.0, evals)
            tr_lam = float(np.sum(lam_p))
            if tr_lam > 12.0:
                lam_p *= 12.0 / tr_lam
            Qs[ti] = (evecs * lam_p[None, :]) @ evecs.T
        if it > avg_start:
            for ti in range(len(types_data)):
                Q_sum[ti] += Qs[ti]
            avg_cnt += 1
    Q_sad = [Q_sum[ti] / float(avg_cnt) for ti in range(len(types_data))]
    alpha_sad = _eval_alpha(Q_sad)

    Q_mats_float = Q_lp if (Q_lp is not None and alpha_lp >= alpha_sad) else Q_sad

    # Factor each Q_t = L_int @ L_int^T / (scale_int^2) -> unconditionally PSD in exact integer arithmetic!
    scale_int = 1 << L_bits
    scale_sq = Fraction(scale_int * scale_int)
    q_certs = []
    for ti, td in enumerate(types_data):
        Qt = 0.5 * (Q_mats_float[ti] + Q_mats_float[ti].T)
        evals, evecs = np.linalg.eigh(Qt)
        keep = evals > 1e-12
        if not np.any(keep):
            L_int = [[0] for _ in range(td["p"])]
        else:
            L_f = evecs[:, keep] * np.sqrt(evals[keep])[None, :]
            L_int = [[int(round(float(L_f[r_i, c_j]) * scale_int)) for c_j in range(L_f.shape[1])] for r_i in range(td["p"])]
        # Exact Q_int = L_int @ L_int^T (integer p x p!)
        p = td["p"]
        ncols = len(L_int[0])
        Q_int = [
            [sum(L_int[a][k_i] * L_int[b][k_i] for k_i in range(ncols)) for b in range(p)]
            for a in range(p)
        ]
        q_certs.append({
            "s": td["s"],
            "m": td["m"],
            "sig_key": td["sig_key"],
            "p": p,
            "denom": td["denom"],
            "L_bits": L_bits,
            "L_int": [[str(v) for v in row] for row in L_int],
            "Q_int": Q_int,
        })

    # Exact Fraction evaluation across ALL valid F_i in F_l!
    alpha_exact = None
    for fi in range(N):
        lhs = Fraction(d0_num[fi], comb_l2)
        for ti, qc in enumerate(q_certs):
            Q_int = qc["Q_int"]
            P_num = types_data[ti]["mats_int"][fi]
            p = qc["p"]
            tr_int = sum(int(Q_int[a][b]) * int(P_num[a, b]) for a in range(p) for b in range(p))
            lhs -= Fraction(tr_int, int(scale_sq) * qc["denom"])
        if alpha_exact is None or lhs < alpha_exact:
            alpha_exact = lhs

    ramsey_ub = (int(1 // alpha_exact) + 1) if (alpha_exact is not None and alpha_exact > 0) else None
    dt = time.perf_counter() - t0
    print(
        f"  {name:24s} (l={l}, N_flags={N:3d}, types={len(q_certs)}): "
        f"alpha_exact={float(alpha_exact):.6f} ({alpha_exact}) => R <= {ramsey_ub} [{dt:.2f}s]",
        flush=True,
    )

    return {
        "name": name,
        "targets": targets,
        "l": l,
        "color_sym": color_sym,
        "num_flags": N,
        "alpha_cert_num": str(alpha_exact.numerator),
        "alpha_cert_den": str(alpha_exact.denominator),
        "alpha_cert_float": float(alpha_exact),
        "ramsey_ub": ramsey_ub,
        "L_bits": L_bits,
        "type_certs": [
            {k: v for k, v in qc.items() if k != "Q_int"}
            for qc in q_certs
        ],
    }


def main():
    print("=== LIDICKY-PFENDER BLOW-UP FLAG ALGEBRA ZERO-FLOAT SDP ===", flush=True)
    results = []
    configs = [
        ("R(K3, K3)", ["K3", "K3"], 4, [2], False),
        ("R(K3, K3) l=5", ["K3", "K3"], 5, [1], False),
        ("R(C4, C4)", ["C4", "C4"], 4, [2], False),
        ("R(C4, C4) l=5", ["C4", "C4"], 5, [1], False),
        ("R(K3, C4)", ["K3", "C4"], 4, [2], False),
        ("R(K3, C4) l=5", ["K3", "C4"], 5, [1], False),
        ("R(K3, K4)", ["K3", "K4"], 4, [2], False),
        ("R(K3, K4) l=5", ["K3", "K4"], 5, [1], False),
        ("R(K4-, K4-)", ["K4-", "K4-"], 4, [2], False),
        ("R(K4-, K4-, K4-)", ["K4-", "K4-", "K4-"], 4, [2], False),
    ]
    for name, targets, l, tsizes, csym in configs:
        res = solve_blowup_flag_sdp(name, targets, l, tsizes, L_bits=24, color_sym=csym)
        results.append(res)

    out = {
        "method": "Lidicky-Pfender (arXiv:1704.03592) blow-up Flag Algebra SDP with exact L_int*L_int^T certificates",
        "results": results,
    }
    with open(CERT_DIR / "CERT_FLAG_BLOWUP_SDP.json", "w", encoding="utf-8", newline="\n") as f:
        json.dump(out, f, indent=2)
    print(f"Saved {CERT_DIR / 'CERT_FLAG_BLOWUP_SDP.json'} cleanly.", flush=True)


if __name__ == "__main__":
    main()
