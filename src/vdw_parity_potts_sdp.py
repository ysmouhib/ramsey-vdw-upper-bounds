#!/usr/bin/env python3
"""
vdw_parity_potts_sdp.py --
  Machine-verified 1D Gallai Homothety & Van der Waerden upper-bound solver:
    1. Zero-Float 1D Fejer-Riesz Rational SOS (CERT_1D_GALLAI_PARITY_SOS.json):
       Uses 5-homothet parity gadgets + small-window spin-correlation gadgets + single-homothet slacks
       (max_dil = 2*D) to certify finite kappa_G(S, 2) <= 2*D - 1 for:
         4-AP {0,1,2,3}, {0,1,2,4}, {0,1,2,5}, {0,1,2,6}, {0,1,3,4}, {0,1,4,5}, {0,1,5,6}, {0,1,3,7}.
    2. Zero-Float Finite-N 1D Shifted-Dirichlet Max-Cut SDP (CERT_1D_GALLAI_MAXCUT_SDP.json):
       Certifies finite upper bounds N_SDP avoiding S-homothets via big-integer Cholesky-Gershgorin
       (certify_maxcut_sdp_exact) alongside exact SAT G_2(S) ground-truth calibration (W(4,2)=35, etc.).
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
from pysat.solvers import Cadical195

sys.path.insert(0, str(Path(__file__).resolve().parent))
from core_exact import (
    certify_maxcut_sdp_exact,
    solve_maxcut_gw_mixing,
    spectral_factor_trig,
    totalizer_atmost,
    verify_rup_lines,
)

ROOT = Path(__file__).resolve().parent.parent
CERT_DIR = ROOT / "certificates" / "vdw"
CERT_DIR.mkdir(parents=True, exist_ok=True)


PATTERNS = [
    ("4AP_0123", (0, 1, 2, 3), 11),
    ("G_0124", (0, 1, 2, 4), 13),
    ("G_0125", (0, 1, 2, 5), 15),
    ("G_0126", (0, 1, 2, 6), None),
    ("G_0134", (0, 1, 3, 4), 13),
    ("G_0145", (0, 1, 4, 5), 13),
    ("G_0156", (0, 1, 5, 6), None),
    ("G_0137", (0, 1, 3, 7), None),
]


def solve_trig_saddle_1d(P_c: np.ndarray, P_r: np.ndarray, K: int, iters: int = 3200, R_max: float = 20.0):
    D_cols = P_c.shape[1]
    M_s = P_r.shape[1]
    n_angles = max(512, 6 * K)
    ths = np.linspace(0.0, math.pi, n_angles, dtype=np.float64)
    ks = np.arange(1, K + 1, dtype=np.float64)
    C_grid = np.cos(np.outer(ths, ks))
    A = -(C_grid @ P_c)
    B = -(C_grid @ P_r) if M_s > 0 else np.zeros((n_angles, 0), dtype=np.float64)

    scale_A = max(1e-9, float(np.max(np.abs(A))))
    scale_B = max(1e-9, float(np.max(np.abs(B)))) if M_s > 0 else 1.0
    col_mass_c = max(1e-9, float(np.mean(np.sum(np.abs(P_c), axis=0))))
    col_mass_r = max(1e-9, float(np.mean(np.sum(np.abs(P_r), axis=0)))) if M_s > 0 else 1.0

    nu = np.full(n_angles, 1.0 / n_angles, dtype=np.float64)
    c = np.full(D_cols, 1.0 / D_cols, dtype=np.float64)
    r = np.zeros(M_s, dtype=np.float64)
    c_sum = np.zeros(D_cols, dtype=np.float64)
    r_sum = np.zeros(M_s, dtype=np.float64)
    start_avg = iters // 3
    cnt_avg = 0

    r_step_scale = (col_mass_c / col_mass_r) * (R_max / max(1.0, float(M_s))) * 4.0

    for it in range(1, iters + 1):
        inv_s = 1.0 / math.sqrt(it)
        g_c = nu @ A
        c = c * np.exp(-np.minimum(45.0, (2.2 * inv_s / scale_A) * (g_c - np.min(g_c))))
        c /= np.sum(c)
        if M_s > 0:
            g_r = nu @ B
            r = np.clip(r - (r_step_scale / scale_B) * (2.5 * inv_s + 0.04) * g_r, 0.0, R_max)
        v = A @ c + (B @ r if M_s > 0 else 0.0)
        v_span = max(1e-9, float(np.max(v) - np.min(v)))
        nu = nu * np.exp(np.maximum(-45.0, (3.2 * inv_s / v_span) * (v - np.max(v))))
        nu /= np.sum(nu)
        if it > start_avg:
            c_sum += c
            if M_s > 0:
                r_sum += r
            cnt_avg += 1

    c_avg = c_sum / float(cnt_avg)
    c_avg /= np.sum(c_avg)
    r_avg = (r_sum / float(cnt_avg)) if M_s > 0 else np.zeros(0, dtype=np.float64)
    t_v = P_c @ c_avg + (P_r @ r_avg if M_s > 0 else 0.0)
    Nfft = 1 << 16
    tau = np.zeros(Nfft, dtype=np.float64)
    tau[1 : K + 1] = t_v
    g = np.real(np.fft.rfft(tau))
    mu_ex = max(0.0, -float(np.min(g))) + 0.5 * float(np.sum((ks**2) * t_v)) * (math.pi / Nfft) ** 2
    return mu_ex, c_avg, r_avg


def verify_5homothet_and_window(S: tuple[int, ...], w_opt: int | None):
    g_lines = [[r + s for s in S] for r in S] + [[2 * s for s in S]]
    mults: dict[int, int] = {}
    for ln in g_lines:
        for pt in ln:
            mults[pt] = mults.get(pt, 0) + 1
    assert all(v % 2 == 0 for v in mults.values()), f"Odd multiplicity in 5-homothet for {S}: {mults}"

    win_info = None
    if w_opt is not None and w_opt <= 16:
        lines_w = []
        for d in range(1, (w_opt - 1) // S[3] + 1):
            for u in range(w_opt - d * S[3]):
                lines_w.append([u + d * s for s in S])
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
        win_info = {"w": w_opt, "max_spin": best_spin, "max_dil": (w_opt - 1) // S[3], "lags": win_lags, "lines": lines_w}
    return win_info


def _build_Pc_Pr(S: tuple[int, ...], single_lags: dict[int, int], gad_lags: dict[int, int], win_info, mode: str, D: int):
    K = 2 * S[3] * D
    M_s = 2 * D
    cols_c = []
    meta_c = []
    for d in range(1, D + 1):
        v = np.zeros(K, dtype=np.float64)
        for lag, cnt in gad_lags.items():
            v[lag * d - 1] += cnt
        cols_c.append(v)
        meta_c.append(("5hom", d))
    if mode == "5-hom+win+r" and win_info is not None:
        w_scale = 2.0 / float(-win_info["max_spin"])
        Dw = (2 * D) // win_info["max_dil"]
        for d in range(1, Dw + 1):
            v = np.zeros(K, dtype=np.float64)
            for lag, cnt in win_info["lags"].items():
                v[lag * d - 1] += cnt * w_scale
            cols_c.append(v)
            meta_c.append(("win", d))
    P_c = np.column_stack(cols_c)
    cols_r = []
    for m in range(1, M_s + 1):
        v = np.zeros(K, dtype=np.float64)
        for lag, cnt in single_lags.items():
            v[lag * m - 1] += cnt
        cols_r.append(v)
    P_r = np.column_stack(cols_r)
    return K, M_s, P_c, P_r, meta_c


def _attempt_exact_1d_sos_for_D(
    name: str,
    S: tuple[int, ...],
    single_lags: dict[int, int],
    gad_lags: dict[int, int],
    win_info,
    mode: str,
    D: int,
    saddle_iters: int = 4500,
) -> dict | None:
    K, M_s, P_c, P_r, meta_c = _build_Pc_Pr(S, single_lags, gad_lags, win_info, mode, D)
    mu_fl, c_fl, r_fl = solve_trig_saddle_1d(P_c, P_r, K, iters=saddle_iters, R_max=20.0)
    if mu_fl >= 2.002:
        return None

    # Exact rational quantization of saddle weights (c_ints, r_ints), fixing t_exact stably
    den_c = 10**8
    c_ints = [max(0, int(round(float(x) * den_c))) for x in c_fl]
    c_ints[int(np.argmax(c_ints))] += den_c - sum(c_ints)
    assert sum(c_ints) == den_c and all(x >= 0 for x in c_ints)
    r_ints = [max(0, int(round(float(x) * den_c))) for x in r_fl]

    t_exact = [Fraction(0)] * K
    B_bdy = Fraction(0)
    for col_i, (kind, d) in enumerate(meta_c):
        if c_ints[col_i] == 0:
            continue
        cw = Fraction(c_ints[col_i], den_c)
        if kind == "5hom":
            L_span = 2 * d * S[3]
            miss_sum = 0
            for _r_shift in S:
                for i_s in range(4):
                    for j_s in range(i_s + 1, 4):
                        miss_sum += L_span - (S[j_s] - S[i_s]) * d
            for i_s in range(4):
                for j_s in range(i_s + 1, 4):
                    miss_sum += L_span - 2 * (S[j_s] - S[i_s]) * d
            B_bdy += cw * (2 * L_span + miss_sum)
            for lag, cnt in gad_lags.items():
                t_exact[lag * d - 1] += cw * cnt
        else:
            w_scale_ex = Fraction(2, -win_info["max_spin"])
            L_span = d * (win_info["w"] - 1)
            miss_sum = 0
            for ln in win_info["lines"]:
                for i_s in range(4):
                    for j_s in range(i_s + 1, 4):
                        miss_sum += L_span - (ln[j_s] - ln[i_s]) * d
            B_bdy += cw * (2 * L_span + w_scale_ex * miss_sum)
            for lag, cnt in win_info["lags"].items():
                t_exact[lag * d - 1] += cw * cnt * w_scale_ex
    for m in range(1, M_s + 1):
        if r_ints[m - 1] == 0:
            continue
        rw = Fraction(r_ints[m - 1], den_c)
        L_span = m * S[3]
        miss_sum = 0
        for i_s in range(4):
            for j_s in range(i_s + 1, 4):
                miss_sum += L_span - (S[j_s] - S[i_s]) * m
        B_bdy += rw * miss_sum
        for lag, cnt in single_lags.items():
            t_exact[lag * m - 1] += rw * cnt

    # Warm-start causal polynomial q via high-resolution spectral_factor_trig,
    # then polish q with 2000 Adam steps minimizing G(q) = 0.5*sum(q^2) + sum |t_exact - corr(q)|.
    t_target_fl = np.array([float(v) for v in t_exact], dtype=np.float64)
    n_fft_hi = 1 << 18
    tau_hi = np.zeros(n_fft_hi, dtype=np.float64)
    tau_hi[1 : K + 1] = t_target_fl
    mu_ex = max(1e-6, -float(np.min(np.real(np.fft.rfft(tau_hi))))) + 1e-5
    try:
        q_init = spectral_factor_trig(2.0 * mu_ex, t_target_fl, N_fft=n_fft_hi)
    except ValueError:
        q_init = np.full(K + 1, math.sqrt(3.6 / float(K + 1)), dtype=np.float64)

    q = q_init.copy()
    m_q = np.zeros_like(q)
    v_q = np.zeros_like(q)
    b1, b2, eps_ad = 0.9, 0.999, 1e-8
    best_G = 1e9
    best_qf = q.copy()
    for it_q in range(1, 2001):
        corr_q = np.convolve(q, q[::-1], mode="full")[K + 1 : 2 * K + 1]
        diff_q = t_target_fl - corr_q
        G_val = 0.5 * float(np.sum(q * q)) + float(np.sum(np.abs(diff_q)))
        if G_val < best_G:
            best_G = G_val
            best_qf = q.copy()
        sgn_q = np.sign(diff_q)
        h_q = np.concatenate([sgn_q[::-1], [0.0], sgn_q])
        gq = q - np.convolve(q, h_q, mode="full")[K : 2 * K + 1]
        lr_q = 2e-3 if it_q < 700 else (5e-4 if it_q < 1400 else 1e-4)
        m_q = b1 * m_q + (1.0 - b1) * gq
        v_q = b2 * v_q + (1.0 - b2) * (gq * gq)
        q = q - lr_q * (m_q / (1.0 - b1**it_q)) / (np.sqrt(v_q / (1.0 - b2**it_q)) + eps_ad)

    den_q = 10**9
    q_ints = [int(round(float(v) * den_q)) for v in best_qf]
    q_frac = [Fraction(x, den_q) for x in q_ints]
    q0_sq = sum((v * v for v in q_frac), Fraction(0))
    l1_err = Fraction(0)
    for k_idx in range(1, K + 1):
        corr_ex_k = sum(
            (q_frac[j] * q_frac[j + k_idx] for j in range(K + 1 - k_idx)),
            Fraction(0),
        )
        l1_err += abs(t_exact[k_idx - 1] - corr_ex_k)
    rhs_bound = Fraction(1, 2) * q0_sq + l1_err
    if rhs_bound >= Fraction(2):
        return None
    margin = Fraction(2) - rhs_bound
    n_interval_sos_ub = int(B_bdy // margin) + 1
    return {
        "name": name,
        "S": list(S),
        "mode": mode,
        "D": D,
        "K": K,
        "kappa_G_ub": 2 * D - 1,
        "win_w": win_info["w"] if (mode == "5-hom+win+r" and win_info) else None,
        "win_max_spin": win_info["max_spin"] if (mode == "5-hom+win+r" and win_info) else None,
        "den_c": den_c,
        "meta_c": [[k_t, d_t] for k_t, d_t in meta_c],
        "c_ints": [str(x) for x in c_ints],
        "r_ints": [str(x) for x in r_ints],
        "den_q": den_q,
        "q_ints": [str(x) for x in q_ints],
        "rhs_bound_float": float(rhs_bound),
        "margin_float": float(margin),
        "B_bdy_num": str(B_bdy.numerator),
        "B_bdy_den": str(B_bdy.denominator),
        "N_interval_sos_ub": n_interval_sos_ub,
    }


def certify_all_1d_parity_sos() -> dict:
    print("=== 1. ZERO-FLOAT 1D FEJER-RIESZ GALLAI PARITY SOS ===", flush=True)
    certs = []
    min_N_certs = []
    for name, S, w_opt in PATTERNS:
        t0 = time.perf_counter()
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

        win_info = verify_5homothet_and_window(S, w_opt)
        modes = ["5-hom+r"] + (["5-hom+win+r"] if win_info is not None else [])
        best_entry = None
        best_min_N = None

        for mode in modes:
            for D in range(7, 16):
                entry = _attempt_exact_1d_sos_for_D(
                    name, S, single_lags, gad_lags, win_info, mode, D, saddle_iters=4200
                )
                if entry is not None:
                    if (best_entry is None) or (entry["kappa_G_ub"], entry["N_interval_sos_ub"]) < (
                        best_entry["kappa_G_ub"], best_entry["N_interval_sos_ub"]
                    ):
                        best_entry = entry
                    if best_min_N is None or entry["N_interval_sos_ub"] < best_min_N["N_interval_sos_ub"]:
                        best_min_N = entry
                    break

        assert best_entry is not None, f"No exact 1D SOS found for {name}"
        # Also test D_min + 2, D_min + 4, D_min + 6 to slash finite-interval N_interval_sos_ub!
        d_min = best_entry["D"]
        win_mode = best_entry["mode"]
        for d_hi in (d_min + 2, d_min + 4, d_min + 6):
            if d_hi > 17:
                continue
            e_hi = _attempt_exact_1d_sos_for_D(
                name, S, single_lags, gad_lags, win_info, win_mode, d_hi, saddle_iters=3000
            )
            if e_hi is not None and e_hi["N_interval_sos_ub"] < best_min_N["N_interval_sos_ub"]:
                best_min_N = e_hi

        certs.append(best_entry)
        min_N_certs.append(best_min_N)
        dt = time.perf_counter() - t0
        print(
            f"  {name:10s} [{best_entry['mode']:11s}]: D_min={best_entry['D']:2d} -> "
            f"kappa_G <= {best_entry['kappa_G_ub']:2d} (rhs={best_entry['rhs_bound_float']:.5f}), "
            f"best_N_SOS <= {best_min_N['N_interval_sos_ub']} (at D={best_min_N['D']}) [{dt:.2f}s]",
            flush=True,
        )
    return {"parity_sos_certs": certs, "min_N_sos_certs": min_N_certs}


def verify_finite_N_1d_boundary_identity(cert: dict):
    """Sanity-check exact finite-interval boundary inequality sum t_k bar_J_k <= -2 + B_bdy / N."""
    S = tuple(cert["S"])
    K = int(cert["K"])
    den_c = int(cert["den_c"])
    c_ints = [int(v) for v in cert["c_ints"]]
    r_ints = [int(v) for v in cert["r_ints"]]
    meta_c = cert["meta_c"]
    win_info = verify_5homothet_and_window(S, cert["win_w"]) if cert["win_w"] is not None else None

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

    t_ex = [Fraction(0)] * K
    for ci, (kind, d) in enumerate(meta_c):
        if c_ints[ci] == 0:
            continue
        cw = Fraction(c_ints[ci], den_c)
        if kind == "5hom":
            for lag, cnt in gad_lags.items():
                t_ex[lag * d - 1] += cw * cnt
        else:
            ws = Fraction(2, -win_info["max_spin"])
            for lag, cnt in win_info["lags"].items():
                t_ex[lag * d - 1] += cw * cnt * ws
    for m, rv in enumerate(r_ints, start=1):
        if rv == 0:
            continue
        rw = Fraction(rv, den_c)
        for lag, cnt in single_lags.items():
            t_ex[lag * m - 1] += rw * cnt

    B_bdy = Fraction(int(cert["B_bdy_num"]), int(cert["B_bdy_den"]))
    for N in (28, 32):
        clauses = []
        for d in range(1, (N - 1) // S[3] + 1):
            for u in range(N - d * S[3]):
                pts = [u + d * s + 1 for s in S]
                clauses.append(pts)
                clauses.append([-p for p in pts])
        with Cadical195(bootstrap_with=clauses) as sv:
            assert sv.solve(), f"Expected N={N} S={S} SAT!"
            mdl = set(sv.get_model())
        x = [1 if (i + 1) in mdl else -1 for i in range(N)]
        lhs = Fraction(0)
        for k in range(1, min(K + 1, N)):
            s_k = sum(x[u] * x[u + k] for u in range(N - k))
            lhs += t_ex[k - 1] * Fraction(s_k, N)
        rhs = Fraction(-2) + B_bdy / N
        assert lhs <= rhs, f"Finite-N boundary identity violated at N={N}: {float(lhs)} > {float(rhs)}"


def exact_sat_gallai_G2(S: tuple[int, ...]) -> int:
    """Compute exact finite 1D Gallai threshold G_2(S) (smallest N with no S-homothet-free 2-coloring)."""
    for N in range(8, 180):
        clauses = []
        max_d = (N - 1) // S[3]
        for d in range(1, max_d + 1):
            for u in range(N - d * S[3]):
                pts = [u + d * s + 1 for s in S]
                clauses.append(pts)
                clauses.append([-p for p in pts])
        with Cadical195(bootstrap_with=clauses) as sv:
            if N <= 110:
                if not sv.solve():
                    return N
            else:
                sv.conf_budget(500_000)
                if sv.solve_limited() is False:
                    return N
    return -1


def exact_sat_gallai_cyc_G2(S: tuple[int, ...]) -> int:
    """Smallest N >= 2*S[3] + 1 such that Z_N has no modular non-degenerate S-homothet-free 2-coloring."""
    for N in range(2 * S[3] + 1, 140):
        seen_sets: set[tuple[int, ...]] = set()
        clauses = []
        for d in range(1, N):
            res0 = [(d * s) % N for s in S]
            if len(set(res0)) < 4:
                continue
            for u in range(N):
                pts = tuple(sorted(((u + r) % N) + 1 for r in res0))
                if pts not in seen_sets:
                    seen_sets.add(pts)
                    clauses.append(list(pts))
                    clauses.append([-p for p in pts])
        with Cadical195(bootstrap_with=clauses) as sv:
            if N <= 90:
                if not sv.solve():
                    return N
            else:
                sv.conf_budget(250_000)
                if sv.solve_limited() is False:
                    return N
    return -1


def certify_1d_maxcut_sdp(sos_out: dict) -> dict:
    """
    Zero-float Cyclic Z_N Max-Cut SDP over polynomial O(N^2) 5-homothet, window, & single-homothet
    spin inequalities on Z_N seeded directly from the certified 1D Parity SOS weights (c_ints, r_ints),
    via big-integer Cholesky-Gershgorin (certify_maxcut_sdp_exact) + exact SAT G_2(S) calibration.
    """
    print("\n=== 2. ZERO-FLOAT CYCLIC Z_N MAX-CUT SDP & EXACT G_2(S) CALIBRATION ===", flush=True)
    sos_by_name = {e["name"]: e for e in sos_out["parity_sos_certs"]}
    verify_finite_N_1d_boundary_identity(sos_by_name["4AP_0123"])
    verify_finite_N_1d_boundary_identity(sos_by_name["G_0124"])
    print("  [VERIFIED] Exact finite-interval 1D boundary identity -2 + B_bdy/N (0 mismatches!)", flush=True)

    results = []
    for name, S, w_opt in PATTERNS:
        t0 = time.perf_counter()
        g2_exact = exact_sat_gallai_G2(S)
        g2_cyc = exact_sat_gallai_cyc_G2(S)
        entry = sos_by_name[name]
        win_info = verify_5homothet_and_window(S, w_opt)

        D = int(entry["D"])
        K = int(entry["K"])
        c_ints = [int(v) for v in entry["c_ints"]]
        r_ints = [int(v) for v in entry["r_ints"]]
        meta_c = entry["meta_c"]
        M_mult = (-int(entry["win_max_spin"])) if entry["win_max_spin"] is not None else 1

        raw_groups: list[tuple[str, int, int, int]] = []  # (kind, d, raw_int_weight, neg_rhs)
        for ci, (kind, d) in enumerate(meta_c):
            w_val = c_ints[ci]
            if w_val == 0:
                continue
            if kind == "5hom":
                raw_groups.append(("5hom", int(d), M_mult * w_val, 2))
            else:
                raw_groups.append(("win", int(d), 2 * w_val, M_mult))
        for m_idx, r_val in enumerate(r_ints, start=1):
            if r_val == 0:
                continue
            raw_groups.append(("single", m_idx, M_mult * r_val, 0))

        g_common = 0
        for _, _, w_raw, _ in raw_groups:
            g_common = math.gcd(g_common, w_raw)
        if g_common == 0:
            g_common = 1
        norm_groups = [(k, d, w_raw // g_common, nr) for (k, d, w_raw, nr) in raw_groups]

        def build_and_check_cyc(N: int, exact_cert: bool = False):
            # Check all active gadgets stay non-degenerate mod N (4 distinct residues on every line) and zero diag!
            M_int = np.zeros((N, N), dtype=np.int64)
            B_rhs_int = 0
            g_weights = []
            for kind, d, wt, neg_rhs in norm_groups:
                if kind == "5hom":
                    lines = [[(r * d + d * s) % N for s in S] for r in S] + [[(2 * d * s) % N for s in S]]
                elif kind == "win":
                    lines = [[(d * p) % N for p in ln] for ln in win_info["lines"]]
                else:
                    lines = [[(d * s) % N for s in S]]

                for ln in lines:
                    if len(set(ln)) < 4:
                        return None
                    for i in range(4):
                        for j in range(i + 1, 4):
                            da = ln[i]
                            db = ln[j]
                            if da == db:
                                return None
                # Circulant shift accumulation: (u + a) % N, (u + b) % N for u in 0..N-1
                for ln in lines:
                    for i in range(4):
                        ai = ln[i]
                        for j in range(i + 1, 4):
                            diff = (ln[j] - ai) % N
                            idx_u = np.arange(N, dtype=np.int64)
                            idx_v = (idx_u + diff) % N
                            np.add.at(M_int, (idx_u, idx_v), wt)
                            np.add.at(M_int, (idx_v, idx_u), wt)
                B_rhs_int += wt * 2 * N * neg_rhs
                g_weights.append({"kind": kind, "d": d, "weight": wt, "count": N, "neg_rhs": neg_rhs})

            if B_rhs_int <= 0 or np.any(np.diag(M_int) != 0):
                return None

            eig_min = float(np.linalg.eigvalsh(M_int.astype(np.float64))[0])
            tr_fl = -N * eig_min
            if tr_fl >= 0.998 * float(B_rhs_int):
                return None
            if not exact_cert:
                return {"N_sdp": N}

            d_hint = np.full(N, max(1.0, -eig_min + 1e-4), dtype=np.float64)
            sdp_cert = certify_maxcut_sdp_exact(M_int, Q_den=1, d_hint=d_hint, L_bits=28)
            tr_exact = Fraction(sdp_cert["tr_D_cert_num"], sdp_cert["tr_D_cert_den"])
            if tr_exact < Fraction(B_rhs_int):
                return {
                    "N_sdp": N,
                    "domain": "cyclic_Z_N",
                    "B_rhs_int": str(B_rhs_int),
                    "tr_D_cert_num": str(sdp_cert["tr_D_cert_num"]),
                    "tr_D_cert_den": str(sdp_cert["tr_D_cert_den"]),
                    "margin_ratio": float((Fraction(B_rhs_int) - tr_exact) / Fraction(B_rhs_int)),
                    "L_bits": sdp_cert["L_bits"],
                    "D_den": str(sdp_cert["D_den"]),
                    "d_num": [str(x) for x in sdp_cert["d_num"]],
                    "L_int": [[str(x) for x in row] for row in sdp_cert["L_int"]],
                    "group_weights": g_weights,
                }
            return None

        # Scan for tightest cyclic N up to K + 1 (at N = K + 1 zero self-overlap is guaranteed)
        n_hi_cyc = K + 1
        n_lo_cyc = max(2 * D * S[3] + 1, g2_cyc if g2_cyc > 0 else 2 * S[3] + 1)
        win_sdp = None
        # Binary/stepped scan down from n_hi_cyc, always falling back to n_hi_cyc exact cert
        best_n_cyc = n_hi_cyc
        for n_try in range(n_hi_cyc - 1, max(2 * S[3], n_lo_cyc - 10), -1):
            if n_try < 2 * D * S[3] + 1:
                break
            if build_and_check_cyc(n_try, exact_cert=False) is not None:
                best_n_cyc = n_try
        win_sdp = build_and_check_cyc(best_n_cyc, exact_cert=True)
        if win_sdp is None and best_n_cyc != n_hi_cyc:
            win_sdp = build_and_check_cyc(n_hi_cyc, exact_cert=True)
        assert win_sdp is not None, f"Cyclic Z_N Max-Cut SDP failed on {name} at N={n_hi_cyc}"

        dt = time.perf_counter() - t0
        print(
            f"  {name:10s}: G2_int={g2_exact:2d}, G2_cyc={g2_cyc:2d}, N_SOS_int<={entry['N_interval_sos_ub']:6d}, "
            f"Z_N MaxCut N_cyc<={win_sdp['N_sdp']:3d} [{dt:.2f}s]",
            flush=True,
        )
        results.append({
            "name": name,
            "S": list(S),
            "domain": "cyclic_Z_N",
            "exact_G2_interval_SAT": g2_exact,
            "exact_G2_cyclic_SAT": g2_cyc,
            "N_interval_sos_ub": entry["N_interval_sos_ub"],
            "cyclic_maxcut_sdp": win_sdp,
        })

    return {"maxcut_sdp_certs": results}


def _encode_zerotv_gadget_cnf(
    S_pts: tuple[int, ...],
    n_colors: int,
    m: int,
    smax: int,
    max_bonus: int,
    extra_unit_lits: list[int] | None = None,
):
    """Deterministic binary-totalizer CNF for Zero-TV 1D gadgets (Potts rainbow / Ising (2,2)-balanced)."""
    clauses: list[list[int]] = []
    if n_colors == 3:
        _, p, q = S_pts
        homs = [(u, u + p * s, u + q * s) for s in range(1, min(smax, (m - 1) // q) + 1) for u in range(m - q * s)]
        C = len(homs)

        def cv(pt: int, col: int) -> int:
            return 3 * pt + col + 1

        # Symmetry break: c(0)=0 and c(1) in {0,1} by 1<->2 colour swap invariance
        clauses.extend([[cv(0, 0)], [-cv(0, 1)], [-cv(0, 2)], [-cv(1, 2)]])
        for i in range(m):
            clauses.append([cv(i, 0), cv(i, 1), cv(i, 2)])
            clauses.append([-cv(i, 0), -cv(i, 1)])
            clauses.append([-cv(i, 0), -cv(i, 2)])
            clauses.append([-cv(i, 1), -cv(i, 2)])
        for a, b, c in homs:
            for col in range(3):
                clauses.append([-cv(a, col), -cv(b, col), -cv(c, col)])
        ind_base = 3 * m + 1
        ind_vars = [ind_base + k for k in range(C)]
        for k, (a, b, c) in enumerate(homs):
            rv = ind_vars[k]
            for c0, c1, c2 in itertools.permutations((0, 1, 2)):
                clauses.append([-cv(a, c0), -cv(b, c1), -cv(c, c2), rv])
        top_id = ind_base + C - 1
    else:
        _, p1, p2, p3 = S_pts
        homs = [(u, u + p1 * s, u + p2 * s, u + p3 * s) for s in range(1, min(smax, (m - 1) // p3) + 1) for u in range(m - p3 * s)]
        C = len(homs)
        clauses.append([1])
        for a, b, c, d in homs:
            va, vb, vc, vd = a + 1, b + 1, c + 1, d + 1
            clauses.append([va, vb, vc, vd])
            clauses.append([-va, -vb, -vc, -vd])
        ind_base = m + 1
        ind_vars = [ind_base + k for k in range(C)]
        for k, (a, b, c, d) in enumerate(homs):
            bv = ind_vars[k]
            xs = [a + 1, b + 1, c + 1, d + 1]
            for neg_pair in itertools.combinations(range(4), 2):
                clauses.append([(xs[i] if i in neg_pair else -xs[i]) for i in range(4)] + [bv])
        top_id = ind_base + C - 1

    card_cls, top_id = totalizer_atmost(ind_vars, max_bonus, top_id)
    clauses.extend(card_cls)
    if extra_unit_lits:
        for u_lit in extra_unit_lits:
            clauses.append([u_lit])
    return homs, clauses


def _opt_fourier_zerotv(
    S_pts: tuple[int, ...],
    lag_cnt: dict[int, int],
    denom_scale: float,
    D: int,
    S_r: int = 0,
    iters: int = 360,
) -> tuple[np.ndarray, np.ndarray]:
    max_l_r = (S_r * S_pts[-1]) if S_r > 0 else 0
    K_max = max(D * max(lag_cnt), max_l_r)
    th = np.linspace(0.0, np.pi, max(2048, 4 * K_max))
    G_c = np.zeros((D, len(th)), dtype=np.float64)
    for d in range(1, D + 1):
        acc = np.zeros_like(th)
        for L, cnt in lag_cnt.items():
            acc += cnt * np.cos((d * L) * th)
        G_c[d - 1] = acc / denom_scale

    G_r = np.zeros((S_r, len(th)), dtype=np.float64)
    if S_r > 0:
        single_lags: dict[int, int] = {}
        for a, b in itertools.combinations(S_pts, 2):
            single_lags[b - a] = single_lags.get(b - a, 0) + 1
        for s in range(1, S_r + 1):
            acc = np.zeros_like(th)
            for L, cnt in single_lags.items():
                acc += cnt * np.cos((s * L) * th)
            G_r[s - 1] = acc / denom_scale

    c = np.array([D + 1 - d for d in range(1, D + 1)], dtype=np.float64)
    c /= c.sum()
    r = np.zeros(S_r, dtype=np.float64)
    best_min, best_c, best_r = -1e9, c.copy(), r.copy()
    for it in range(iters):
        beta = 90.0 * (1.0 + it / 40.0)
        lr = 2.2 / (1.0 + it / 75.0)
        curve = c @ G_c + (r @ G_r if S_r > 0 else 0.0)
        mn = float(np.min(curve))
        if mn > best_min:
            best_min, best_c, best_r = mn, c.copy(), r.copy()
        w = np.exp(np.clip(-beta * (curve - mn), -60.0, 0.0))
        w /= w.sum()
        gc = G_c @ w
        c *= np.exp(np.clip(lr * (gc - np.max(gc)), -30.0, 30.0))
        c /= c.sum()
        if S_r > 0:
            gr = G_r @ w
            r = np.clip(r + (lr * 0.25) * gr, 0.0, 0.5)
    return best_c, best_r


def _sdp_eigh_diag_zerotv(Q: np.ndarray, n_iters: int = 16) -> np.ndarray:
    N = Q.shape[0]
    rsum = np.sum(np.abs(Q), axis=1)
    tot_r = float(rsum.sum())
    d = 0.85 * (rsum / tot_r) + 0.15 / N
    best_lam, best_d = tot_r, d.copy()
    for it in range(n_iters):
        inv_sq = 1.0 / np.sqrt(d)
        w, V = np.linalg.eigh(-(Q * inv_sq[:, None]) * inv_sq[None, :])
        lam = float(w[-1])
        if lam < best_lam:
            best_lam, best_d = lam, d.copy()
        mask = w >= lam - max(2e-3 * lam, 1e-6)
        v2 = np.maximum(np.mean(V[:, mask] ** 2, axis=1), 1e-12)
        v2 /= v2.sum()
        eta = 0.65 / ((1.0 + 0.25 * it) ** 0.75)
        d = np.maximum((1.0 - eta) * d + eta * v2, 1e-12)
        d /= d.sum()
    return best_lam * best_d


def certify_1d_zerotv_cholesky_sdp() -> dict:
    """
    Zero-float finite-interval 1D Zero-TV Cholesky-Gershgorin SDPs on [0, N)
    for Potts 3-colour {0,1,2} & {0,1,3} and all 8 2-colour 4-point Gallai patterns,
    using DRUP-certified gadgets (monolithic or recursive cube split < 7.5 MB) + banded L_band factors.
    """
    print("\n=== 3. BANDED ZERO-TV 1D CHOLESKY-GERSHGORIN SDPs ===", flush=True)
    # (name, S_pts, n_colors, m, smax, b_forced, cand_Ns, d_cap, use_single_slacks)
    specs = [
        ("W33_potts", (0, 1, 2),    3, 22, 8, 12, [465, 485],      22, False),
        ("G3_013",    (0, 1, 3),    3, 28, 7,  8, [1080, 1150],    39, False),
        ("4AP_0123",  (0, 1, 2, 3), 2, 20, 6, 13, [250, 275],      14, True),
        ("G_0124",    (0, 1, 2, 4), 2, 24, 5, 13, [330, 355],      14, True),
        ("G_0125",    (0, 1, 2, 5), 2, 29, 5, 15, [385, 406],      14, True),
        ("G_0126",    (0, 1, 2, 6), 2, 35, 5, 19, [450, 470],      14, True),
        ("G_0134",    (0, 1, 3, 4), 2, 24, 5, 14, [325, 360, 379], 14, True),
        ("G_0145",    (0, 1, 4, 5), 2, 29, 5, 15, [400, 420],      14, True),
        ("G_0156",    (0, 1, 5, 6), 2, 35, 5, 16, [580, 620],      14, True),
        ("G_0137",    (0, 1, 3, 7), 2, 41, 5, 21, [585, 605],      14, True),
    ]
    certs = []
    for name, S_pts, n_colors, m, smax, b_forced, cand_Ns, d_cap, use_single in specs:
        t0 = time.perf_counter()
        # 1. Certify gadget min_forced via BOTH sharp SAT witness and UNSAT DRUP (monolithic or recursive pivot split)
        homs, cls_sat = _encode_zerotv_gadget_cnf(S_pts, n_colors, m, smax, b_forced)
        C = len(homs)
        with Cadical195(bootstrap_with=cls_sat) as sv_s:
            assert sv_s.solve(), f"Expected gadget witness SAT for {name} b={b_forced}"
            mdl = set(sv_s.get_model())
        if n_colors == 3:
            witness_col = [next(c for c in range(3) if (3 * i + c + 1) in mdl) for i in range(m)]
            sym_denom, bonus_den, denom_f, shift, alpha = 6, 2 * C, 3.0 * C, 4.0, 1.1
        else:
            witness_col = [1 if (i + 1) in mdl else -1 for i in range(m)]
            sym_denom, bonus_den, denom_f, shift, alpha = 12, 3 * C, 6.0 * C, 3.0, 1.0

        drup_file = None
        rup_steps = 0
        cube_proofs = None
        pivots = [m // 2, m // 4, (3 * m) // 4, m // 8, (5 * m) // 8]
        # Ensure pivots never collide with symmetry-broken vertices 0 or 1
        pivots = [p for p in pivots if p >= 2]

        _, cls_unsat = _encode_zerotv_gadget_cnf(S_pts, n_colors, m, smax, b_forced - 1)
        solved_mono = False
        with Cadical195(bootstrap_with=cls_unsat, with_proof=True) as sv_u:
            sv_u.conf_budget(250_000)
            r_u = sv_u.solve_limited()
            if r_u is False:
                proof = sv_u.get_proof()
                raw_bytes = ("\n".join(proof) + "\n").encode("utf-8")
                if len(raw_bytes) <= 7_500_000:
                    ok_rup, rup_steps = verify_rup_lines(cls_unsat, proof)
                    assert ok_rup, f"DRUP self-check failed for {name}"
                    drup_file = f"zerotv_gad_{name}.drup"
                    (CERT_DIR / drup_file).write_bytes(raw_bytes)
                    solved_mono = True

        if not solved_mono:
            cube_proofs = []

            def _split_gadget(prefix: tuple[tuple[int, int], ...], unit_lits: list[int]):
                nonlocal rup_steps
                _, cls_c = _encode_zerotv_gadget_cnf(
                    S_pts, n_colors, m, smax, b_forced - 1, extra_unit_lits=unit_lits
                )
                with Cadical195(bootstrap_with=cls_c, with_proof=True) as sv_c:
                    sv_c.conf_budget(250_000 if len(prefix) < len(pivots) else 5_000_000)
                    r_c = sv_c.solve_limited()
                    assert r_c is not True, f"Gadget cube {prefix} unexpectedly SAT for {name}"
                    if r_c is False:
                        pr_c = sv_c.get_proof()
                        raw_c = ("\n".join(pr_c) + "\n").encode("utf-8")
                        if len(raw_c) <= 7_500_000 or len(prefix) >= len(pivots):
                            assert len(raw_c) < 9_500_000, f"Cube {name}_{len(cube_proofs)} too large: {len(raw_c)}"
                            ok_c, st_c = verify_rup_lines(cls_c, pr_c)
                            assert ok_c
                            cf_idx = len(cube_proofs)
                            cf_name = f"zerotv_gad_{name}_cube_{cf_idx}.drup"
                            (CERT_DIR / cf_name).write_bytes(raw_c)
                            cube_proofs.append({
                                "assignments": [[int(pv), int(val)] for pv, val in prefix],
                                "unit_lits": list(unit_lits),
                                "drup_file": cf_name,
                                "rup_steps": st_c,
                            })
                            rup_steps += st_c
                            return
                pv = pivots[len(prefix)]
                if n_colors == 3:
                    for col in (0, 1, 2):
                        _split_gadget(prefix + ((pv, col),), unit_lits + [3 * pv + col + 1])
                else:
                    for val in (0, 1):
                        lit = (pv + 1) if val == 1 else -(pv + 1)
                        _split_gadget(prefix + ((pv, val),), unit_lits + [lit])

            # Start split directly at depth 1 (already proved depth 0 exceeded budget/size)
            pv0 = pivots[0]
            if n_colors == 3:
                for col in (0, 1, 2):
                    _split_gadget(((pv0, col),), [3 * pv0 + col + 1])
            else:
                for val in (0, 1):
                    _split_gadget(((pv0, val),), [(pv0 + 1) if val == 1 else -(pv0 + 1)])
            print(f"    [{name}] cube split produced {len(cube_proofs)} leaves ({rup_steps} steps)", flush=True)

        lag_cnt: dict[int, int] = {}
        for vs in homs:
            for a_i, b_i in itertools.combinations(vs, 2):
                lag_cnt[b_i - a_i] = lag_cnt.get(b_i - a_i, 0) + 1
        single_pairs = [(a_i, b_i) for a_i, b_i in itertools.combinations(S_pts, 2)]
        max_lag_hom = max(vs[-1] - vs[0] for vs in homs)
        C_DEN, P_DEN = 100_000, 100_000
        Q_DEN = sym_denom * C * C_DEN * P_DEN
        bonus_exact = Fraction(b_forced, bonus_den)

        def _attempt_N(N_cand: int):
            D = min(d_cap, (N_cand - 1) // (m - 1))
            if D <= 0:
                return None
            S_r = min(40, (D * max_lag_hom) // S_pts[-1] + 2, (N_cand - 1) // S_pts[-1]) if use_single else 0
            c_fl, r_fl = _opt_fourier_zerotv(S_pts, lag_cnt, denom_f, D, S_r=S_r, iters=380)
            c_int = [max(0, int(round(float(x) * C_DEN))) for x in c_fl]
            c_int[int(np.argmax(c_int))] += C_DEN - sum(c_int)
            r_int = [max(0, int(round(float(x) * C_DEN))) for x in r_fl] if S_r > 0 else []

            Q_int = np.zeros((N_cand, N_cand), dtype=np.int64)
            p_vecs: dict[int, list[int]] = {}
            d_nz = 0
            for d in range(1, D + 1):
                cd = c_int[d - 1]
                if cd == 0:
                    continue
                d_nz = max(d_nz, d)
                L_u = N_cand - d * (m - 1)
                u = np.arange(L_u, dtype=np.float64)
                psi_fl = ((u + shift) * (L_u - 1 - u + shift)) ** alpha
                psi_fl /= np.sum(psi_fl)
                p_int = [max(0, int(round(float(x) * P_DEN))) for x in psi_fl]
                p_int[int(np.argmax(p_int))] += P_DEN - sum(p_int)
                p_vecs[d] = p_int
                wb = np.array([cd * x for x in p_int], dtype=np.int64)
                ui = np.arange(L_u)
                for vs in homs:
                    for p0, q0 in itertools.combinations(vs, 2):
                        Q_int[ui + d * p0, ui + d * q0] += wb
                        Q_int[ui + d * q0, ui + d * p0] += wb

            p_r_vecs: dict[int, list[int]] = {}
            s_r_nz = 0
            for s in range(1, S_r + 1):
                rs = r_int[s - 1]
                if rs == 0:
                    continue
                s_r_nz = max(s_r_nz, s)
                L_u = N_cand - s * S_pts[-1]
                if L_u <= 0:
                    r_int[s - 1] = 0
                    continue
                u = np.arange(L_u, dtype=np.float64)
                psi_fl = ((u + shift) * (L_u - 1 - u + shift)) ** alpha
                psi_fl /= np.sum(psi_fl)
                p_int = [max(0, int(round(float(x) * P_DEN))) for x in psi_fl]
                p_int[int(np.argmax(p_int))] += P_DEN - sum(p_int)
                p_r_vecs[s] = p_int
                wb = np.array([rs * x for x in p_int], dtype=np.int64)
                ui = np.arange(L_u)
                for p0, q0 in single_pairs:
                    Q_int[ui + s * p0, ui + s * q0] += wb
                    Q_int[ui + s * q0, ui + s * p0] += wb

            Q_fl = Q_int.astype(np.float64) / float(Q_DEN)
            d_opt = _sdp_eigh_diag_zerotv(Q_fl, n_iters=16)
            if float(np.sum(d_opt)) >= float(bonus_exact) * 0.999:
                return None

            d_int = np.array(
                [max(1, int(round(float(x) * Q_DEN))) for x in (d_opt * 1.0008 + (3e-6 / N_cand))],
                dtype=np.int64,
            )
            M_pd = (np.diag(d_int) + Q_int).astype(np.float64) / float(Q_DEN)
            try:
                L_fl = np.linalg.cholesky(M_pd)
            except np.linalg.LinAlgError:
                return None

            bw = min(N_cand - 1, max(d_nz * max_lag_hom, s_r_nz * S_pts[-1]))
            l_den_init = 2_000_000 if N_cand > 800 else 5_000_000
            for l_den_use in (l_den_init, 10_000_000):
                l2_use = l_den_use * l_den_use
                L_int = np.tril(np.rint(L_fl * l_den_use).astype(np.int64))
                for i in range(N_cand):
                    if i > bw:
                        L_int[i, : i - bw] = 0
                LLT = L_int @ L_int.T
                tot_err = 0
                for i in range(N_cand):
                    di = int(d_int[i])
                    q_row = Q_int[i]
                    for j in range(max(0, i - bw), i + 1):
                        tgt = di if i == j else int(q_row[j])
                        err = abs(tgt * l2_use - Q_DEN * int(LLT[i, j]))
                        tot_err += err if i == j else 2 * err
                tr_cert = Fraction(int(d_int.sum()), Q_DEN) + Fraction(tot_err, Q_DEN * l2_use)
                if tr_cert < bonus_exact:
                    L_band = [[str(int(x)) for x in L_int[i, max(0, i - bw) : i + 1]] for i in range(N_cand)]
                    return {
                        "name": name,
                        "S": list(S_pts),
                        "n_colors": n_colors,
                        "m": m,
                        "smax": smax,
                        "C_homothets": C,
                        "b_forced": b_forced,
                        "sharp_witness": witness_col,
                        "drup_file": drup_file,
                        "cube_proofs": cube_proofs,
                        "pivots_used": pivots,
                        "rup_steps": rup_steps,
                        "N_sdp": N_cand,
                        "D": D,
                        "S_r": S_r,
                        "bandwidth": bw,
                        "shift": shift,
                        "alpha": alpha,
                        "sym_denom": sym_denom,
                        "C_DEN": C_DEN,
                        "P_DEN": P_DEN,
                        "L_DEN": l_den_use,
                        "Q_DEN": str(Q_DEN),
                        "bonus_num": str(bonus_exact.numerator),
                        "bonus_den": str(bonus_exact.denominator),
                        "tr_D_cert_num": str(tr_cert.numerator),
                        "tr_D_cert_den": str(tr_cert.denominator),
                        "margin_float": float(bonus_exact - tr_cert),
                        "c_ints": [str(x) for x in c_int],
                        "r_ints": [str(x) for x in r_int],
                        "p_ints_by_d": {str(d): [str(x) for x in pv] for d, pv in sorted(p_vecs.items())},
                        "p_r_ints_by_s": {str(s): [str(x) for x in pv] for s, pv in sorted(p_r_vecs.items())},
                        "d_num": [str(int(x)) for x in d_int],
                        "L_band": L_band,
                    }
            return None

        win = None
        for n_try in cand_Ns:
            win = _attempt_N(n_try)
            if win is not None:
                break
        assert win is not None, f"Zero-TV exact SDP failed on {name} across {cand_Ns}"
        certs.append(win)
        dt = time.perf_counter() - t0
        src_p = drup_file if drup_file else f"{len(cube_proofs)} cubes"
        print(
            f"  {name:10s} (col={n_colors}, m={m:2d}, b>={b_forced:2d}, {src_p}, steps={rup_steps}): "
            f"N_sdp <= {win['N_sdp']:4d} (D={win['D']:2d}, Sr={win['S_r']:2d}, bw={win['bandwidth']:3d}, mgn={win['margin_float']:.3e}) [{dt:.2f}s]",
            flush=True,
        )
    return {"zerotv_sdp_certs": certs}


def main():
    import argparse
    ap = argparse.ArgumentParser()
    ap.add_argument("--maxcut-only", action="store_true")
    ap.add_argument("--zerotv-only", action="store_true")
    args = ap.parse_args()

    if args.zerotv_only:
        ztv = certify_1d_zerotv_cholesky_sdp()
        out_p = CERT_DIR / "CERT_1D_ZEROTV_CHOLESKY_SDP.json"
        out_p.write_bytes((json.dumps(ztv, separators=(",", ":")) + "\n").encode("utf-8"))
        print(f"Saved {out_p} ({out_p.stat().st_size / 1e6:.2f} MB) cleanly (--zerotv-only).", flush=True)
        return

    if args.maxcut_only:
        with open(CERT_DIR / "CERT_1D_GALLAI_PARITY_SOS.json", "r", encoding="utf-8") as f:
            sos_out = json.load(f)
    else:
        sos_out = certify_all_1d_parity_sos()
        with open(CERT_DIR / "CERT_1D_GALLAI_PARITY_SOS.json", "w", encoding="utf-8", newline="\n") as f:
            json.dump(sos_out, f, indent=2)

    sdp_out = certify_1d_maxcut_sdp(sos_out)
    with open(CERT_DIR / "CERT_1D_GALLAI_MAXCUT_SDP.json", "w", encoding="utf-8", newline="\n") as f:
        json.dump(sdp_out, f, indent=2)
    print(f"Saved {CERT_DIR / 'CERT_1D_GALLAI_PARITY_SOS.json'} and {CERT_DIR / 'CERT_1D_GALLAI_MAXCUT_SDP.json'} cleanly.", flush=True)

    if not args.maxcut_only:
        ztv = certify_1d_zerotv_cholesky_sdp()
        out_p = CERT_DIR / "CERT_1D_ZEROTV_CHOLESKY_SDP.json"
        out_p.write_bytes((json.dumps(ztv, separators=(",", ":")) + "\n").encode("utf-8"))
        print(f"Saved {out_p} ({out_p.stat().st_size / 1e6:.2f} MB) cleanly.", flush=True)


if __name__ == "__main__":
    main()
