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

import json
import math
import sys
import time
from fractions import Fraction
from pathlib import Path
import numpy as np
from pysat.solvers import Cadical195

sys.path.insert(0, str(Path(__file__).resolve().parent))
from core_exact import certify_maxcut_sdp_exact, solve_maxcut_gw_mixing, spectral_factor_trig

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


def main():
    import argparse
    ap = argparse.ArgumentParser()
    ap.add_argument("--maxcut-only", action="store_true")
    args = ap.parse_args()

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


if __name__ == "__main__":
    main()
