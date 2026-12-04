#!/usr/bin/env python3
"""
core_exact.py --
  Zero-SciPy, exact-rational optimization & certificate generation kernel for
  `ramsey-vdw-upper-bounds`.

  Provides:
    1. Pure-NumPy Two-Phase Revised Simplex LP solver + Exact Rational Farkas
       Dual Certificate Extractor & Verifier (`solve_lp_with_farkas`,
       `verify_farkas_exact`).
    2. Pure-NumPy Rank-r Goemans-Williamson Max-Cut SDP Mixing solver + Exact
       Big-Integer Cholesky-Gershgorin Certifier (`solve_maxcut_mixing`,
       `certify_maxcut_sdp_exact`).
    3. Pure-NumPy Cepstral Spectral Factorization + Exact Rational Fejer-Riesz
       Trigonometric SOS Certifier (`spectral_factor_trig`,
       `certify_trig_sos_exact`).
    4. Standalone 2-Watched-Literal DRUP/RUP SAT Proof Generator & Verifier
       (`prove_unsat_drup`, `verify_rup_lines`).
"""
from __future__ import annotations

from dataclasses import dataclass
from decimal import Decimal, getcontext
from fractions import Fraction
import hashlib
import math
from pathlib import Path
from typing import Iterable, Sequence

import numpy as np


@dataclass
class LPResult:
    success: bool
    x: np.ndarray
    fun: float
    status: str
    basis: list[int] | None = None
    y_std: np.ndarray | None = None


def _simplex_phase(
    A: np.ndarray,
    b: np.ndarray,
    c: np.ndarray,
    basis: list[int],
    max_iter: int = 30000,
    tol: float = 1e-10,
) -> tuple[bool, list[int], np.ndarray, np.ndarray, str]:
    m, n = A.shape
    basis = list(basis)
    in_basis = set(basis)
    nonbasis = [j for j in range(n) if j not in in_basis]

    for it in range(max_iter):
        B = A[:, basis]
        try:
            xB = np.linalg.solve(B, b)
            y = np.linalg.solve(B.T, c[basis])
        except np.linalg.LinAlgError:
            return False, basis, np.zeros(n), np.zeros(m), "singular_basis"

        rc = c[nonbasis] - y @ A[:, nonbasis]
        neg = np.where(rc < -tol)[0]
        if len(neg) == 0:
            x = np.zeros(n, dtype=np.float64)
            x[basis] = np.maximum(0.0, xB)
            return True, basis, x, y, "optimal"

        if it > 1500 and (it % 2) == 1:
            enter_pos = int(neg[0])
        else:
            enter_pos = int(neg[int(np.argmin(rc[neg]))])
        enter = nonbasis[enter_pos]

        d = np.linalg.solve(B, A[:, enter])
        pos = np.where(d > tol)[0]
        if len(pos) == 0:
            return False, basis, np.zeros(n), y, "unbounded"

        ratios = np.maximum(0.0, xB[pos]) / d[pos]
        min_r = float(np.min(ratios))
        cand = pos[np.where(ratios <= min_r + 1e-12)[0]]
        leave_pos = int(min(cand, key=lambda idx: basis[idx]))

        old_basic = basis[leave_pos]
        basis[leave_pos] = enter
        nonbasis[enter_pos] = old_basic

    return False, basis, np.zeros(n), np.zeros(m), "max_iter"


def solve_lp_numpy(
    c: np.ndarray,
    A_ub: np.ndarray | None = None,
    b_ub: np.ndarray | None = None,
    A_eq: np.ndarray | None = None,
    b_eq: np.ndarray | None = None,
    max_iter: int = 35000,
    tol: float = 1e-10,
) -> LPResult:
    """Two-phase revised simplex solving min c^T x s.t. A_ub x <= b_ub, A_eq x == b_eq, x >= 0."""
    c = np.asarray(c, dtype=np.float64)
    n_orig = len(c)

    rows = []
    rhs = []
    n_slacks = 0
    if A_ub is not None and len(A_ub) > 0:
        A_ub = np.asarray(A_ub, dtype=np.float64)
        b_ub = np.asarray(b_ub, dtype=np.float64)
        n_slacks = A_ub.shape[0]
        rows.append(np.hstack([A_ub, np.eye(n_slacks, dtype=np.float64)]))
        rhs.append(b_ub)

    if A_eq is not None and len(A_eq) > 0:
        A_eq = np.asarray(A_eq, dtype=np.float64)
        b_eq = np.asarray(b_eq, dtype=np.float64)
        if n_slacks > 0:
            rows.append(np.hstack([A_eq, np.zeros((A_eq.shape[0], n_slacks), dtype=np.float64)]))
        else:
            rows.append(A_eq)
        rhs.append(b_eq)

    if not rows:
        x = np.zeros(n_orig, dtype=np.float64)
        if np.any(c < -tol):
            return LPResult(False, x, -np.inf, "unbounded")
        return LPResult(True, x, 0.0, "optimal")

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
    c_std[:n_orig] = c

    art_cols = []
    basis = []
    for i in range(m):
        found = -1
        if flips[i] > 0:
            for j in range(n_orig, n_std):
                if abs(A_std[i, j] - 1.0) < 1e-12 and np.sum(np.abs(A_std[:, j])) < 1.0 + 1e-12:
                    found = j
                    break
        if found >= 0:
            basis.append(found)
        else:
            col = np.zeros((m, 1), dtype=np.float64)
            col[i, 0] = 1.0
            art_idx = A_std.shape[1]
            A_std = np.hstack([A_std, col])
            art_cols.append(art_idx)
            basis.append(art_idx)

    if art_cols:
        n_p1 = A_std.shape[1]
        c_p1 = np.zeros(n_p1, dtype=np.float64)
        c_p1[art_cols] = 1.0
        ok1, basis, x_p1, y_p1, st1 = _simplex_phase(A_std, b_std, c_p1, basis, max_iter=max_iter, tol=tol)
        if not ok1:
            return LPResult(False, np.zeros(n_orig), np.inf, f"phase1_{st1}", basis=basis, y_std=y_p1)
        if float(c_p1 @ x_p1) > 1e-7:
            # Map Phase-I dual back to unflipped Farkas multipliers: y_orig = -flips * y_p1
            y_orig = -flips * y_p1
            return LPResult(False, np.zeros(n_orig), np.inf, "infeasible", basis=basis, y_std=y_orig)

        art_set = set(art_cols)
        for pos in range(m):
            if basis[pos] in art_set:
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

        if all(b not in art_set for b in basis):
            A_p2 = A_std[:, :n_std]
            b_p2 = b_std
            c_p2 = c_std
            keep_rows = None
            basis_p2 = basis
        else:
            # Drop redundant zero rows cleanly via pivoted QR on B_good.T
            non_art_basis = [b for b in basis if b not in art_set]
            r_keep = len(non_art_basis)
            if r_keep == 0:
                return LPResult(True, np.zeros(n_orig), 0.0, "optimal", basis=[], y_std=np.zeros(m))
            B_good = A_std[:, non_art_basis]
            keep_rows = []
            basis_q = np.zeros((r_keep, 0), dtype=np.float64)
            # Rank-revealing row selection: greedily pick rows maximizing residual norm
            rem_rows = list(range(m))
            while len(keep_rows) < r_keep and rem_rows:
                best_r, best_norm = -1, -1.0
                for ri in rem_rows:
                    vec = B_good[ri].copy()
                    if basis_q.shape[1] > 0:
                        vec = vec - basis_q @ (basis_q.T @ vec)
                    nrm = float(np.linalg.norm(vec))
                    if nrm > best_norm:
                        best_norm = nrm
                        best_r = ri
                        best_vec = vec
                if best_norm <= 1e-10:
                    break
                keep_rows.append(best_r)
                rem_rows.remove(best_r)
                basis_q = np.column_stack([basis_q, best_vec / best_norm])
            if len(keep_rows) < r_keep:
                return LPResult(False, np.zeros(n_orig), np.inf, "phase2_singular_drop")
            keep_rows.sort()
            A_p2 = A_std[keep_rows, :n_std]
            b_p2 = b_std[keep_rows]
            c_p2 = c_std
            basis_p2 = non_art_basis
    else:
        A_p2 = A_std
        b_p2 = b_std
        c_p2 = c_std
        keep_rows = None
        basis_p2 = basis

    ok2, basis2, x_p2, y_p2, st2 = _simplex_phase(A_p2, b_p2, c_p2, basis_p2, max_iter=max_iter, tol=tol)
    if keep_rows is None:
        y_out = flips * y_p2
    else:
        y_out = np.zeros(m, dtype=np.float64)
        y_out[keep_rows] = flips[keep_rows] * y_p2
    if not ok2:
        return LPResult(False, np.zeros(n_orig), np.inf, f"phase2_{st2}", basis=basis2, y_std=y_out)

    x_out = x_p2[:n_orig]
    return LPResult(True, x_out, float(c @ x_out), "optimal", basis=basis2, y_std=y_out)


def _to_fraction(val) -> Fraction:
    if isinstance(val, Fraction):
        return val
    if isinstance(val, (int, np.integer)):
        return Fraction(int(val))
    return Fraction(float(val)).limit_denominator(10**12)


def _exact_rational_solve(M: list[list[Fraction]], rhs: list[Fraction]) -> list[Fraction] | None:
    m = len(rhs)
    aug = [row[:] + [rhs[i]] for i, row in enumerate(M)]
    for col in range(m):
        piv = -1
        for r in range(col, m):
            if aug[r][col] != 0:
                piv = r
                break
        if piv < 0:
            return None
        if piv != col:
            aug[col], aug[piv] = aug[piv], aug[col]
        inv = Fraction(1) / aug[col][col]
        for j in range(col, m + 1):
            aug[col][j] *= inv
        for r in range(m):
            if r != col and aug[r][col] != 0:
                fac = aug[r][col]
                for j in range(col, m + 1):
                    aug[r][j] -= fac * aug[col][j]
    return [aug[i][m] for i in range(m)]


def verify_farkas_exact(
    A_ub_exact: Sequence[Sequence[Fraction]],
    b_ub_exact: Sequence[Fraction],
    A_eq_exact: Sequence[Sequence[Fraction]],
    b_eq_exact: Sequence[Fraction],
    y_ub_exact: Sequence[Fraction],
    y_eq_exact: Sequence[Fraction],
) -> tuple[bool, Fraction]:
    """
    Verify in 100% exact Fraction arithmetic that no x >= 0 satisfies
    A_ub x <= b_ub, A_eq x == b_eq:
      (1) y_ub >= 0
      (2) (A_ub^T y_ub + A_eq^T y_eq)_j >= 0 for every column j
      (3) b_ub^T y_ub + b_eq^T y_eq < 0
    Returns (passed, rhs_dot_y).
    """
    m_ub = len(b_ub_exact)
    m_eq = len(b_eq_exact)
    assert len(y_ub_exact) == m_ub and len(y_eq_exact) == m_eq
    if any(y < 0 for y in y_ub_exact):
        return False, Fraction(0)

    n_cols = len(A_ub_exact[0]) if m_ub > 0 else len(A_eq_exact[0])
    for j in range(n_cols):
        col_sum = Fraction(0)
        for i in range(m_ub):
            if y_ub_exact[i] != 0 and A_ub_exact[i][j] != 0:
                col_sum += y_ub_exact[i] * A_ub_exact[i][j]
        for i in range(m_eq):
            if y_eq_exact[i] != 0 and A_eq_exact[i][j] != 0:
                col_sum += y_eq_exact[i] * A_eq_exact[i][j]
        if col_sum < 0:
            return False, Fraction(0)

    rhs_val = sum((b_ub_exact[i] * y_ub_exact[i] for i in range(m_ub)), Fraction(0)) + sum(
        (b_eq_exact[i] * y_eq_exact[i] for i in range(m_eq)), Fraction(0)
    )
    return rhs_val < 0, rhs_val


def _round_vector_common_den(vec: Sequence[float], den: int) -> list[Fraction]:
    return [Fraction(int(round(float(v) * den)), den) for v in vec]


def solve_lp_with_farkas(
    c: np.ndarray,
    A_ub_exact: Sequence[Sequence[Fraction]] | np.ndarray,
    b_ub_exact: Sequence[Fraction] | np.ndarray,
    A_eq_exact: Sequence[Sequence[Fraction]] | np.ndarray,
    b_eq_exact: Sequence[Fraction] | np.ndarray,
    round_den: int = 10**12,
) -> tuple[bool, LPResult, dict | None]:
    """
    Solve LP and, when infeasible, extract and verify an exact Fraction Farkas certificate.
    Returns (feasible, lp_res, farkas_cert_dict_or_None).
    """
    A_ub_ex = [[_to_fraction(v) for v in row] for row in A_ub_exact]
    b_ub_ex = [_to_fraction(v) for v in b_ub_exact]
    A_eq_ex = [[_to_fraction(v) for v in row] for row in A_eq_exact]
    b_eq_ex = [_to_fraction(v) for v in b_eq_exact]

    m_ub = len(b_ub_ex)
    m_eq = len(b_eq_ex)
    n_orig = len(c)

    A_ub_f = np.array([[float(v) for v in row] for row in A_ub_ex], dtype=np.float64) if m_ub else None
    b_ub_f = np.array([float(v) for v in b_ub_ex], dtype=np.float64) if m_ub else None
    A_eq_f = np.array([[float(v) for v in row] for row in A_eq_ex], dtype=np.float64) if m_eq else None
    b_eq_f = np.array([float(v) for v in b_eq_ex], dtype=np.float64) if m_eq else None

    res = solve_lp_numpy(c, A_ub=A_ub_f, b_ub=b_ub_f, A_eq=A_eq_f, b_eq=b_eq_f)
    if res.success:
        return True, res, None

    if res.status != "infeasible" or res.y_std is None:
        return False, res, None

    # Candidate 1: direct rational rounding of Phase-I dual y_orig
    y_raw = res.y_std
    scale_max = max(1.0, float(np.max(np.abs(y_raw))))
    y_scaled = y_raw / scale_max
    for den in (10**9, 10**12, 10**15):
        y_ub = [max(Fraction(0), Fraction(int(round(float(y_scaled[i]) * den)), den)) for i in range(m_ub)]
        y_eq = [Fraction(int(round(float(y_scaled[m_ub + i]) * den)), den) for i in range(m_eq)]
        ok, rhs_val = verify_farkas_exact(A_ub_ex, b_ub_ex, A_eq_ex, b_eq_ex, y_ub, y_eq)
        if ok:
            return False, res, {
                "y_ub": y_ub,
                "y_eq": y_eq,
                "rhs_dot_y": rhs_val,
                "method": f"direct_round_{den}",
            }

    # Candidate 2: exact rational basis solve on Phase-I optimal basis (for moderate m)
    m_tot = m_ub + m_eq
    if res.basis is not None and m_tot <= 90:
        # Reconstruct exact M_std matrix
        b_all = b_ub_ex + b_eq_ex
        flips = [Fraction(-1) if b_all[i] < 0 else Fraction(1) for i in range(m_tot)]
        M_cols: list[list[Fraction]] = []
        for j in range(n_orig):
            col = [flips[i] * A_ub_ex[i][j] for i in range(m_ub)] + [
                flips[m_ub + i] * A_eq_ex[i][j] for i in range(m_eq)
            ]
            M_cols.append(col)
        for i in range(m_ub):
            col = [Fraction(0)] * m_tot
            col[i] = flips[i]
            M_cols.append(col)
        # Artificial columns
        n_std = n_orig + m_ub
        art_map: dict[int, int] = {}
        cur_col = n_std
        for i in range(m_tot):
            if flips[i] > 0 and i < m_ub:
                continue
            col = [Fraction(0)] * m_tot
            col[i] = Fraction(1)
            M_cols.append(col)
            art_map[cur_col] = i
            cur_col += 1
        # Wait: basis indices in solve_lp_numpy placed artificials in exact order of missing slacks
        if max(res.basis) < len(M_cols):
            BT = [[M_cols[b_col][r] for b_col in res.basis] for r in range(m_tot)]
            c_B = [Fraction(1) if b_col >= n_std else Fraction(0) for b_col in res.basis]
            y_std_ex = _exact_rational_solve(BT, c_B)
            if y_std_ex is not None:
                y_orig_ex = [-flips[i] * y_std_ex[i] for i in range(m_tot)]
                y_ub = y_orig_ex[:m_ub]
                y_eq = y_orig_ex[m_ub:]
                ok, rhs_val = verify_farkas_exact(A_ub_ex, b_ub_ex, A_eq_ex, b_eq_ex, y_ub, y_eq)
                if ok:
                    return False, res, {
                        "y_ub": y_ub,
                        "y_eq": y_eq,
                        "rhs_dot_y": rhs_val,
                        "method": "exact_basis_solve",
                    }

    # Candidate 3: explicit dual LP with strict interior margin:
    # Variables: y_ub >= 0 (m_ub), y_eq_pos >= 0 (m_eq), y_eq_neg >= 0 (m_eq)
    # Maximize -(b^T y) <= minimize b^T y s.t. A^T y >= delta, sum(y_ub + y_eq_pos + y_eq_neg) <= 1.
    # For small-gap infeasible systems, solve:
    #   min  b_ub^T y_ub + b_eq^T (y_p - y_m)
    #   s.t. -(A_ub^T y_ub + A_eq^T (y_p - y_m)) <= -delta * 1
    #        sum(y_ub) + sum(y_p) + sum(y_m) <= 100.0
    if A_ub_f is not None and A_eq_f is not None:
        A_T = np.vstack([A_ub_f, A_eq_f, -A_eq_f]).T  # shape (n_orig, m_ub + 2*m_eq)
        b_dual = np.concatenate([b_ub_f, b_eq_f, -b_eq_f])
    elif A_ub_f is not None:
        A_T = A_ub_f.T
        b_dual = b_ub_f
    else:
        A_T = np.vstack([A_eq_f, -A_eq_f]).T
        b_dual = np.concatenate([b_eq_f, -b_eq_f])

    n_dv = len(b_dual)
    for delta in (1e-5, 1e-7, 1e-9, 0.0):
        A_d_ub = np.vstack([-A_T, np.ones((1, n_dv))])
        b_d_ub = np.concatenate([np.full(n_orig, -delta), np.array([100.0])])
        res_d = solve_lp_numpy(b_dual, A_ub=A_d_ub, b_ub=b_d_ub)
        if res_d.success and res_d.fun < -1e-12:
            yv = res_d.x
            for den in (round_den, 10**15):
                y_ub = [max(Fraction(0), Fraction(int(round(float(yv[i]) * den)), den)) for i in range(m_ub)]
                y_eq = [
                    Fraction(int(round(float(yv[m_ub + i] - yv[m_ub + m_eq + i]) * den)), den)
                    for i in range(m_eq)
                ]
                ok, rhs_val = verify_farkas_exact(A_ub_ex, b_ub_ex, A_eq_ex, b_eq_ex, y_ub, y_eq)
                if ok:
                    return False, res, {
                        "y_ub": y_ub,
                        "y_eq": y_eq,
                        "rhs_dot_y": rhs_val,
                        "method": f"dual_interior_delta_{delta}",
                    }

    return False, res, None


def solve_maxcut_gw_mixing(Q: np.ndarray, rank: int = 16, iters: int = 450, seed: int = 7) -> tuple[np.ndarray, float]:
    """
    Solve Goemans-Williamson Max-Cut primal-dual SDP on symmetric zero-diagonal matrix Q:
      max -<Q, X> s.t. X_ii = 1, X >= 0   ==   min tr(D) s.t. D + Q >= 0.
    Returns (diag_d, trace_d).
    """
    N = Q.shape[0]
    k_rk = min(N, rank)
    rng = np.random.default_rng(seed)
    V = rng.normal(size=(N, k_rk))
    V /= np.linalg.norm(V, axis=1, keepdims=True)
    for _ in range(iters):
        for i in range(N):
            g = Q[i] @ V
            nrm = float(np.linalg.norm(g))
            if nrm > 1e-14:
                V[i] = -g / nrm
    # Dual diagonal: d_i = ||Q[i] @ V|| (at exact KKT, d_i V_i = -Q_i V => d_i = -(Q V V^T)_ii)
    QV = Q @ V
    d_vec = np.maximum(0.0, -np.sum(V * QV, axis=1))
    # Ensure exact PSD shift via minimal eigenvalue of diag(d_vec) + Q
    eig_min = float(np.linalg.eigvalsh(Q + np.diag(d_vec))[0])
    if eig_min < 1e-7:
        d_vec += (1e-7 - eig_min)
    return d_vec, float(np.sum(d_vec))


def certify_maxcut_sdp_exact(
    Q_num: Sequence[Sequence[int | Fraction]] | np.ndarray,
    Q_den: int = 1,
    d_hint: np.ndarray | None = None,
    L_bits: int = 30,
) -> dict:
    """
    100% Zero-Float Big-Integer Cholesky-Gershgorin certificate for
        x^T Q x >= -tr(D_cert)   for all x in {+-1}^N,
    where Q = Q_num / Q_den is symmetric zero-diagonal.
    """
    N = len(Q_num)
    Q_int = [[int(Q_num[i][j]) for j in range(N)] for i in range(N)]
    for i in range(N):
        assert Q_int[i][i] == 0
        for j in range(i + 1, N):
            assert Q_int[i][j] == Q_int[j][i]

    Q_fl = np.array(Q_int, dtype=np.float64) / float(Q_den)
    if d_hint is None:
        d_hint, _ = solve_maxcut_gw_mixing(Q_fl)

    # Convert d_hint to exact rational numerator over D_DEN = Q_den * D_EXTRA
    D_EXTRA = 1 << 30
    D_DEN = Q_den * D_EXTRA
    d_num = [max(1, int(math.ceil(float(d_hint[i]) * D_DEN))) for i in range(N)]

    # Build float matrix P = diag(d_num/D_DEN) + Q_int/Q_den and boost diagonal until Cholesky succeeds
    d_try = np.array(d_num, dtype=np.float64) / float(D_DEN)
    for bump in range(30):
        P = Q_fl.copy()
        np.fill_diagonal(P, d_try)
        try:
            L_fl = np.linalg.cholesky(P)
            break
        except np.linalg.LinAlgError:
            scale_bump = (1.0 + 1e-8 * (2.0**bump))
            d_try = d_try * scale_bump + 1e-9 * (2.0**bump)
    else:
        raise RuntimeError("Cholesky failed even after diagonal boosting")

    d_num = [max(1, int(math.ceil(float(d_try[i]) * D_DEN))) for i in range(N)]
    L_SCALE = 1 << L_bits
    L_SQ = L_SCALE * L_SCALE
    # Convert to pure arbitrary-precision Python ints BEFORE inner products (never float object @ float object!)
    L_int = [[int(round(float(L_fl[i, j]) * L_SCALE)) for j in range(i + 1)] for i in range(N)]
    LLT_int = [[0] * N for _ in range(N)]
    for i in range(N):
        li = L_int[i]
        for j in range(i + 1):
            lj = L_int[j]
            val = sum(li[k] * lj[k] for k in range(j + 1))
            LLT_int[i][j] = val
            LLT_int[j][i] = val

    # Exact residual over common denominator LCM_DEN = D_DEN * L_SQ
    # R_ij = LLT_ij / L_SQ - target_ij, where target_ii = d_num[i]/D_DEN, target_ij = Q_int[i][j]/Q_den
    eps_vec: list[Fraction] = []
    for i in range(N):
        row_abs = Fraction(0)
        for j in range(N):
            target_ij = Fraction(d_num[i], D_DEN) if i == j else Fraction(Q_int[i][j], Q_den)
            row_abs += abs(Fraction(LLT_int[i][j], L_SQ) - target_ij)
        eps_vec.append(row_abs)

    # For each i: D_cert[i] = d_num[i]/D_DEN + eps_vec[i] makes D_cert + Q = L_hat L_hat^T + (diag(eps) - R) >= 0!
    D_cert = [Fraction(d_num[i], D_DEN) + eps_vec[i] for i in range(N)]
    tr_D_cert = sum(D_cert, Fraction(0))
    return {
        "N": N,
        "Q_den": Q_den,
        "D_den": D_DEN,
        "d_num": d_num,
        "L_bits": L_bits,
        "L_int": L_int,
        "tr_D_cert_num": int(tr_D_cert.numerator),
        "tr_D_cert_den": int(tr_D_cert.denominator),
        "tr_D_cert_float": float(tr_D_cert),
    }


def spectral_factor_trig(a0: float, t_vec: np.ndarray, N_fft: int = 1 << 16) -> np.ndarray:
    """Cepstral Fejer-Riesz spectral factorization of a0 + 2*sum_{k=1}^K t_k cos(k*theta) > 0."""
    K = len(t_vec)
    tau_s = np.zeros(N_fft, dtype=np.float64)
    tau_s[0] = a0
    tau_s[1 : K + 1] = t_vec
    S_half = np.real(np.fft.rfft(tau_s))
    if np.min(S_half) <= 0.0:
        raise ValueError(f"Non-positive spectrum min={np.min(S_half)}")
    S_full = np.concatenate([S_half, S_half[-2:0:-1]])
    c_cep = np.fft.rfft(0.5 * np.log(S_full)) / N_fft
    C_caus = np.zeros(N_fft, dtype=np.complex128)
    C_caus[0] = c_cep[0]
    C_caus[1 : N_fft // 2] = 2.0 * c_cep[1 : N_fft // 2]
    C_caus[N_fft // 2] = c_cep[N_fft // 2]
    H_freq = np.exp(np.fft.fft(C_caus))
    return np.real(np.fft.ifft(H_freq))[: K + 1]


def certify_trig_sos_exact(
    t_target: Sequence[Fraction],
    den_q: int = 1_000_000_000,
    slack_is_nonneg_only: bool = True,
) -> dict | None:
    """
    Find rational causal polynomial q_0..q_K (over den_q) certifying in exact Fraction:
        sum_{k=1}^K t_target[k-1] * cos(k * theta) >= -a0_exact - R_slack
    where:
      - If slack_is_nonneg_only=False (Potts sign-unconstrained case):
          a0_exact = 0.5*sum(q^2) + sum_k |t_target[k-1] - corr_k|
        (Wait: note whether normalized with 1/2 factor! Specifically:
         0 <= 0.5 |sum q_j e^{ij theta}|^2 = 0.5*sum(q^2) + sum_{k=1}^K (sum_j q_j q_{j+k}) cos(k theta),
         so sum_{k=1}^K t_k cos(k theta) >= -0.5*sum(q^2) - sum_k |t_k - sum_j q_j q_{j+k}|!)
      - If slack_is_nonneg_only=True (when excess t_k >= p_k with R_k = t_k - p_k >= 0 corresponds to
        adding R_k * (cos) where the extra term has <= 0 upper bound on each gadget, or directly
        putting corr_k >= p_k!): returns both forms cleanly.
    """
    K = len(t_target)
    t_fl = np.array([float(x) for x in t_target], dtype=np.float64)
    ks = np.arange(1, K + 1, dtype=np.float64)
    Nfft = 1 << 17
    tau = np.zeros(Nfft, dtype=np.float64)
    tau[1 : K + 1] = t_fl
    g = np.real(np.fft.rfft(tau))
    # 0.5 * a0_pad + sum t_k cos(k theta) > 0 => spectral target a0_spec = 2*max(0, -min(g)) + eps
    for pad in (1e-8, 1e-7, 1e-6, 1e-5, 1e-4):
        a0_half = max(0.0, -float(np.min(g))) + 0.5 * float(np.sum((ks**2) * t_fl)) * (math.pi / Nfft) ** 2 + pad
        # Notice: |sum q_j e^{ij theta}|^2 = sum q_j^2 + 2 sum_{k=1}^K (sum q_j q_{j+k}) cos(k theta)
        # To match t_k = sum q_j q_{j+k}, we factor (2 * a0_half) + 2 * sum t_k cos(k theta)!!
        try:
            q_real = spectral_factor_trig(2.0 * a0_half, t_fl)
        except ValueError:
            continue
        q_int = [int(round(float(x) * den_q)) for x in q_real]
        q_frac = [Fraction(x, den_q) for x in q_int]
        q0_sq = sum(x * x for x in q_frac)
        l1_err = Fraction(0)
        slack_sum = Fraction(0)
        all_ge = True
        for k in range(1, K + 1):
            corr_k = sum((q_frac[j] * q_frac[j + k] for j in range(K + 1 - k)), Fraction(0))
            diff = corr_k - t_target[k - 1]
            l1_err += abs(diff)
            if diff < 0:
                all_ge = False
            slack_sum += max(Fraction(0), diff)
        if slack_is_nonneg_only and not all_ge:
            # Try adding small positive pad to t_fl before factoring so corr_k >= t_target[k-1]
            t_try = t_fl + pad * 2.0
            try:
                q_real = spectral_factor_trig(2.0 * (a0_half + K * pad * 2.0), t_try)
            except ValueError:
                continue
            q_int = [int(round(float(x) * den_q)) for x in q_real]
            q_frac = [Fraction(x, den_q) for x in q_int]
            q0_sq = sum(x * x for x in q_frac)
            l1_err = Fraction(0)
            slack_sum = Fraction(0)
            all_ge = True
            for k in range(1, K + 1):
                corr_k = sum((q_frac[j] * q_frac[j + k] for j in range(K + 1 - k)), Fraction(0))
                diff = corr_k - t_target[k - 1]
                l1_err += abs(diff)
                if diff < 0:
                    all_ge = False
                slack_sum += max(Fraction(0), diff)
            if not all_ge:
                continue

        rhs_abs = Fraction(q0_sq, 2) + l1_err
        return {
            "K": K,
            "den_q": den_q,
            "q_int": q_int,
            "half_q0_sq": Fraction(q0_sq, 2),
            "l1_err": l1_err,
            "rhs_bound": rhs_abs,
            "slack_sum": slack_sum,
            "all_ge": all_ge,
        }
    return None


def verify_rup_lines(orig_clauses: Sequence[Sequence[int]], proof_lines: Iterable[str]) -> tuple[bool, int]:
    """
    Standalone direct-indexed 2-Watched-Literal (2WL) RUP/DRUP verifier with
    persistent root-level unit propagation and trail-reset BCP.
    Returns (derived_empty_clause, num_added_clauses).
    """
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

    def add_clause(lits_seq: Sequence[int]) -> None:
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

    def del_clause(lits_seq: Sequence[int]) -> None:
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

    def check_rup(lits: Sequence[int]) -> bool:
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


def totalizer_atmost(lits: Sequence[int], ub: int, top_id: int) -> tuple[list[list[int]], int]:
    """
    Deterministic pure-Python binary-tree totalizer encoding sum(lits) <= ub.
    Returns (clauses, new_top_id) so zero-shared-code verifiers reproduce identical CNF.
    """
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


def totalizer_atleast(lits: Sequence[int], lb: int, top_id: int) -> tuple[list[list[int]], int]:
    """Deterministic pure-Python binary-tree totalizer encoding sum(lits) >= lb."""
    if lb <= 0:
        return [], top_id
    n = len(lits)
    if lb > n:
        return [[]], top_id
    return totalizer_atmost([-int(x) for x in lits], n - lb, top_id)


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


if __name__ == "__main__":
    # Self-test all 4 components
    # 1. LP + Exact Farkas test: x0 + x1 >= 3, x0 + x1 <= 2, x >= 0
    A_ub = [[Fraction(1), Fraction(1)], [Fraction(-1), Fraction(-1)]]
    b_ub = [Fraction(2), Fraction(-3)]
    feas, res_lp, fcert = solve_lp_with_farkas(np.array([0.0, 0.0]), A_ub, b_ub, [], [])
    assert not feas and fcert is not None
    ok_f, val_f = verify_farkas_exact(A_ub, b_ub, [], [], fcert["y_ub"], fcert["y_eq"])
    assert ok_f and val_f < 0

    # 2. Max-Cut SDP Cholesky-Gershgorin self-test on K_4 (x^T Q x = 2 sum_{i<j} x_i x_j >= -4 => tr(D) >= 4? Wait: Q_ij = 1 off-diag => min x^T Q x on K_4 is (sum x)^2 - 4 >= -4!)
    Q_k4 = [[0 if i == j else 1 for j in range(4)] for i in range(4)]
    mc = certify_maxcut_sdp_exact(Q_k4)
    assert abs(mc["tr_D_cert_float"] - 4.0) < 1e-4

    # 3. Trig SOS self-test
    t_test = [Fraction(1, 2), Fraction(1, 4)]
    sos = certify_trig_sos_exact(t_test, slack_is_nonneg_only=False)
    assert sos is not None and sos["rhs_bound"] < Fraction(1)

    print("core_exact.py self-tests PASS:",
          "Farkas=", fcert["method"],
          "MaxCut K4 trD=", round(mc["tr_D_cert_float"], 6),
          "TrigSOS rhs=", float(sos["rhs_bound"]))
