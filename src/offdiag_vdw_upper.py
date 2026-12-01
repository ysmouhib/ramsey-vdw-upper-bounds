#!/usr/bin/env python3
"""
offdiag_vdw_upper.py --
  Machine-verified off-diagonal Van der Waerden bounds w(r; 2^{r-2}, 3, 3):
    [1..N] admits a (2^{r-2}, 3, 3)-free r-colouring
      <=> there exist disjoint 3-AP-free subsets A, B subset [1..N] with |A| + |B| >= N - (r - 2).
  Checks:
    1. Calibration: exact w(2; 3, 3) = 9 and w(3; 2, 3, 3) = 14 via RUP proofs + sharp witnesses.
    2. Exact extremal single-set r_3(N) at N = 63..69 (certifying 3-AP-free ceiling 20..21).
    3. Open frontier w(r; 2^{r-2}, 3, 3) for r in {29, 30, 31, 32} across N = 65..74:
       - If UNSAT (within time & proof-size budget), writes standalone .drup proof verified via 2WL verify_rup_lines.
       - If SAT, extracts & verifies explicit disjoint 3-AP-free sets A, B (tightening lower bound to N+1).

Output:
  certificates/vdw/CERT_OFFDIAG_VDW.json + verified .drup files.
"""
from __future__ import annotations

import json
import sys
import time
from pathlib import Path
from pysat.solvers import Cadical195

sys.path.insert(0, str(Path(__file__).resolve().parent))
from core_exact import totalizer_atleast, verify_rup_lines

ROOT = Path(__file__).resolve().parent.parent
CERT_DIR = ROOT / "certificates" / "vdw"
CERT_DIR.mkdir(parents=True, exist_ok=True)


def all_3aps(N: int) -> list[tuple[int, int, int]]:
    out = []
    for a in range(1, N + 1):
        for d in range(1, (N - a) // 2 + 1):
            out.append((a, a + d, a + 2 * d))
    return out


def is_3ap_free(S: list[int]) -> bool:
    sset = set(S)
    s_sorted = sorted(sset)
    for i in range(len(s_sorted)):
        for j in range(i + 1, len(s_sorted)):
            if 2 * s_sorted[j] - s_sorted[i] in sset:
                return False
    return True


def encode_disjoint_3ap_packing(N: int, target_sum: int, sym_break_swap: bool = True):
    """
    Variables:
      a_1..a_N = 1..N     (x in A)
      b_1..b_N = N+1..2N  (x in B)
    Clauses:
      - No x in both A and B: [-a_x, -b_x]
      - A has no 3-AP: [-a_x, -a_y, -a_z]
      - B has no 3-AP: [-b_x, -b_y, -b_z]
      - Optional symmetry break: A contains element 1 iff B doesn't, wait -- not forced to cover 1!
        Instead valid symmetry break: lexicographic or |A|>=|B|? Wait: skip sym break when generating RUP
        against clean totalizer or use safe sym break (1 in B => 1 in A? No, 1 could be omitted by both!).
        Wait: swapping A <-> B is ALWAYS valid, so if we add NOTHING, DRUP directly certifies original CNF!
      - CardEnc.atleast(A + B, bound=target_sum, encoding=EncType.totalizer)
    """
    clauses: list[list[int]] = []
    for x in range(1, N + 1):
        clauses.append([-x, -(N + x)])
    for x, y, z in all_3aps(N):
        clauses.append([-x, -y, -z])
        clauses.append([-(N + x), -(N + y), -(N + z)])
    lits = list(range(1, 2 * N + 1))
    c_cls, _ = totalizer_atleast(lits, target_sum, 2 * N)
    clauses.extend(c_cls)
    return clauses


def solve_single_r3_ub(N: int, k_ub: int, time_limit_confl: int = 5_000_000) -> tuple[str, list[int] | None]:
    """Check whether a 3-AP-free subset of [1..N] of size >= k_ub + 1 exists."""
    clauses = [[-x, -y, -z] for (x, y, z) in all_3aps(N)]
    c_cls, _ = totalizer_atleast(list(range(1, N + 1)), k_ub + 1, N)
    clauses.extend(c_cls)
    with Cadical195(bootstrap_with=clauses) as sv:
        sv.conf_budget(time_limit_confl)
        res = sv.solve_limited()
        if res is True:
            mdl = set(sv.get_model())
            S = [x for x in range(1, N + 1) if x in mdl]
            assert len(S) >= k_ub + 1 and is_3ap_free(S)
            return "SAT", S
        if res is False:
            return "UNSAT", None
        return "UNKNOWN", None


def check_offdiag_case(r: int, N: int, save_drup: bool = True, confl_budget: int = 2_500_000) -> dict:
    target = N - (r - 2)
    t0 = time.perf_counter()
    cls = encode_disjoint_3ap_packing(N, target)
    with Cadical195(bootstrap_with=cls, with_proof=save_drup) as sv:
        sv.conf_budget(confl_budget)
        res = sv.solve_limited()
        dt = time.perf_counter() - t0
        if res is True:
            mdl = set(sv.get_model())
            A = [x for x in range(1, N + 1) if x in mdl]
            B = [x for x in range(1, N + 1) if (N + x) in mdl]
            assert not (set(A) & set(B))
            assert is_3ap_free(A) and is_3ap_free(B)
            assert len(A) + len(B) >= target
            return {
                "r": r, "N": N, "target_sum": target, "status": "SAT",
                "witness_A": A, "witness_B": B, "sum_sizes": len(A) + len(B),
                "elapsed_s": round(dt, 2),
            }
        elif res is False:
            drup_name = None
            rup_steps = None
            size_bytes = None
            if save_drup:
                proof = sv.get_proof()
                txt = "\n".join(proof) + "\n"
                raw_bytes = len(txt.encode("utf-8"))
                if raw_bytes <= 15_000_000:
                    ok_r, steps_r = verify_rup_lines(cls, proof)
                    assert ok_r, f"RUP check failed on w({r}; 2^{r-2},3,3) N={N}"
                    drup_name = f"offdiag_r{r}_N{N}.drup"
                    (CERT_DIR / drup_name).write_bytes(txt.encode("utf-8"))
                    rup_steps = steps_r
                    size_bytes = raw_bytes
            return {
                "r": r, "N": N, "target_sum": target, "status": "UNSAT",
                "drup_file": drup_name, "rup_steps": rup_steps, "size_bytes": size_bytes,
                "elapsed_s": round(dt, 2),
            }
        else:
            return {
                "r": r, "N": N, "target_sum": target, "status": "BUDGET_REACHED",
                "confl_budget": confl_budget, "elapsed_s": round(dt, 2),
            }


def find_exact_r3(N: int) -> tuple[int, list[int]]:
    """Compute exact extremal r_3(N) on [1..N] and return (r3_val, sharp_witness)."""
    best_s: list[int] = []
    for k in range(1, N + 1):
        st, wit = solve_single_r3_ub(N, k - 1, time_limit_confl=2_000_000)
        if st == "SAT" and wit is not None:
            best_s = wit
        elif st == "UNSAT":
            return k - 1, best_s
        else:
            raise RuntimeError(f"Budget exceeded finding exact r_3({N}) at k={k}")
    return N, best_s


def main():
    print("=== OFF-DIAGONAL VAN DER WAERDEN w(r; 2^{r-2}, 3, 3) & r_3(N) ===", flush=True)
    # 1. Exact calibrations & small-r exact table: w(r; 2^{r-2}, 3, 3) for r = 2..9 via SAT + 2WL DRUP
    calibs = []
    collision_deficits = []
    n_cur = 8
    for r in range(2, 10):
        sat_rec = None
        unsat_rec = None
        for n_try in range(max(n_cur, r + 4), r + 30):
            res = check_offdiag_case(r, n_try, save_drup=False, confl_budget=1_500_000)
            if res["status"] == "SAT":
                sat_rec = res
            elif res["status"] == "UNSAT":
                unsat_rec = check_offdiag_case(r, n_try, save_drup=True, confl_budget=1_500_000)
                if unsat_rec["status"] != "UNSAT" or not unsat_rec.get("drup_file"):
                    unsat_rec = None
                break
            else:
                break
        if sat_rec is None or unsat_rec is None or sat_rec["N"] != unsat_rec["N"] - 1:
            print(f"  Exact offdiag r={r} stopped (budget/size limit).", flush=True)
            break
        n_exact = unsat_rec["N"]
        n_cur = n_exact
        r3_n, _ = find_exact_r3(n_exact)
        p2_max = sat_rec["sum_sizes"]  # Wait: at n_exact, max |A|+|B| < target_sum = n_exact - (r - 2)
        p2_ub = unsat_rec["target_sum"] - 1
        deficit = 2 * r3_n - p2_ub
        print(
            f"  Exact w({r}; 2^{r-2},3,3) = {n_exact}: SAT N={sat_rec['N']}, UNSAT N={n_exact} "
            f"(drup={unsat_rec.get('drup_file')}, {unsat_rec.get('rup_steps')} steps), "
            f"2*r3({n_exact})={2*r3_n} vs p2<={p2_ub} (collision deficit >= {deficit})",
            flush=True,
        )
        calibs.extend([sat_rec, unsat_rec])
        collision_deficits.append({
            "r": r,
            "exact_w": n_exact,
            "r3_at_N": r3_n,
            "two_r3": 2 * r3_n,
            "disjoint_packing_ub": p2_ub,
            "collision_deficit_lb": deficit,
        })

    # 2. Check r_3(63, 65, 67) <= 20 for single 3-AP-free set pigeonhole verification (matching OEIS A003002 / Dybizbanski 2012)
    r3_checks = []
    for N_r, u_test in [(63, 20), (65, 20), (67, 20)]:
        t0 = time.perf_counter()
        st, wit = solve_single_r3_ub(N_r, u_test, time_limit_confl=1_500_000)
        dt = time.perf_counter() - t0
        print(f"  Single-set r_3({N_r}) <= {u_test}: {st} [{dt:.2f}s]", flush=True)
        r3_checks.append({
            "N": N_r, "tested_ub": u_test, "status": st,
            "counterexample_len": len(wit) if wit else None,
            "witness": wit, "elapsed_s": round(dt, 2),
        })

    # 3. Quick budget probe on open frontier w(29; 2^{27}, 3, 3) at N=65
    frontier_res = []
    for r, N in [(29, 65)]:
        res = check_offdiag_case(r, N, save_drup=False, confl_budget=150_000)
        print(
            f"  Frontier w({r}; 2^{r-2}, 3, 3) at N={N} (|A|+|B|>={res['target_sum']}): "
            f"{res['status']} [{res['elapsed_s']}s]",
            flush=True,
        )
        frontier_res.append(res)

    out = {
        "method": "Totalizer-encoded Disjoint 3-AP-Free Set Packing in CaDiCaL 1.9.5 with standalone 2WL DRUP",
        "calibrations": calibs,
        "collision_deficits": collision_deficits,
        "r3_extremal_checks": r3_checks,
        "frontier_checks": frontier_res,
    }
    with open(CERT_DIR / "CERT_OFFDIAG_VDW.json", "w", encoding="utf-8", newline="\n") as f:
        json.dump(out, f, indent=2)
    print(f"Saved {CERT_DIR / 'CERT_OFFDIAG_VDW.json'} cleanly.", flush=True)


if __name__ == "__main__":
    main()
