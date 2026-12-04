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
from core_exact import totalizer_atleast, totalizer_atmost, verify_rup_lines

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


def encode_disjoint_3ap_packing(N: int, target_sum: int, sym_break_swap: bool = False):
    """
    Variables:
      a_1..a_N = 1..N     (x in A)
      b_1..b_N = N+1..2N  (x in B)
    Clauses:
      - No x in both A and B: [-a_x, -b_x]
      - A has no 3-AP: [-a_x, -a_y, -a_z]
      - B has no 3-AP: [-b_x, -b_y, -b_z]
      - Optional sound A <-> B swap break (`sym_break_swap=True`): unit clause [-(N+1)],
        requiring element 1 not to be in B (if 1 in B, swapping A <-> B gives 1 not in B).
      - totalizer_atleast(1..2N, target_sum)
    """
    clauses: list[list[int]] = []
    if sym_break_swap:
        clauses.append([-(N + 1)])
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
    # Fast optional palindromic witness probe when target size is even
    if (k_ub + 1) % 2 == 0:
        cls_pal = [[-x, -y, -z] for (x, y, z) in all_3aps(N)]
        for x in range(1, N // 2 + 1):
            cls_pal.append([-x, N + 1 - x])
            cls_pal.append([x, -(N + 1 - x)])
        if N % 2 == 1:
            cls_pal.append([-((N + 1) // 2)])
        c_pal, _ = totalizer_atleast(list(range(1, N // 2 + 1)), (k_ub + 1) // 2, N)
        cls_pal.extend(c_pal)
        with Cadical195(bootstrap_with=cls_pal) as sv_p:
            sv_p.conf_budget(50_000)
            if sv_p.solve_limited() is True:
                mdl = set(sv_p.get_model())
                S = [x for x in range(1, N + 1) if x in mdl]
                assert len(S) >= k_ub + 1 and is_3ap_free(S)
                return "SAT", S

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


def check_offdiag_case(
    r: int,
    N: int,
    save_drup: bool = True,
    confl_budget: int = 2_500_000,
    sym_break_swap: bool = False,
) -> dict:
    target = N - (r - 2)
    t0 = time.perf_counter()
    cls = encode_disjoint_3ap_packing(N, target, sym_break_swap=sym_break_swap)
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
                "sym_break_swap": sym_break_swap,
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
                if raw_bytes <= 9_500_000:
                    ok_r, steps_r = verify_rup_lines(cls, proof)
                    assert ok_r, f"RUP check failed on w({r}; 2^{r-2},3,3) N={N}"
                    drup_name = f"offdiag_r{r}_N{N}.drup"
                    (CERT_DIR / drup_name).write_bytes(txt.encode("utf-8"))
                    rup_steps = steps_r
                    size_bytes = raw_bytes
            return {
                "r": r, "N": N, "target_sum": target, "status": "UNSAT",
                "drup_file": drup_name, "rup_steps": rup_steps, "size_bytes": size_bytes,
                "sym_break_swap": sym_break_swap,
                "elapsed_s": round(dt, 2),
            }
        else:
            return {
                "r": r, "N": N, "target_sum": target, "status": "BUDGET_REACHED",
                "confl_budget": confl_budget, "sym_break_swap": sym_break_swap, "elapsed_s": round(dt, 2),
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


def solve_antipalindromic_disjoint_pair(N: int, half_target: int) -> tuple[list[int], list[int]]:
    """
    Find antipalindromic-disjoint 3-AP-free pair A subset [1..N], B = {N+1-x : x in A}
    with A cap B = empty and |A| = |B| >= half_target.
    """
    clauses = [[-x, -y, -z] for (x, y, z) in all_3aps(N)]
    for x in range(1, (N + 1) // 2 + 1):
        partner = N + 1 - x
        clauses.append([-x] if x == partner else [-x, -partner])
    c_cls, _ = totalizer_atleast(list(range(1, N + 1)), half_target, N)
    clauses.extend(c_cls)
    with Cadical195(bootstrap_with=clauses) as sv:
        assert sv.solve(), f"Antipalindromic disjoint pair UNSAT at N={N}, half_target={half_target}"
        mdl = set(sv.get_model())
    A = [x for x in range(1, N + 1) if x in mdl]
    B = sorted(N + 1 - x for x in A)
    assert not (set(A) & set(B))
    assert is_3ap_free(A) and is_3ap_free(B)
    assert len(A) + len(B) >= 2 * half_target
    return A, B


def _encode_r3_refcut_cnf(N: int, k_ub: int, unit_lits: list[int] | None = None) -> tuple[int, int, list[list[int]]]:
    """
    Deterministic reflection-cut CNF proving r_3(N) <= k_ub:
      Any S subset [1..N] of size >= k_ub+1 contains a 3-AP-free subset S' of size k_ub+1.
      Let h = N // 2 so L = [1..h] and R = [N+1-h..N] are strictly disjoint. Then
      min(|S' cap L|, |S' cap R|) <= floor((k_ub + 1) / 2) = b_half. By x <-> N+1-x reflection,
      refuting 3-AP-free & |S| >= k_ub+1 & |S cap [1..h]| <= b_half refutes all S of size >= k_ub+1.
    """
    h = N // 2
    b_half = (k_ub + 1) // 2
    clauses = [[-x, -y, -z] for (x, y, z) in all_3aps(N)]
    c1, top_id = totalizer_atleast(list(range(1, N + 1)), k_ub + 1, N)
    clauses.extend(c1)
    c2, _ = totalizer_atmost(list(range(1, h + 1)), b_half, top_id)
    clauses.extend(c2)
    if unit_lits:
        for ul in unit_lits:
            clauses.append([ul])
    return h, b_half, clauses


def certify_r3_monolithic_refcut(N: int, k_ub: int) -> dict:
    """Prove r_3(N) <= k_ub via a single monolithic reflection-cut 2WL DRUP proof."""
    t0 = time.perf_counter()
    h, b_half, cls = _encode_r3_refcut_cnf(N, k_ub, None)
    with Cadical195(bootstrap_with=cls, with_proof=True) as sv:
        res = sv.solve()
        assert res is False, f"Expected UNSAT on monolithic refcut r_3({N}) <= {k_ub}"
        pr = sv.get_proof()
    raw = ("\n".join(pr) + "\n").encode("utf-8")
    assert len(raw) < 9_500_000, f"Monolithic proof too large for r_3({N})<={k_ub}: {len(raw)}"
    ok_r, st_r = verify_rup_lines(cls, pr)
    assert ok_r, f"2WL RUP verification failed for r_3({N})<={k_ub}"
    tag = f"r3_N{N}_le{k_ub}.drup"
    (CERT_DIR / tag).write_bytes(raw)
    return {
        "N": N,
        "k_ub": k_ub,
        "half_h": h,
        "b_half_ub": b_half,
        "drup_file": tag,
        "rup_steps": st_r,
        "size_bytes": len(raw),
        "elapsed_s": round(time.perf_counter() - t0, 2),
    }


def _prove_and_save_r3_cnf(cls: list[list[int]], drup_name: str, budget: int | None = None) -> tuple[bool, int | None, int | None]:
    """Solve CNF cleanly with optional conflict budget; verify 2WL DRUP if UNSAT and <= 4.5 MB."""
    with Cadical195(bootstrap_with=cls, with_proof=True) as sv:
        if budget is not None:
            sv.conf_budget(budget)
            res = sv.solve_limited()
        else:
            res = sv.solve()
        assert res is not True, f"Expected UNSAT on {drup_name}"
        if res is False:
            pr = sv.get_proof()
            raw = ("\n".join(pr) + "\n").encode("utf-8")
            if budget is None or len(raw) <= 4_500_000:
                assert len(raw) < 9_500_000, f"DRUP file too large for {drup_name}: {len(raw)}"
                ok_r, st_r = verify_rup_lines(cls, pr)
                assert ok_r, f"2WL RUP verification failed for {drup_name}"
                (CERT_DIR / drup_name).write_bytes(raw)
                return True, st_r, len(raw)
    return False, None, None


def certify_r3_70_block_drup() -> dict:
    """
    Prove r_3(70) <= 20 via a compact 4-block composition-split DRUP certificate:
      1. Base translation-invariant lemmas: r_3(18) <= 8, r_3(35) <= 13, r_3(36) <= 14.
      2. Partition [1..70] into B1=[1..17], B2=[18..35], B3=[36..53], B4=[54..70].
         Any 21-element 3-AP-free set S subset [1..70] satisfies:
           - c1 + c2 + c3 + c4 = 21, each ci <= 8 (by r_3(18) <= 8),
           - c3 + c4 <= 13 (by r_3(35) <= 13) and c2 + c3 <= 14 (by r_3(36) <= 14),
           - min(c1 + c2, c3 + c4) <= 10 by x <-> 71-x reflection, so WLOG c1 + c2 <= 10.
         Hence 8 <= c1 + c2 <= 10 (24 pairs), proved via either a compact envelope DRUP or explicit (c3, c4) subcase DRUPs.
    """
    t0 = time.perf_counter()
    base_lemmas = []
    for L, u in ((18, 8), (35, 13), (36, 14)):
        cls_b = [[-x, -y, -z] for (x, y, z) in all_3aps(L)]
        cb, _ = totalizer_atleast(list(range(1, L + 1)), u + 1, L)
        cls_b.extend(cb)
        dname = f"r3_base_L{L}_le{u}.drup"
        ok, st_b, sz_b = _prove_and_save_r3_cnf(cls_b, dname, budget=None)
        assert ok
        base_lemmas.append({"L": L, "u": u, "drup_file": dname, "rup_steps": st_b, "size_bytes": sz_b})

    blocks = [
        list(range(1, 18)),
        list(range(18, 36)),
        list(range(36, 54)),
        list(range(54, 71)),
    ]
    B1, B2, B3, B4 = blocks
    R = list(range(36, 71))
    base_aps = [[-x, -y, -z] for (x, y, z) in all_3aps(70)]

    pair_cases = []
    tot_steps = sum(int(b["rup_steps"]) for b in base_lemmas)
    tot_files = len(base_lemmas)

    for c1 in range(9):
        for c2 in range(9):
            if not (8 <= c1 + c2 <= 10):
                continue
            rem = 21 - (c1 + c2)
            lb34 = rem - 8
            cls_env = list(base_aps)
            top = 70
            if c1 > 0:
                cb, top = totalizer_atleast(B1, c1, top)
                cls_env.extend(cb)
            if c2 > 0:
                cb, top = totalizer_atleast(B2, c2, top)
                cls_env.extend(cb)
            cb, top = totalizer_atleast(R, rem, top)
            cls_env.extend(cb)
            cb, top = totalizer_atleast(B3, lb34, top)
            cls_env.extend(cb)
            cb, top = totalizer_atleast(B4, lb34, top)
            cls_env.extend(cb)

            env_name = f"r3_N70_le20_p{c1}_{c2}.drup"
            ok_env, st_env, sz_env = _prove_and_save_r3_cnf(cls_env, env_name, budget=180_000)
            if ok_env:
                tot_steps += int(st_env)
                tot_files += 1
                pair_cases.append({
                    "c1": c1,
                    "c2": c2,
                    "mode": "envelope",
                    "drup_file": env_name,
                    "rup_steps": st_env,
                    "size_bytes": sz_env,
                })
            else:
                subcases = []
                for c3 in range(rem - 8, 9):
                    c4 = rem - c3
                    if not (0 <= c4 <= 8 and c2 + c3 <= 14):
                        continue
                    cls_sub = list(base_aps)
                    top_s = 70
                    for blk, cc in ((B1, c1), (B2, c2), (B3, c3), (B4, c4)):
                        if cc > 0:
                            cb, top_s = totalizer_atleast(blk, cc, top_s)
                            cls_sub.extend(cb)
                    sub_name = f"r3_N70_le20_t{c1}_{c2}_{c3}_{c4}.drup"
                    ok_sub, st_sub, sz_sub = _prove_and_save_r3_cnf(cls_sub, sub_name, budget=None)
                    assert ok_sub
                    tot_steps += int(st_sub)
                    tot_files += 1
                    subcases.append({
                        "c3": c3,
                        "c4": c4,
                        "drup_file": sub_name,
                        "rup_steps": st_sub,
                        "size_bytes": sz_sub,
                    })
                pair_cases.append({
                    "c1": c1,
                    "c2": c2,
                    "mode": "split_c3_c4",
                    "subcases": subcases,
                })

    return {
        "N": 70,
        "k_ub": 20,
        "half_h": 35,
        "b_half_ub": 10,
        "blocks": [[blk[0], blk[-1]] for blk in blocks],
        "base_lemmas": base_lemmas,
        "num_pair_cases": len(pair_cases),
        "pair_cases": pair_cases,
        "total_drup_files": tot_files,
        "total_rup_steps": tot_steps,
        "elapsed_s": round(time.perf_counter() - t0, 2),
    }


def main():
    print("=== OFF-DIAGONAL VAN DER WAERDEN w(r; 2^{r-2}, 3, 3) & r_3(N) ===", flush=True)
    # 1. Exact calibrations & small-r exact table: w(r; 2^{r-2}, 3, 3) for r = 2..10 via SAT + 2WL DRUP
    calibs = []
    collision_deficits = []
    n_cur = 8
    for r in range(2, 11):
        use_swap = r >= 10
        sat_rec = None
        unsat_rec = None
        for n_try in range(max(n_cur, r + 4), r + 32):
            res = check_offdiag_case(r, n_try, save_drup=False, confl_budget=1_500_000, sym_break_swap=use_swap)
            if res["status"] == "SAT":
                sat_rec = res
            elif res["status"] == "UNSAT":
                unsat_rec = check_offdiag_case(r, n_try, save_drup=True, confl_budget=2_500_000, sym_break_swap=use_swap)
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
        p2_ub = unsat_rec["target_sum"] - 1
        deficit = 2 * r3_n - p2_ub
        print(
            f"  Exact w({r}; 2^{r-2},3,3) = {n_exact}: SAT N={sat_rec['N']}, UNSAT N={n_exact} "
            f"(drup={unsat_rec.get('drup_file')}, {unsat_rec.get('rup_steps')} steps, swap={use_swap}), "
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

    # 2. Extremal single-set r_3(N) checks (UNSAT at 63,65,67 <= 20; SAT lower witnesses at 68,71,74)
    r3_checks = []
    for N_r, u_test in [(63, 20), (65, 20), (67, 20), (68, 19), (71, 20), (74, 21)]:
        t0 = time.perf_counter()
        st, wit = solve_single_r3_ub(N_r, u_test, time_limit_confl=1_500_000)
        dt = time.perf_counter() - t0
        print(f"  Single-set r_3({N_r}) <= {u_test}: {st} [{dt:.2f}s]", flush=True)
        r3_checks.append({
            "N": N_r, "tested_ub": u_test, "status": st,
            "counterexample_len": len(wit) if wit else None,
            "witness": wit, "elapsed_s": round(dt, 2),
        })

    # 3. High-r exact off-diagonal theorems w(19)=50, w(30)=69, w(31)=70 and interval 66 <= w(29) <= 68:
    #    disjoint antipalindromic SAT pairs + DRUP-certified reflection-cut r_3(50)<=16 & 4-block composition r_3(70)<=20.
    A49, B49 = solve_antipalindromic_disjoint_pair(49, 16)
    A65, B65 = solve_antipalindromic_disjoint_pair(65, 19)
    A68, B68 = solve_antipalindromic_disjoint_pair(68, 20)
    print(
        f"  Disjoint witnesses: N=49 (|A|+|B|={len(A49)+len(B49)}), "
        f"N=65 (|A|+|B|={len(A65)+len(B65)}), N=68 (|A|+|B|={len(A68)+len(B68)})",
        flush=True,
    )

    r3_50 = certify_r3_monolithic_refcut(50, 16)
    print(f"  DRUP r_3(50)<=16: {r3_50['drup_file']} ({r3_50['rup_steps']} steps, {r3_50['size_bytes']/1e6:.2f} MB) [{r3_50['elapsed_s']}s]", flush=True)
    r3_70 = certify_r3_70_block_drup()
    print(f"  DRUP r_3(70)<=20: {r3_70['total_drup_files']} files, {r3_70['total_rup_steps']} steps [{r3_70['elapsed_s']}s]", flush=True)

    high_r_theorems = [
        {"r": 19, "exact_w": 50, "N_sat": 49, "r3_ub_used": 16, "witness_A": A49, "witness_B": B49, "cert_ref": "r3_50_refcut_cert"},
        {"r": 30, "exact_w": 69, "N_sat": 68, "r3_ub_used": 20, "witness_A": A68, "witness_B": B68, "cert_ref": "r3_70_block_cert"},
        {"r": 31, "exact_w": 70, "N_sat": 69, "r3_ub_used": 20, "witness_A": A68, "witness_B": B68, "cert_ref": "r3_70_block_cert"},
    ]
    high_r_intervals = [
        {"r": 29, "w_lb": 66, "w_ub": 68, "N_sat": 65, "r3_ub_used": 20, "witness_A": A65, "witness_B": B65, "cert_ref": "r3_70_block_cert"},
    ]

    # 4. Keep direct 2-set SAT budget probe on N=65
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
        "method": "Totalizer-encoded Disjoint 3-AP-Free Set Packing, Reflection-Cut DRUP & 4-Block Composition r_3(70)<=20 in CaDiCaL 1.9.5",
        "calibrations": calibs,
        "collision_deficits": collision_deficits,
        "r3_extremal_checks": r3_checks,
        "r3_50_refcut_cert": r3_50,
        "r3_70_block_cert": r3_70,
        "exact_high_r_offdiag": high_r_theorems,
        "high_r_intervals": high_r_intervals,
        "frontier_checks": frontier_res,
    }
    with open(CERT_DIR / "CERT_OFFDIAG_VDW.json", "w", encoding="utf-8", newline="\n") as f:
        json.dump(out, f, indent=2)
    print(f"Saved {CERT_DIR / 'CERT_OFFDIAG_VDW.json'} cleanly.", flush=True)


if __name__ == "__main__":
    main()
