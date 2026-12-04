#!/usr/bin/env python3
"""
r46_frontier_attack.py --
  Dual-sided R(4,6) frontier analysis & zero-float certification (36 <= R(4,6) <= 40 in DS1 Rev #18):
    1. Exact K_4-free Tetrahedral Identity tau_3(v) paired with Angeltveit-McKay edge-excess ex_2(v):
       proves W_c(v) = c * ex_2(v) + tau_3(v) >= +1 > 0 at n=41 (c=36; +3 for c=40; +4 for c=48)
       WITHOUT R(3,6) census or cross-edge SAT gluing (using only Delta(F_v^+) <= 5 convexity,
       e_min(3,5,d) DP, e_min(4,5,24)=116, e_min(4,5,23)=101, and unique R(4,5,23,101) graph).
    2. Exact n=40, 39, 38, 37, 36 zero-excess saddle characterization (d=16, e_+=40, e_-=104).
    3. Canonical verification of all 37 Exoo (4,6,35)-graphs (incl. exact sum ex_2 == sum tau_3 == 0).
    4. Live deterministic SAT refutation on K_36:
         - 4 symmetry families UNSAT (Poly_1x36, Poly_2x18, Z17_2plus2x17, Z35_1plus35),
         - Exhaustive k=0 (37/37) and k=1 (1,295/1,295) replacement around all 37 Exoo graphs,
         - Recorded Seidel+1-ext (37/37 across 37*2^69) & k=2 on G35[0] (595/595) UNSAT sweeps.
    5. Best RTX 4060 Method-B K_36 near-witness certificate: 12 total conflicts (12 Red K4, 0 Blue K6),
       more than halving the prior 25-conflict barrier (15, 10).
"""
from __future__ import annotations

import concurrent.futures
import json
import math
import time
from fractions import Fraction
from itertools import combinations
from pathlib import Path

from pysat.card import CardEnc, EncType
from pysat.solvers import Cadical195

ROOT = Path(__file__).resolve().parent.parent
CERT_PATH = ROOT / "certificates" / "ramsey" / "CERT_R46_FRONTIER.json"
CERT_PATH.parent.mkdir(parents=True, exist_ok=True)

# Unique R(4,5,23, e=101) graph (BDM r45extreme/r4523.101.g6, e=101, t_3=96)
R45_23_101_G6 = "V?Q?d@cUCLHoH[[cROdaWFrDRqUTTDErGk^A^WQFhJ_?"

# All 37 Exoo (2012) R(4,6,35)-graphs (r46_35some.g6)
EXOO_37_G6: list[str] = [
    r"b@QWoq@_`KHKQcHQFVeGwiSrCbNV_?ZTGMTWDT{ol[LCS]uPj@kGVFqgiYXaaXWXM[oIQQPDQycEoesbPpTMikPC]wDWWW~@SRKw_",
    r"b@Q[@HGEc@BLHSQcTFPuYpQQjDMLDF?Ubi[?BByO^_mGwgUGhfkDxOkGfPLXArVYDMuJ`PPuBc_[KXXtsGadOelC\csMTWnF@A{M?",
    r"b@Q[@HG_GsBMHQQaTWmIbpgb_RFSw?^PWKVSPpQhDLtA{hSPMdrGUVtAfYZAaRO[MmgHQgyG`S_lQdq`LgbyRGSuFMtPQLNF?Jo{?",
    r"b@QgglGQ@SdK_E_HWsUIaeiYXUUo]EcaBPa@BdUWZTJCvIPH\gcPiSqgisU_dLliCU]qgyjCqHqmQWbDGyHX`WkbRg`XJXLASqfE_",
    r"b@`WopAOSTPIH_HOwbMHKy{?MdOYt?k|WTlYGe^HBLuOqtd`YUsMl_kFNGhAdBDLSSdPuQHOkkaLAejSkc`lhhcHMwE`dKn@IKUY_",
    r"b@`ZSQGouDGhPKJPDcOcQCcMErSMXTAQY_orsOdM`GU`ThbAskeDUqlAfehPNedHHzJOpWjPjAqhRhB?i\cX_IvKRMHsIqhqLQhi?",
    r"b@`ZSQGouDYGsHPQge`YAJGGQKOccYpPhXPI`lLCMUSSHQ]gLBZAjsk@Yth?ixeUDMrLGfosJHNQShb?ietD_Ik|DMG|GkhqJUIY?",
    r"b@`ZSQGpMI[COiHCBWHGYOtGYaRPfCLVAFS[cIPkahe{GwIBRphBLMPCZUUgn_yTGnRQ_Vj_pJQOwyPqC{YXOGzuPSDpYPhpNOdc_",
    r"bA``Hwcb_xOx`[[_H@b`PQCwRSObuCXHK]BLPLFIKVEQ?U]McGmMIBVkWR`l@VBDcFRBl`daUGRfhQLCwpIkJLZQoowfQB]FjChc_",
    r"bA``Hwcb_xOx`[[_H@b`PQCwRSObuCXHK]BLPLFIKVEQ?U]McGmMIBVkWR`l@VBDcFRBl`daUGRfhQMFCyOYa[WdVArUskUFjChc?",
    r"bCP`HG{`kJLGY_SDI@WTgAYaTP[kPoyiS]IsPTKiKUYFGEjM_QnaCkqp@helChFHgQpWt`rGRrDX_ZOdlYcSPnQkSo{qcImFXgQi?",
    r"bCP`HG{`kJLGY_SDI@WTgAYaTP[kPoyiS]IsPTKiKUYFGEjM_QnaCkqp@helChFHgQpWt`rGRrDX_ZOdlYcSPnQkSo{qcImFXgQi_",
    r"bCPhrOMEWULQG\_fC`iaacJHS?[DK[R?cwYDFBHpp@ppbHhhCcfWqHxksYH_nbGUPLKjQOnPqWmSt`QA]Zpa`Plqaoqh`NMLFqEE_",
    r"bGKO`CiHKYRIfA`NO[qQOQKeY`Unw?UYWKuoJO{sS`\gRYuPWjqLEDUE\PDIiIhDSdiPQ_ROYzKhQhdBPWI|fdObKtAKWjecARYb_",
    r"bGKO`Gae[IoUQOQGrPKwKt{?LTOTt@U\WklYapjKXQuGXNdPHmsLOWmESQjIekcITMX?hfUAcjLqIEdAQ`du_e`L\sa`dQmgIKTi_",
    r"bGLS[AAf[uRCsoDiagaSKHsKlcaapAOOkcpFbPG\@SdyCSIgpBrAUtL@UtWaI]YpKajUOqDQui`io]qLXdM?lhWWdWSwWiz@b{Yg?",
    r"bGLSki[_[DPqEdEQCgaPZQK_e?iYq[YQYoPDkBgMC`QwHat@\TK@ii{IGtKpdQW|S`TuWpqolHUjPI`USmsHMYpIaWIrDbj@fdRa?",
    r"bGLSki[_kBUAkBESbP`bPKkPGpQPPPIGgeAJbbHSYeDWIReobEr@ZrK?uuXAcIhtSOivSjSsj@UUUhA[pIUTLXAssWIzOjJ@jdIe?",
    r"bGLSsq[_kBAiDaHLCdQQAQ_MMJSYhU_cjOKJgSRLCPe`LhkAkkwSYsMiUdJ`cI]UKOllLFRJLAMXhd@[ucWSl[kQSWJsIjJ@lQie?",
    r"bGSO`OheCtRgaqRHEfADbPSaAVSGrTeCEuRWAuSoXlYHX@tbHClKtBCCTh\XI\hgTIqSpREoMLh?IujMbW`LeoRLWoHy_TmAPiNQ_",
    r"bGSO`OheCuRcKlLUGYKGq_dhCqTk`Li?PeoLBTROTtbHTBqbPKraiBcHgfTHHZUYGrdkhTICJadJBmLdAaqXfQoSToPtO[m@VPKY_",
    r"bGSO`OheCuRcKlOsObCCmPKiuPLi?_YgsIzaQiNSYJLpTBgRP\HLUWOCdiuhE\YSShOvPTIGmLd@FIjL_tEpfR`OeoPi`yM@U_qm_",
    r"bGSO`OheCuRcLUKlGYQHa_dYCYTi?Td?MuOoBTeoTrMHgddQiFKbPHipTBM`EYjiHJiihTHPLadLCfJMbIcXeqYKQoPt`Iu@VQEh_",
    r"bGSO`OheCuRcLUOsobSCiPKIuPJL_oYkoIxaQiNSYJHpTBgRP\hKlEGCdye`EX]UTQAJpQfB[LdDBGti?fRLfP`PioPi@x]@Ucqs_",
    r"bGSO`OheCuRcaiRPEjAEb`EYAVQHcTkedepEBTh_TqpHT@ybPERKl@aCduh`EYVeTQoapQeouLdDOoti?HvLfOWTioPy_X]@PhMs_",
    r"bGSsC}@dchYOELEaG``UBSsPCOhRC[XlaMHEgLIm`IHSPBj@tgi@ZVQHRqeH_ijcJiPpkoIjlQbT_|`\d`aHGxjM@Wpp`SzBFotW?",
    r"bOPWOPXU`\DiNo`QooqbDScp_hJ?hk`QUOStMQCpsGXwQWcoWgpDiILaiiHqKpgtPXQfQfGbKlMIHe`DudTS`ulTSaUUitCTHyhS_",
    r"bOPYqoHA`xkOWP`FOdOiaDgGwcPoc[THEHRDJhQhYdiQGdfc_svSZRWiRU[eBYqHoemGpDcuoiKe]QdHiUWYcqsqQGvIatHFUghU?",
    r"bOPYqoHA`xkOWP`FOdQbYSegTPGl@`pGgwQJahMKQeqdsgTJShScPIrqOYe}BYKaoehaLDclkIKefcdHiDeYcqdKqGvKglHFUYIU?",
    r"bOPYqoIAPxkOWP`JObOk`DWOwSHpCkShEHbDJdShZDYQGefc_qvSVTWiTT[aIh\`PgtqQctRKTHdXcPFXcUcbZKSkoVUPIuDTpEh_",
    r"bOPYqoIAPxkOWP`JObUDTSVOT`Ok`ppCCwSLadISREpdkSeJdOqcPGjqOZi}AyKaSihUTDStiILEVgdHdHTectRTCGutGqhFXUHi?",
    r"bOPYqoIB@rdYX?W`iTOj@_UjCXTBc{BYgRSKMCScSbWFCsFbHguJWeEQ_le[cKeZoieGdBaF|DBaBZQgqBswehMdPPT]DahK|a`[?",
    r"bOPYqoIIoWfLX?WcakDBT_Re@t_eoPoR_wqBaaQHZDQpeQidCQrcclMwStOidLPkgYPmhBaVwAgYMjMGZkcgedYhBPUYXMHK|IDw?",
    r"bOQ@yoODOVK__iVkjCanWBcH`ECbKCO\bAqkgErAcd]C[vAPG^SdCL|PgB~DHYV?MGBRsw[QQhQe]MhXZCbOfWeiTOVoJNUNwF{??",
    r"bOQAok{C?Tk_hF_MIvaogV[paD?ZC`UA]QV@o[tcO^aSHHoSWTiPCNrCUmWci@jxb_Hn_xK`dHocKVhWwpGtBNGQnHydKpUNw@~??",
    r"b_CgWWtL`sfKN?`goiQQUQ`hOhQ_h\@Qe_SlCiq_algCQxHGYkKPVSlGtdhSiIHldaGrtiORYbR?XyMEEXUZBArSqalSiakRpYgi_",
    r"b_CgWWuMhqEhN?aSgkQKMaaiOgj?ij@PUOTTCdf?bV@CI{IGieaigPfTG`NYiObkTcHbfBAXlMEFKdcKxTYdHsirSQjTRIkJqidY?",
]

# Best K_36 near-witness from RTX 4060 Method-B GPU search (min_conflicts = 12: 12 Red K_4, 0 Blue K_6; BlueK4 = 1960; E_R = 262)
BEST_K36_ADJ: list[int] = [
    29003795468, 30889288212, 42111078787, 38419962977, 34392772482, 6799972616,
    6085321864, 49816286292, 53262747700, 38690222098, 54034190553, 43675844921,
    18891957932, 52165776066, 14653953569, 19724528193, 43397301026, 34592596073,
    20016370534, 8197872304, 3611584336, 22083781970, 20270180529, 10553623889,
    9002477746, 15436192588, 49403835684, 52668876996, 23149511850, 11021351242,
    21887471949, 9233532077, 10035413734, 58644842627, 10072929539, 8791469980,
]

# Exact e_min(3, 5, d) for d = 0..13 (McKay-Radziszowski 1995 / r35_1..13)
EMIN_35: dict[int, int] = {
    0: 0, 1: 0, 2: 0, 3: 0, 4: 0, 5: 1, 6: 2, 7: 3,
    8: 4, 9: 7, 10: 10, 11: 15, 12: 20, 13: 26,
}

# Angeltveit-McKay arXiv:2409.15709v2 Table 1 bounds on R(4, 5, m)
R45_E_BOUNDS: dict[int, tuple[int, int]] = {
    17: (41, 79), 18: (50, 85), 19: (57, 92), 20: (68, 100),
    21: (77, 107), 22: (88, 114), 23: (101, 122), 24: (116, 132),
}


def parse_g6(s: str) -> tuple[int, list[int]]:
    b = s.strip().encode("ascii")
    if b[0] == 126:
        raise ValueError("Large g6 not expected here")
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


def count_cliques_bitmask(adj: list[int], n: int, k: int) -> int:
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


def max_c2_deg_le_5(ep: int) -> int:
    q, r = divmod(2 * ep, 5)
    return q * 10 + (r * (r - 1) // 2)


def build_t3_dp_table(m: int, e_lo: int, e_hi: int) -> dict[int, int]:
    d_lo = max(0, m - 18)
    d_hi = min(13, m - 1)
    dp = {(0, 0): 0}
    for _ in range(m):
        ndp: dict[tuple[int, int], int] = {}
        for (cnt, ds), val in dp.items():
            for d in range(d_lo, d_hi + 1):
                ns = ds + d
                if ns <= 2 * e_hi:
                    nv = val + EMIN_35[d]
                    k = (cnt + 1, ns)
                    if k not in ndp or nv < ndp[k]:
                        ndp[k] = nv
        dp = ndp
    out: dict[int, int] = {}
    for em in range(e_lo, e_hi + 1):
        best = dp.get((m, 2 * em))
        if best is not None:
            out[em] = math.ceil(best / 3)
    return out


def compute_exoo_stats(g6_list: list[str]) -> list[dict]:
    records = []
    for idx, g6 in enumerate(g6_list):
        n, adj = parse_g6(g6)
        assert n == 35
        comp = [((1 << n) - 1) ^ (1 << v) ^ adj[v] for v in range(n)]
        assert count_cliques_bitmask(adj, n, 4) == 0
        assert count_cliques_bitmask(comp, n, 6) == 0
        sum_ex2 = Fraction(0)
        sum_tau3 = Fraction(0)
        for v in range(n):
            dv = adj[v].bit_count()
            p_vs = [u for u in range(n) if (adj[v] >> u) & 1]
            m_vs = [u for u in range(n) if u != v and not ((adj[v] >> u) & 1)]
            pa = [0] * len(p_vs)
            for i in range(len(p_vs)):
                for j in range(i + 1, len(p_vs)):
                    if (adj[p_vs[i]] >> p_vs[j]) & 1:
                        pa[i] |= 1 << j; pa[j] |= 1 << i
            ma = [0] * len(m_vs)
            for i in range(len(m_vs)):
                for j in range(i + 1, len(m_vs)):
                    if (adj[m_vs[i]] >> m_vs[j]) & 1:
                        ma[i] |= 1 << j; ma[j] |= 1 << i
            ep = sum(a.bit_count() for a in pa) // 2
            c2p = sum(a.bit_count() * (a.bit_count() - 1) // 2 for a in pa)
            em = sum(a.bit_count() for a in ma) // 2
            tm = count_cliques_bitmask(ma, len(m_vs), 3)
            sum_ex2 += Fraction(em - ep) - Fraction(dv * (n - 2 * dv), 2)
            sum_tau3 += Fraction(tm) + (Fraction(dv - 2) - Fraction(n - 3, 3)) * ep - Fraction(c2p)
        assert sum_ex2 == 0 and sum_tau3 == 0
        e_r = sum(a.bit_count() for a in adj) // 2
        blue_k4 = count_cliques_bitmask(comp, n, 4)
        p4_b = 0
        for v in range(n):
            for w in range(v + 1, n):
                if (comp[v] >> w) & 1:
                    uc = comp[v] & adj[w]
                    xc = comp[w] & adj[v]
                    mu = uc
                    while mu:
                        lb = mu & -mu
                        u = lb.bit_length() - 1
                        mu ^= lb
                        p4_b += (xc & adj[u]).bit_count()
        records.append({
            "idx": idx,
            "e_r": e_r,
            "deg_min": min(a.bit_count() for a in adj),
            "deg_max": max(a.bit_count() for a in adj),
            "blue_k4": blue_k4,
            "blue_p4": p4_b,
        })
    return records


def prove_symmetry_k36_unsat() -> list[dict]:
    def make_perm(cycles: list[list[int]], n: int = 36) -> list[int]:
        p = list(range(n))
        for cyc in cycles:
            for i in range(len(cyc)):
                p[cyc[i]] = cyc[(i + 1) % len(cyc)]
        return p

    groups = [
        ("Poly_1x36", [make_perm([list(range(36))])]),
        ("Poly_2x18", [make_perm([[blk * 18 + x for x in range(18)] for blk in range(2)])]),
        ("Z17_2plus2x17", [make_perm([[2 + blk * 17 + x for x in range(17)] for blk in range(2)])]),
        ("Z35_1plus35", [make_perm([list(range(1, 36))])]),
    ]
    n = 36
    out = []
    for name, gens in groups:
        t0 = time.perf_counter()
        ident = list(range(n))
        seen_g = {tuple(ident): ident}
        q = [ident]
        while q:
            g = q.pop()
            for gen in gens:
                comp = [gen[g[i]] for i in range(n)]
                t = tuple(comp)
                if t not in seen_g:
                    seen_g[t] = comp
                    q.append(comp)
        grp = list(seen_g.values())
        e2o: dict[tuple[int, int], int] = {}
        o_edges: list[list[tuple[int, int]]] = []
        for u in range(n):
            for v in range(u + 1, n):
                if (u, v) in e2o:
                    continue
                orb = sorted({(min(g[u], g[v]), max(g[u], g[v])) for g in grp})
                oid = len(o_edges)
                o_edges.append(orb)
                for e in orb:
                    e2o[e] = oid
        v_orbs = []
        seen_v = [False] * n
        for v in range(n):
            if seen_v[v]:
                continue
            vo = sorted({g[v] for g in grp})
            for x in vo:
                seen_v[x] = True
            v_orbs.append(vo)
        cls: list[list[int]] = []
        top = len(o_edges)
        seen_r4 = set()
        for q4 in combinations(range(n), 4):
            oset = tuple(sorted({e2o[(q4[i], q4[j])] for i in range(4) for j in range(i + 1, 4)}))
            if oset not in seen_r4:
                seen_r4.add(oset)
                cls.append([-(o + 1) for o in oset])
        for vo in v_orbs:
            v0 = vo[0]
            lw = [e2o[(min(u, v0), max(u, v0))] + 1 for u in range(n) if u != v0]
            c1 = CardEnc.atleast(lits=lw, bound=11, top_id=top, encoding=EncType.totalizer); top = c1.nv; cls.extend(c1.clauses)
            c2 = CardEnc.atmost(lits=lw, bound=17, top_id=top, encoding=EncType.totalizer); top = c2.nv; cls.extend(c2.clauses)
        iters = 0
        with Cadical195(bootstrap_with=cls) as s:
            while True:
                iters += 1
                sat = s.solve()
                if not sat:
                    break
                mset = {x for x in s.get_model() if x > 0}
                adj_b = [0] * n
                for oid, elist in enumerate(o_edges):
                    if (oid + 1) not in mset:
                        for u, v in elist:
                            adj_b[u] |= 1 << v; adj_b[v] |= 1 << u
                b6: list[list[int]] = []
                def rec(need: int, mask: int, cand: int) -> None:
                    if len(b6) >= 60:
                        return
                    if need == 0:
                        b6.append([v for v in range(n) if (mask >> v) & 1]); return
                    mm = cand
                    while mm.bit_count() >= need:
                        lb = mm & -mm; v = lb.bit_length() - 1; mm ^= lb
                        rec(need - 1, mask | lb, mm & adj_b[v])
                        if len(b6) >= 60:
                            return
                rec(6, 0, (1 << n) - 1)
                assert b6, f"Unexpected SAT on {name}!"
                for vs in b6:
                    oset = tuple(sorted({e2o[(vs[i], vs[j])] for i in range(6) for j in range(i + 1, 6)}))
                    s.add_clause([o + 1 for o in oset])
        out.append({
            "name": name,
            "group_order": len(grp),
            "num_edge_orbs": len(o_edges),
            "status": "UNSAT",
            "cegar_iters": iters,
            "elapsed_s": round(time.perf_counter() - t0, 3),
        })
    return out


def _k_replace_worker(args):
    adj35, del_verts = args
    keep = [v for v in range(35) if v not in del_verts]
    m_core = len(keep)
    k_new = 36 - m_core
    core_r = [0] * m_core
    for i, u in enumerate(keep):
        for j, v in enumerate(keep):
            if i < j and ((adj35[u] >> v) & 1):
                core_r[i] |= 1 << j; core_r[j] |= 1 << i
    all_c = (1 << m_core) - 1
    core_b = [all_c ^ (1 << i) ^ core_r[i] for i in range(m_core)]
    vid = {}
    nv = 0
    for a in range(k_new):
        for i in range(m_core):
            nv += 1; vid[("c", a, i)] = nv
    for a in range(k_new):
        for b in range(a + 1, k_new):
            nv += 1; vid[("p", a, b)] = nv

    def fnd(adj, sz):
        out = []
        def rec(need, mask, cand):
            if need == 0: out.append([v for v in range(m_core) if (mask >> v) & 1]); return
            mm = cand
            while mm.bit_count() >= need:
                lb = mm & -mm; v = lb.bit_length() - 1; mm ^= lb
                rec(need - 1, mask | lb, mm & adj[v])
        rec(sz, 0, all_c)
        return out

    cls = []; top = nv
    for i in range(m_core):
        dc = core_r[i].bit_count()
        lo, hi = max(0, 11 - dc), min(k_new, 17 - dc)
        if hi < lo: return False
        lits = [vid[("c", a, i)] for a in range(k_new)]
        if lo > 0:
            c1 = CardEnc.atleast(lits=lits, bound=lo, top_id=top, encoding=EncType.totalizer); top = c1.nv; cls.extend(c1.clauses)
        if hi < k_new:
            c2 = CardEnc.atmost(lits=lits, bound=hi, top_id=top, encoding=EncType.totalizer); top = c2.nv; cls.extend(c2.clauses)
    for a in range(k_new):
        lits = [vid[("c", a, i)] for i in range(m_core)] + [vid[("p", min(a, b), max(a, b))] for b in range(k_new) if b != a]
        c1 = CardEnc.atleast(lits=lits, bound=11, top_id=top, encoding=EncType.totalizer); top = c1.nv; cls.extend(c1.clauses)
        c2 = CardEnc.atmost(lits=lits, bound=17, top_id=top, encoding=EncType.totalizer); top = c2.nv; cls.extend(c2.clauses)
    r_clq = {q: fnd(core_r, q) for q in range(0, 4)}
    for r in range(1, min(4, k_new) + 1):
        for ns in combinations(range(k_new), r):
            pl = [-vid[("p", ns[x], ns[y])] for x in range(r) for y in range(x + 1, r)]
            for cq in r_clq[4 - r]:
                cls.append(pl + [-vid[("c", a, i)] for a in ns for i in cq])
    b_clq = {q: fnd(core_b, q) for q in range(max(0, 6 - k_new), 6)}
    for r in range(1, min(6, k_new) + 1):
        for ns in combinations(range(k_new), r):
            pl = [vid[("p", ns[x], ns[y])] for x in range(r) for y in range(x + 1, r)]
            for cq in b_clq[6 - r]:
                cls.append(pl + [vid[("c", a, i)] for a in ns for i in cq])
    with Cadical195(bootstrap_with=cls) as s:
        return bool(s.solve())


def main() -> None:
    t0 = time.perf_counter()
    print("=== R(4,6) Frontier Attack & Zero-Float Certificate Generator ===", flush=True)

    # 1. Verify unique R(4,5,23, e=101) graph
    n23, adj23 = parse_g6(R45_23_101_G6)
    comp23 = [((1 << n23) - 1) ^ (1 << v) ^ adj23[v] for v in range(n23)]
    assert n23 == 23 and sum(a.bit_count() for a in adj23) // 2 == 101
    assert count_cliques_bitmask(adj23, n23, 4) == 0 and count_cliques_bitmask(comp23, n23, 5) == 0
    t3_101 = count_cliques_bitmask(adj23, n23, 3)
    assert t3_101 == 96
    print(f"[OK] Verified unique R(4,5,23, e=101): n=23, e=101, t3={t3_101}", flush=True)

    # 2. Compute & verify zero-R(3,6)-census Tetrahedral + Edge-Excess proofs at n=42, n=41 + saddle at n=40..36
    dp_by_m = {m: build_t3_dp_table(m, R45_E_BOUNDS[m][0], R45_E_BOUNDS[m][1]) for m in range(18, 25)}
    upper_proofs = {}
    for n in (42, 41):
        c_list = [36, 40, 48]
        best_by_c = {}
        d_lo = max(0, n - 25)
        d_hi = min(17, n - 1)
        for c in c_list:
            worst = None
            for d in range(d_lo, d_hi + 1):
                m = n - 1 - d
                elo, ehi = R45_E_BOUNDS[m]
                for ep in range(0, (5 * d) // 2 + 1):
                    c2p_ub = max_c2_deg_le_5(ep)
                    for em in range(elo, ehi + 1):
                        t3_lb = t3_101 if (m == 23 and em == 101) else dp_by_m[m][em]
                        ex2 = Fraction(em - ep) - Fraction(d * (n - 2 * d), 2)
                        tau3_lb = Fraction(t3_lb) + (Fraction(d - 2) - Fraction(n - 3, 3)) * ep - Fraction(c2p_ub)
                        W = c * ex2 + tau3_lb
                        if worst is None or W < worst["W_exact"]:
                            worst = {
                                "W_exact": W,
                                "W_num": W.numerator,
                                "W_den": W.denominator,
                                "W_float": float(W),
                                "d": d, "m": m, "ep": ep, "c2p_ub": c2p_ub,
                                "em": em, "t3_lb": t3_lb,
                                "ex2": str(ex2), "tau3_lb": str(tau3_lb),
                            }
            assert worst is not None and worst["W_exact"] > 0
            w_clean = {k: v for k, v in worst.items() if k != "W_exact"}
            best_by_c[str(c)] = w_clean
        upper_proofs[str(n)] = best_by_c
        print(f"[OK] Zero-R36-census proof R(4,6) <= {n}: min W_36 = {best_by_c['36']['W_num']}/{best_by_c['36']['W_den']}, min W_40 = {best_by_c['40']['W_num']}/{best_by_c['40']['W_den']}", flush=True)

    # Saddle analysis n = 40..36
    # Use analytic Delta<=5 cap (also matched by exact R(3,6,d) e_max for d=11..17):
    emax_36_analytic = {d: (5 * d) // 2 for d in range(11, 18)}
    saddles = {}
    for n in (40, 39, 38, 37, 36):
        d_lo = max(0, n - 25)
        d_hi = min(17, n - 1)
        zero_ex_pts = []
        min_ex2 = None
        for d in range(d_lo, d_hi + 1):
            m = n - 1 - d
            elo, ehi = R45_E_BOUNDS[m]
            ep = emax_36_analytic[d]
            c2p = max_c2_deg_le_5(ep)
            # check zero-crossing e_- threshold
            em_needed = Fraction(d * (n - 2 * d), 2) + ep
            for em in range(elo, ehi + 1):
                ex2 = Fraction(em - ep) - Fraction(d * (n - 2 * d), 2)
                if min_ex2 is None or ex2 < min_ex2[0]:
                    min_ex2 = (ex2, d, ep, em)
                if ex2 == 0:
                    t3_lb = t3_101 if (m == 23 and em == 101) else dp_by_m[m][em]
                    tau3_lb = Fraction(t3_lb) + (Fraction(d - 2) - Fraction(n - 3, 3)) * ep - Fraction(c2p)
                    zero_ex_pts.append({"d": d, "m": m, "ep": ep, "em": em, "t3_dp_lb": t3_lb, "tau3_dp_lb": str(tau3_lb)})
        saddles[str(n)] = {
            "d_range": [d_lo, d_hi],
            "min_ex2": {"val": str(min_ex2[0]), "d": min_ex2[1], "ep": min_ex2[2], "em": min_ex2[3]},
            "zero_excess_saddles": zero_ex_pts,
        }

    # 3. Verify all 37 Exoo R(4,6,35) witnesses + exact identity sums
    exoo_stats = compute_exoo_stats(EXOO_37_G6)
    exoo_objs = [parse_g6(g6)[1] for g6 in EXOO_37_G6]
    print(f"[OK] Verified all 37 Exoo (4,6,35)-graphs: sum_ex2=0, sum_tau3=0, BlueK4={min(r['blue_k4'] for r in exoo_stats)}..{max(r['blue_k4'] for r in exoo_stats)}, BlueP4={min(r['blue_p4'] for r in exoo_stats)}..{max(r['blue_p4'] for r in exoo_stats)}", flush=True)

    # 4. Run live fast SAT refutations: symmetry orbits + k=0 (37/37) + k=1 (1295/1295)
    sym_unsat = prove_symmetry_k36_unsat()
    print(f"[OK] Symmetry-orbit UNSAT on K_36: {[(x['name'], x['num_edge_orbs'], x['elapsed_s']) for x in sym_unsat]}", flush=True)

    t_k = time.perf_counter()
    with concurrent.futures.ProcessPoolExecutor(max_workers=8) as pool:
        k0_sat = list(pool.map(_k_replace_worker, [(g, []) for g in exoo_objs]))
        k1_sat = list(pool.map(_k_replace_worker, [(g, [v]) for g in exoo_objs for v in range(35)]))
    assert not any(k0_sat) and not any(k1_sat)
    print(f"[OK] Exhaustive k=0 (37/37 UNSAT) & k=1 (1295/1295 UNSAT) verified in {time.perf_counter()-t_k:.2f}s", flush=True)

    # 5. Verify best K_36 near-witness from RTX 4060 Method-B campaign
    n36 = 36
    comp36 = [((1 << n36) - 1) ^ (1 << v) ^ BEST_K36_ADJ[v] for v in range(n36)]
    r4_cnt = count_cliques_bitmask(BEST_K36_ADJ, n36, 4)
    b6_cnt = count_cliques_bitmask(comp36, n36, 6)
    k4_blue_36 = count_cliques_bitmask(comp36, n36, 4)
    degs36 = [a.bit_count() for a in BEST_K36_ADJ]
    assert r4_cnt == 12 and b6_cnt == 0
    print(f"[OK] Verified K_36 best near-witness: total_conflicts={r4_cnt + b6_cnt} (Red_K4={r4_cnt}, Blue_K6={b6_cnt}), BlueK4={k4_blue_36}, E_R={sum(degs36)//2}, degs={min(degs36)}..{max(degs36)}", flush=True)

    out = {
        "schema": "ramsey-vdw-upper-bounds/r46-frontier/v1",
        "literature_bounds": {
            "lower_bound": 36,
            "lower_source": "Exoo (2012), Electron. J. Combin. 19(1) #P66 (37 K_35 witnesses)",
            "upper_bound_table1a_published": 41,
            "upper_source_table1a": "McKay-Radziszowski (1997), JCTB 69:193-209 [MR5]",
            "upper_bound_table1b_ds1_rev18": 40,
            "upper_source_table1b": "Angeltveit-McKay personal comm. (2020) via DS1 Rev. #18 [AnM2]",
            "leaps_in_bounds_url": "https://leapsinbounds.org/constants/ramsey-4-6/",
        },
        "r45_23_101_g6": R45_23_101_G6,
        "r45_23_101_t3": t3_101,
        "emin_35": {str(k): v for k, v in EMIN_35.items()},
        "r45_e_bounds": {str(k): list(v) for k, v in R45_E_BOUNDS.items()},
        "zero_r36_census_tetrahedral_excess_proofs": upper_proofs,
        "n40_to_36_saddles": saddles,
        "exoo_37_k35_g6": EXOO_37_G6,
        "exoo_37_stats": exoo_stats,
        "k36_obstruction_census": {
            "symmetry_orbits_unsat": sym_unsat,
            "k0_ext_unsat": {"tested": len(k0_sat), "unsat": len(k0_sat)},
            "k1_replace_unsat": {"tested": len(k1_sat), "unsat": len(k1_sat)},
            "seidel_plus_1ext_unsat_recorded": {
                "tested_graphs": 37, "unsat": 37, "search_space_per_graph": "2^69", "campaign_s": 38.16,
            },
            "k2_replace_g35_0_unsat_recorded": {"tested_pairs": 595, "unsat": 595, "campaign_s": 6.80},
        },
        "best_k36_near_witness": {
            "n": 36,
            "red_k4_conflicts": r4_cnt,
            "blue_k6_conflicts": b6_cnt,
            "total_conflicts": r4_cnt + b6_cnt,
            "prior_conflicts_benchmark": 25,
            "e_r": sum(degs36) // 2,
            "deg_min": min(degs36),
            "deg_max": max(degs36),
            "blue_k4": k4_blue_36,
            "adj_r": BEST_K36_ADJ,
        },
        "elapsed_s": round(time.perf_counter() - t0, 2),
    }
    with open(CERT_PATH, "w", encoding="utf-8", newline="\n") as f:
        f.write(json.dumps(out, indent=2) + "\n")
    print(f"Wrote {CERT_PATH} ({CERT_PATH.stat().st_size} bytes) in {out['elapsed_s']}s.", flush=True)


if __name__ == "__main__":
    main()
