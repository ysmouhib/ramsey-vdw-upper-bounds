# Novelty Audit & Dissemination Strategy

## Part I — Four-Tier Honest Novelty Matrix

Every bound in `ramsey-vdw-upper-bounds` is machine-checked in zero-float arithmetic by [`verify_all_upper_bounds.py`](../verify_all_upper_bounds.py), with mathematical novelty cleanly separated against published DS1 Rev. #18 baselines and October 2026 preprints:

### Tier 1 — Unconditional Improvements Over Published Literature (DS1 Rev. #18, Apr 2026)

These `18` strict improvements use **only published DS1 Rev. #18 inputs** (`TRACK_A_PUBLISHED_DS1_ONLY` — zero dependence on October 2026 preprints, zero external 2-colour edge censuses, Mantel's theorem only) and carry standalone integer Farkas dual proofs:

| Target | DS1 Rev. #18 | Track A Certified | Gain | Method & Sub-LP Tree |
| :--- | :---: | :---: | :---: | :--- |
| **$R(4,4,4,4)$** | $6301$ | **$6102$** | **$+199$** | Level-1 Cherry–Triangle LP |
| **$R(3,6,6)$** | $1621$ *(rec)* | **$1500$** | **$+121$** | Level-2 Cherry–Triangle LP (`1` subcert) |
| **$R(3,4,4,5)$** | $4273$ *(rec)* | **$4165$** | **$+108$** | Level-1 Cherry–Triangle LP |
| **$R(3,3,4,6)$** | $2241$ *(rec)* | **$2165$** | **$+76$** | Level-2 Cherry–Triangle LP (`3` subcerts) |
| **$R(4,4,6)$** | $1117$ *(rec)* | **$1065$** | **$+52$** | Level-1 Cherry–Triangle LP |
| **$R(3,3,3,4,4)$** | $3147$ *(rec)* | **$3095$** | **$+52$** | Certified recurrence from `R(3,3,4,4)<=433` |
| **$R(3,4,4,4)$** | $1576$ | **$1526$** | **$+50$** | Level-1 Cherry–Triangle LP |
| **$R(3,5,6)$** | $731$ *(rec)* | **$683$** | **$+48$** | Level-2 Cherry–Triangle LP (`25` subcerts) |
| **$R(4,5,5)$** | $1441$ *(rec)* | **$1404$** | **$+37$** | Level-2 Cherry–Triangle LP (`5` subcerts) |
| **$R(3,3,4,5)$** | $1079$ *(rec)* | **$1056$** | **$+23$** | Level-2 Cherry–Triangle LP (`21` subcerts) |
| **$R(3,3,4,4)$** | $450$ | **$433$** | **$+17$** | Level-1 LP *(beats Dauth's `442` using DS1 inputs only!)* |
| **$R(3,5,5)$** | $359$ *(rec)* | **$346$** | **$+13$** | Level-1 Cherry–Triangle LP |
| **$R(3,4,6)$** | $288$ *(rec)* | **$276$** | **$+12$** | Level-1 Cherry–Triangle LP |
| **$R(3,3,3,6)$** | $589$ *(rec)* | **$579$** | **$+10$** | Certified recurrence |
| **$R(3,3,7)$** | $136$ *(rec)* | **$129$** | **$+7$** | Level-2 LP (`17` subcerts) |
| **$R(4,4,5)$** | $542$ *(rec)* | **$538$** | **$+4$** | Certified recurrence |
| **$R(3,3,6)$** | $91$ | **$88$** | **$+3$** | Level-1 Cherry–Triangle LP |
| **$R(3,4,5)$** | $157$ | **$155$** | **$+2$** | Level-1 Cherry–Triangle LP |

Also unconditional: exact **$`K_{56}`$ rigidity proof for $`R(3,3,5)`$** (`deg=(13,13,29)`, global edges `(364,364,812)`, pointwise $`N_R`$ edges `(0,26,52)`, and all 10 global triangle counts uniquely forced), plus our **zero-$`\mathcal{R}(3,6)`$-census Tetrahedral+Excess proof of $`R(4,6)\le 41`$** (`W_36>=1, W_40>=3`), exact verification of all `37` Exoo $`(4,6,35)`$ witnesses, exhaustive $`K_{36}`$ UNSAT barriers (4 symmetry groups, `k=0` `37/37`, `k=1` `1,295/1,295`, Seidel+1-ext `37/37`, `k=2` `G35[0]` `595/595`), and a concrete `12`-conflict (`12` Red $`K_4`$, `0` Blue $`K_6`$) $`K_{36}`$ near-witness (`CERT_R46_FRONTIER.json`).

### Tier 2 — Strict Frontier Improvements Over October/November 2026 Preprints (Track B: Tatarević + `Lachy-Dauth`)

Track B starts from Tatarević (`arXiv:2610.36648v1`, $R_4(3)\le 61$; note that Tatarević's subsequent [`arXiv:2610.36648v2`](https://arxiv.org/abs/2610.36648v2) tightens $R_4(3)\le 60$, whose exact propagated consequences appear in the rightmost column below and are verified in `CERT_RAMSEY_TRACK_B.json` and `CERT_RAMSEY_TURAN_DAG.json`) and **all** bounds from `Lachy-Dauth/ramsey-neighbourhood-counting` and DS1 Table Ib (`(4,6)<=40 [AnM2]`, `(4,8)<=79 [AnM3]`, `(3,3,6)<=86`, ..., `(4,4,4)<=198`, `(4,4,5)<=471`, `(4,4,6)<=964`, `(3,3,4,4)<=442`, `(3,4,4,4)<=1521`, `(4,4,4,4)<=6082`), achieving **`13` strict new frontier records** (plus independent Ramsey–Turán `Stab(C)` Farkas DAG checks via `verify_ramsey_turan_dag` and `9` 5-vertex hypergeometric overlap Flag-SOS checks via `verify_flag_5vertex_overlap_sos`):

| Target | Best Track B Baseline (DS1 + Tatarević + Dauth) | Track B Certified | Gain Over Oct 2026 Frontier | Method | Under $R_4(3)\le 60$ |
| :--- | :---: | :---: | :---: | :--- | :---: |
| **$R_7(3)$** | $12861$ *(rec)* | **$12650$** | **$+211$** | Level-1 Cherry–Triangle LP | **$12441$** |
| **$R(4,4,4,4)$** | $6082$ *(Dauth)* | **$5978$** | **$+104$** *(breaks `6000` barrier)* | Level-1 Cherry–Triangle LP | $5978$ |
| **$R(3,4,4,5)$** | $4052$ *(rec)* | **$4006$** | **$+46$** | Level-1 Cherry–Triangle LP | $4006$ |
| **$R(3,3,3,4,4)$** | $3123$ *(rec)* | **$3086$** | **$+37$** | Certified recurrence | **$3085$** (`L2_LP`, `5` subs) |
| **$R(3,3,4,6)$** | $2096$ *(rec)* | **$2062$** | **$+34$** | Level-1 Cherry–Triangle LP | $2062$ |
| **$R_6(3)$** | $1838$ *(DS1)* | **$1808$** | **$+30$** | Level-1 Cherry–Triangle LP | **$1778$** |
| **$R(3,4,4,4)$** | $1521$ *(Dauth)* | **$1495$** | **$+26$** | Level-1 Cherry–Triangle LP | $1495$ |
| **$R(3,6,6)$** | $1403$ *(rec)* | **$1384$** | **$+19$** | Level-1 Cherry–Triangle LP | $1384$ |
| **$R(4,5,5)$** | $1257$ *(rec)* | **$1240$** | **$+17$** | Level-1 Cherry–Triangle LP | $1240$ |
| **$R(3,3,4,4)$** | $442$ *(Dauth)* | **$433$** | **$+9$** *(also unconditional in Track A!)* | Level-1 Cherry–Triangle LP | $433$ |
| **$R(3,3,4,5)$** | $1031$ *(rec)* | **$1023$** | **$+8$** | Certified recurrence | $1023$ |
| **$R_5(3)$** | $307$ *(DS1)* | **$302$** | **$+5$** | Level-1 Cherry–Triangle LP | **$297$** |
| **$R(3,3,3,3,4)$** | $900$ *(rec)* | **$895$** | **$+5$** | Certified recurrence | **$885$** (`L1_LP`) |

### Tier 3 — New Quantitative Additive Bounds, Pullbacks & Exact Off-Diagonal VdW Theorems

1. **Pair-Correlation Dichotomy & Simplex-to-Gallai Pullbacks from `arXiv:2612.00469` & `hj-vdw-reproducibility v3.0.0`:**
   Algebraic factorization $P(k,r) = (k-1)((r-1)k - 2r)$ explains why $(k,r)=(4,2)$ and $(3,3)$ are the unique non-trivial zero-sum pair-correlation regimes. BDRUP-backed two-sided pullbacks ($\mathrm{HJ}_{\mathrm{sym}}^\pm(3,3) \le 144$) yield two-sided $W(3,3) \le 289$ and distinct Rado bounds $289, 433, 577, 721$, while conditional one-sided pullbacks importing `CaDiCaL`-backed `132` and `229` yield $W(3,3) \le 459$, $G_3(\{0,1,6\}) \le 1{,}375$, $G_3(\{0,1,7\}) \le 1{,}604$, $G_3(\{0,2,7\}) \le 1{,}604$, and $G_4(\{0,1,3\}) \le 65{,}956{,}117$.
2. **Two-Sided Potts Rainbow Forcing ($T_7^{(3)\pm} \ge 5$) & Step-Restricted Rado Bounds:**
   Upgrades `v1`'s one-sided $\kappa_{\mathrm{sym}}(3,3) \le 159$ to **$\kappa_{\mathrm{sym}}^\pm(3,3) \le 139$** and $\mathrm{HJ}_{\mathrm{sym}}^\pm(3,3) \le 88{,}107$ via a 64-cube $S_3$-canonical DRUP proof (subsequently tightened to `144` / `58` in `hj-vdw-reproducibility v3.0.0`), inducing explicit step-restricted Rado thresholds (`176,215` .. `440,536`).
3. **Banded Zero-TV Finite-Interval Cholesky SDPs (`275..1080`) + 1D Gallai Parity SOS (`kappa_G <= 21..23`):**
   Eliminating block-translation boundary TV loss directly on $[0..N-1]$ with single-homothet slacks and 2WL gadget DRUPs certifies explicit finite-interval upper bounds on **10** patterns: `W(3;3) <= 465`, `G_3({0,1,3}) <= 1080`, `W(4;2) <= 275`, `G_2({0,1,2,4}) <= 330`, `G_2({0,1,2,5}) <= 385`, `G_2({0,1,2,6}) <= 470`, `G_2({0,1,3,4}) <= 325`, `G_2({0,1,4,5}) <= 420`, `G_2({0,1,5,6}) <= 580`, `G_2({0,1,3,7}) <= 585`, complementing cyclic $\mathbb{Z}_N$ Max-Cut SDPs (`67..155`) and infinite-domain $\kappa_G(S,2) \le 21..23$.
4. **Off-Diagonal Van der Waerden Disjoint Packing & Exact Values `w(19)=50, w(30)=69, w(31)=70`:**
   DRUP-certified exact $w(r; 2^{r-2}, 3, 3)$ for $r=2\dots 10$ (`9, 14, 17, 20, 21, 24, 25, 28, 31`) with exact collision deficits $\ge 2..4$, Zero-Collision Plateau Exactness via antipalindromic disjoint pairs + reflection-cut DRUP ($r_3(50)\le 16$) and 4-block composition DRUP ($r_3(70)\le 20$), establishing exact **$w(19; 2^{17}, 3, 3) = 50$**, **$w(30; 2^{28}, 3, 3) = 69$**, **$w(31; 2^{29}, 3, 3) = 70$**, and **$66 \le w(29; 2^{27}, 3, 3) \le 68$**.

### Tier 4 — Honest Non-Novelty & Scope Caveats

- **2-Colour $R(5,7) \le 137$, $R(6,7) \le 288$, and $R(4,6) \le 41$:** Pure Cherry-L1 bounds (`137, 288`) do not beat DS1 Rev. #18's census bounds (`133, 273`). Likewise, our Tetrahedral+Excess bound $R(4,6) \le 41$ reproduces the published Table Ia bound `[MR5]` with **zero** $\mathcal{R}(3,6)$ census enumeration and **zero** SAT gluing, but does **not** improve on Angeltveit–McKay's Table Ib `[AnM2]` bound $R(4,6) \le 40$; narrowing $36 \le R(4,6) \le 40$ remains open (`CERT_R46_FRONTIER.json` logs both the $n=40$ zero-excess saddle and our $K_{36}$ UNSAT / `12`-conflict barriers).
- **3-Colour Off-Diagonals:** Track A advances 3-colour bounds over DS1 (`88, 129, 155, 276, 346, 683`), while `Lachy-Dauth`'s 2-colour edge-census tables remain sharper on `R(3,3,6)..R(4,4,6)`.
- **Blow-Up Flag Algebra SDP, Small Interval Checks ($W(3;3)\le 465$), & $r_3(N)\le 20$:** `CERT_FLAG_BLOWUP_SDP.json`, Zero-TV finite-interval bounds ($275..1080$), and $r_3(70)\le 20$ provide zero-float certificate proofs rather than new numerical records over exact SAT/survey values (`W(3;3)=27`, `W(4;2)=35`, `r_3(70)=20`).
- **Restricted-Step vs. Unconstrained Rado Numbers:** Step-restricted bounds (`176,215..440,536`) are strictly harder infinite-domain thresholds, explicitly contrasted with exact small unconstrained SAT numbers (`27..54`).

---

## Part II — Two-Paper + GitHub/Zenodo + DS1 Rev. #19 Dissemination Plan

1. **GitHub + Zenodo Release (`ysmouhib/ramsey-vdw-upper-bounds`, `v1.7.0`):** Pure-stdlib verification archive (`verify_all_upper_bounds.py`, every certificate file `< 10 MB`, zero `.npz`) paired with pure-kernel Lean 4 `UpperBoundsFormal.lean`.
2. **Classical Multicolour Ramsey (`math.CO`):** *Zero-Census Farkas Certificates and Stabilizer-Reduced Neighbourhood Hierarchies for Multicolour Ramsey Numbers* (plus DS1 Rev. #19 summary notes).
3. **Additive Combinatorics & Semidefinite Bounds (`math.CO / math.NT`):** *Pair-Correlation Dichotomies, Banded Zero-TV Semidefinite Certificates, and Disjoint Packing Bounds for Gallai, Rado, and Van der Waerden Numbers*.
