# Research Discovery Log & Negative Findings Ledger

Living record of verified breakthroughs, algorithmic root causes, negative results, and soundness corrections established during development of `ramsey-vdw-upper-bounds`.

---

## Major Positive Discoveries

1. **Multicolour Propagation Gap Across 4-, 5-, 6-, and 7-Colour Ramsey Numbers:**
   Using closed-form $O(r^2)$ group-moment $W$-orbit Cherry–Triangle LPs with zero external edge censuses (Mantel's theorem only on 2-colour subgraphs), strict gains are certified on `18` Track A targets (`R(4,4,4,4)<=6102`, `R(3,3,4,4)<=433` — even beating Dauth's `442` using DS1 inputs only!) and `13` strict new Track B frontier records (`R(4,4,4,4)<=5978` breaking `6000`, `R(3,4,4,5)<=4006`, `R(3,3,4,6)<=2062`, `R(3,4,4,4)<=1495`, `R(4,5,5)<=1240`, `R(3,6,6)<=1384`, `R_5(3)<=302`, `R(3,3,3,3,4)<=895`, `R(3,3,3,4,4)<=3086`, `R_6(3)<=1808`, `R_7(3)<=12650`), plus exact **$K_{56}$ rigidity for $R(3,3,5)$**.

2. **Pivoted QR + Phase-II Dual Sign Fix & `z_scale` Conditioning (`src/core_exact.py`):**
   Dropping rank-deficient equality rows via pivoted QR, scattering duals back (`y_out`), and mapping Phase-II flips (`y_std = flips * y_p2`) combined with triangle-variable scaling $z = ((n-1)(n-2))\tilde{z}$ yielded an `11x–28x` Level-2 speedup and eliminated `singular_basis` failures across all 27 targets.

3. **Pair-Correlation Dichotomy, Single-Homothet Zero-TV SDPs, and Dyadic Obstruction Breaking:**
   - The pair-correlation identity $P(k,r) = (k-1)((r-1)k - 2r)$ isolates $(4,2)$ and $(3,3)$ as the exact zero-sum pair-correlation regimes.
   - Adding nonnegative single-homothet slacks ($r_s \ge 0$, capped at `0.5` in the finite-interval Banded Zero-TV Cholesky–Gershgorin SDP) both annihilates $\theta = \pi / 2^r$ in infinite-domain 1D Gallai Parity SOS ($\kappa_G \le 21..23$, $N_{\mathrm{SOS}}^* \le 2{,}128..4{,}573$) and certifies `10` zero-TV finite-interval bounds directly on $[1..N]$ (`W(3;3)<=465`, `G_3({0,1,3})<=1080`, `W(4;2)<=275`, ..., `G_2({0,1,3,7})<=585`).

4. **Off-Diagonal VdW Collision Deficits & Zero-Collision Plateau Exactness:**
   Exact DRUP proofs settle $w(r; 2^{r-2}, 3, 3) = 9, 14, 17, 20, 21, 24, 25, 28, 31$ (`r = 2..10`, collision deficits $\ge 2..4$). Combining antipalindromic disjoint 3-AP-free packings with standalone reflection-cut ($r_3(50)\le 16$) and 4-block composition ($r_3(70)\le 20$) DRUP proofs proves exact **$w(19; 2^{17}, 3, 3) = 50$**, **$w(30; 2^{28}, 3, 3) = 69$**, **$w(31; 2^{29}, 3, 3) = 70$**, and **$66 \le w(29; 2^{27}, 3, 3) \le 68$**.

5. **Dual-Sided $R(4,6)$ Frontier: $K_4$-Free Tetrahedral Identity & $K_{36}$ Obstruction Atlas (`CERT_R46_FRONTIER.json`):**
   - Proved the exact graph identity $\sum_v \tau_3(v) = 0$ for every $K_4$-free graph $G$, where $\tau_3(v) = t_3(F_v^-) + (d(v) - 2 - \frac{n-3}{3}) e(F_v^+) - \sum_{w\in F_v^+} \binom{\deg_{F_v^+}(w)}{2}$.
   - Pairing $`\tau_3(v)`$ with Angeltveit–McKay edge-excess $`\mathrm{ex}_2(v)`$ via $`W_c(v) = c\,\mathrm{ex}_2(v) + \tau_3(v)`$ yields a **zero-$`\mathcal{R}(3,6)`$-census, zero-SAT** proof of $`R(4,6)\le 42`$ (`W_36>=206, W_40>=230`) and $`R(4,6)\le 41`$ (`W_36>=1, W_40>=3` at `d=17, e_+=42, e_-=102`; `W_48>=4`) using only $`\Delta(F_v^+)\le 5`$ convexity, $`e_{\min}(3,5,d)`$ DP, Table 1 $`(4,5)`$-edge bounds, and the unique $`(4,5,23;101)`$ graph ($`t_3=96`$).
   - RTX 4060 CUDA PTX Method-B search halved the best known $K_{36}$ near-witness conflict count from `25 (15, 10)` down to **`12` (`12` Red $K_4$, `0` Blue $K_6$, `E_R=262`, `BlueK4=1960`)**, while all `37` Exoo $(4,6,35)$ graphs (`BlueK4=1694..1810, BlueP4=10780..11060`) were verified (`sum_ex2 = sum_tau3 = 0`).

- On the VdW / Gallai / Rado side, `CERT_FUSED_SOS_AND_3DCUBE_PULLBACK.json` consolidates `11` sound fused dyadic-slack rational Fejér–Riesz SOS certificates (`W33_012` + 10 `G2_*` patterns, with DRUP-verified `G_0127` and 125-cube `G_0128`) and `v2.17.0` simplex/cube/Rado pullbacks (`kappa_gal(S,3) <= 132` [`Exact + CaDiCaL 7-Venn SAT`; BDRUP baseline `<= 135`], `CR_grid(4,2) <= 37`, two-sided `HJ_sym^pm(3,3) <= 144` upgrading distinct 3-term 3-colour Rado to `289, 433, 577, 721` [`rado_3term_twosided_pullback` in `UpperBoundsFormal.lean`], `W(3,3) <= 289` two-sided / `<= 459` one-sided [`665` BDRUP] / `<= 465` direct 1D SDP, `W(5,3) <= 6,480,307,420,476,264,349`, oriented one-sided Gallai `688, 1375, 1604, 1604`), while explicitly excluding two candidate 3-colour gadgets (`G3_013 [m=24, bf=6]` and `G3_014 [m=28, bf=5]`) that failed independent CaDiCaL UNSAT auditing (`sat=True`).

---

## Negative Findings, Critical Soundness Corrections & Scaling Cliffs

1. **Setwise-Stabilizer Soundness Fix for Level-2 Sub-LPs:**
   Early prototype sub-LP symmetry collapsed all colours sharing $k_j = k$ into a single orbit when bounding $\sum_{i\in C} e_i(H)$ for $C \subsetneq \{j : k_j = k\}$, which was unsound whenever constraints broke symmetry between $C$ and $\{k_j=k\}\setminus C$. Restricting canonicalization strictly to $\mathrm{Stab}(\text{stab\_colors})$ restored 100% soundness (changing `R(3,3,4,4)` to `433` and `R(4,4,4,4)` to `5978`).

2. **Elimination of Unverified 2-Colour Lookup Entry `e(3,6,14) <= 22`:**
   Direct SAT check verified that $G_{12} \sqcup K_2$ (with $G_{12}$ having 20 edges on 12 vertices) forms a valid 21-edge $(3,6,14)$-graph, falsifying `22`. All `EMIN_2_PUB` lookup tables were permanently removed in favour of standalone Mantel's theorem ($\le \lfloor m^2/4\rfloor$).

3. **Disjoint-Half Reflection Cut at Odd $N$ (`h = N // 2`, NOT `(N + 1) // 2`):**
   On odd $N$ (e.g. $N=69$), a subset $S$ with midpoint $35 \in S$ and $10$ elements on each side has $11$ elements in *both* overlapping halves $[1..35]$ and $[35..69]$. Requiring $h = \lfloor N/2 \rfloor$ strictly disjoint halves makes $|S \cap [1..h]| \le \lfloor (k+1)/2 \rfloor$ 100% sound. Also verified empirically via SAT/OEIS `A065825` that $r_3(66) = 20$ (not $19$), making single-set doubling give $w(29) \le 68$ rather than $66$.

4. **2-Colour $R(5,7)$ / $R(6,7)$ & Monolithic $r_3(70)$ Scaling Cliff:**
   Pure Cherry-L1 bounds (`137, 288`) do not beat census-based DS1 (`133, 273`). Monolithic reflection-cut DRUPs exceed `29 MB` by $N=69,70$, whereas a 4-block composition split (`B1..B4` with base lemmas `r_3(18)<=8, r_3(35)<=13, r_3(36)<=14`) keeps every `.drup` file $\le 3.61\text{ MB}$.

5. **$R(4,6)$ $n=40$ Zero-Excess Saddle & Exhaustive Local/Symmetric $K_{36}$ UNSAT Barriers:**
   - Although $`W_c(v) = c\,\mathrm{ex}_2(v) + \tau_3(v)`$ cleanly eliminates $`n=42`$ and $`n=41`$ with zero $`\mathcal{R}(3,6)`$ census, at $`n=40`$ exact zero-excess saddles $`(d, e_+, e_-) = (16, 40, 104)`$ ($`\tau_3^{\mathrm{DP}} = -115/3`$) and $`(17, 42, 93)`$ ($`\tau_3^{\mathrm{DP}} = -14`$) block pure degree-DP separation, explaining why $`[AnM2]`$ ($`R(4,6)\le 40`$) requires subgraph-structure enumeration.
   - On the lower-bound side, $K_{36}$ is exhaustively **UNSAT** across `Poly_1x36` (18 orbits), `Poly_2x18` (36 orbits), `Z17_2plus2x17` (38 orbits), `Z35_1plus35` (18 orbits), all $37$ `k=0` extensions, all $1{,}295$ `k=1` single-vertex replacements, all $37$ Seidel-switching + 1-extension envelopes ($2^{69}$ candidates/graph), and all $595$ `k=2` replacements of `G35[0]` (`0` new $(4,6,35)$ graphs via LNS-SAT in `127s`), leaving $36 \le R(4,6) \le 40$ open.
