# Methodology, Track Accounting, and Exact Certificate Schemas

## 1. Strictly Separated Classical Ramsey Accounting Tracks

To ensure strict provenance and zero ambiguity between published survey literature and October 2026 preprints/repositories, [`src/classical_ramsey_lp_sdp.py`](../src/classical_ramsey_lp_sdp.py) maintains two strictly disjoint multicolour tracks alongside an audited 2-colour census benchmark:

### Track A (`TRACK_A_PUBLISHED_DS1_ONLY`)
Contains **only** exact values and upper bounds established in Stanisław Radziszowski's Dynamic Survey DS1, Revision #18 (April 24, 2026):
- **2-colour:** `(3,3)=6, (3,4)=9, (3,5)=14, (3,6)=18, (3,7)=23, (3,8)=28, (3,9)=36, (4,4)=18, (4,5)=25`, plus DS1 #18 upper bounds `(3,10)<=41, (3,11)<=50, (3,12)<=59, (4,6)<=41, (4,7)<=58, (4,8)<=84, (5,5)<=46` (Angeltveit–McKay `arXiv:2409.15709v2`), `(5,6)<=85, (5,7)<=133, (5,8)<=194, (6,6)<=160, (6,7)<=273`.
- **3-colour:** `(3,3,3)=17, (3,3,4)=30, (3,3,5)<=57, (3,3,6)<=91, (3,4,4)<=77, (3,4,5)<=157, (4,4,4)<=229` (Boza early-2026).
- **4-, 5-, and 6-colour:** `(3,3,3,3)<=62, (3,3,3,4)<=149, (3,3,4,4)<=450, (3,4,4,4)<=1576, (4,4,4,4)<=6301, (3,3,3,3,3)<=307, (3,3,3,3,3,3)<=1838`.

### Track B (`TRACK_B_FRONTIER_2026_OCT`)
Starts from Track A and augments it with:
1. **Miloš Tatarević (`arXiv:2610.36648`, October 2026):** $R(3,3,3,3) \le 61$ (with a dedicated sensitivity sweep `sensitivity_r3333_le_60` evaluating $R(3,3,3,3) \le 60$ for 5- and 6-colour targets).
2. **All bounds from `Lachy-Dauth/ramsey-neighbourhood-counting` (October 2026):**
   - 3-colour with $k_1=k_2=3$: `(3,3,6)<=86, (3,3,7)<=125, ..., (3,3,15)<=892`.
   - Higher 3-colour: `(3,4,4)<=73, (3,4,5)<=137, (3,4,6)<=247, (3,4,7)<=409, (3,4,8)<=626, (3,5,5)<=316, (3,5,6)<=622, (4,4,4)<=198`.
   - 4-colour propagated in Dauth's table: `(3,3,4,4)<=442, (3,4,4,4)<=1521, (4,4,4,4)<=6082`.

**Non-inflation rule:** For any target $\mathbf{k} = (k_1,\dots,k_r)$, a bound is recorded as an improvement (`gain_vs_track_baseline > 0`) **only** when it strictly improves upon
$$\mathrm{baseline}(\mathbf{k}) = \min\big(T_{\mathrm{base}}[\mathbf{k}],\, \mathrm{parity\_pigeonhole}(\mathbf{k}, T_{\mathrm{base}})\big),$$
where $\mathrm{parity\_pigeonhole}(\mathbf{k}, T) = s+1$ if $s+1$ is odd and some $M_a - 1$ is odd, else $s+2$ ($s = \sum_a (M_a - 1)$). The standalone verifier checks sequential consistency (`t_cur` updated strictly in target processing order so no circular dependency can arise).

### 2-Colour Excess & Pre-2024 Recurrence Audit
In `CERT_RAMSEY_2COLOR_EXCESS.json`, we separately verify Angeltveit–McKay's Eq. (1.2) excess identity for $R(5,5)$ using Table 1 of `arXiv:2409.15709v2` ($n=1\dots 24$), confirm $R(4,6)\le 41$ under the full $(4,5)$ edge census, and run Cherry-L1 against pre-census recurrence baselines (`(5,7)<=143 -> 137`, `(6,7)<=298 -> 288`), explicitly marking both as superseded by census-based DS1 values (`133` and `273`).

---

## 2. Mathematical Verification Mechanisms (Zero Floating-Point Trust)

### A. Symmetry-Quotient Cherry–Triangle LP & Recursive Level-2 Farkas Trees
For a $K_n$ colouring avoiding $(K_{k_1},\dots,K_{k_r})$ with colour-neighbourhood caps $M_a = R(\mathbf{k} - e_a) - 1$:
- **Decision Variables:** Empirical degree-profile distribution $x \in \Delta^{N_t - 1}$ over canonical orbit representatives `tups` ($\sum d_a = n - 1$, nondecreasing within equal-$k$ groups) and permutation-orbit collapsed triangle densities $z \in \mathbb{R}_{\ge 0}^{N_{\mathrm{orb}}}$ (`tri_orb` up to $S_6$ symmetry `prod_count <= 720`).
- **Conditioned Dual Solve & Exact Integer Farkas Verification:** Inside `src/classical_ramsey_lp_sdp.py`, float Simplex uses triangle-variable scaling $z = ((n-1)(n-2))\tilde{z}$ and $L_\infty$ row equilibration to eliminate singular basis pivots. Multipliers $(Y_{\mathrm{ub}}, Y_{\mathrm{eq}})$ are then rounded and repaired in arbitrary-precision Python `int` directly on the **unscaled** integer matrix so `verify_all_upper_bounds.py` verifies $Y_{\mathrm{ub}} \ge 0$, $A_{\mathrm{ub}}^\top Y_{\mathrm{ub}} + A_{\mathrm{eq}}^\top Y_{\mathrm{eq}} \ge 0$ across **100%** of degree tuples and triangle orbits, and $b_{\mathrm{ub}}^\top Y_{\mathrm{ub}} + b_{\mathrm{eq}}^\top Y_{\mathrm{eq}} < 0$.
- **Recursive Level-2 (`L2_LP`):** Every tightened neighbourhood edge bound carries a standalone Level-1 Farkas certificate at order $m = d_a$, pruned to active dual rows (`sb_pruned`) and re-solved deterministically so row indices match 1-to-1.

### B. Blow-Up Flag Algebra Zero-Float SDP (`CERT_FLAG_BLOWUP_SDP.json`)
Generates all isomorphism classes of $(H_1,\dots,H_k)$-free blow-up flags $\mathcal{F}_\ell$ on $\ell$ vertices with colour-0 equivalence parts and exact rational flag-product matrices $P^\sigma(F_i) = P_{\mathrm{num}}^\sigma(F_i) / \mathrm{denom}$. Each dual SDP block is parameterized as a manifestly PSD integer Gram matrix
$$Q_\sigma = \frac{1}{2^{2 L_{\mathrm{bits}}}} L_{\mathrm{int}} L_{\mathrm{int}}^\top \succeq 0, \qquad L_{\mathrm{bits}} = 24,$$
and [`verify_all_upper_bounds.py`](../verify_all_upper_bounds.py) checks $\min_{F_i \in \mathcal{F}_\ell}\big(d_0(F_i) - \sum_\sigma \langle Q_\sigma, P^\sigma(F_i)\rangle\big) = \alpha_{\mathrm{cert}} > 0$ in exact `Fraction` arithmetic, yielding $R(H_1,\dots,H_k) \le \lfloor 1/\alpha_{\mathrm{cert}} \rfloor + 1$.

### C. Rational Fejér–Riesz SOS & Arbitrary-Precision Cholesky–Gershgorin Max-Cut SDP
1. **Fejér–Riesz Rational SOS (Two-Sided Potts & 1D Gallai):**
   Causal rational polynomials $q_0,\dots,q_K \in 10^{-9}\mathbb{Z}$ certify $0 \le \frac{1}{2}|Q(e^{i\theta})|^2 = \frac{1}{2}\sum q_j^2 + \sum_{k=1}^K \mathrm{corr}_k(q) \cos(k\theta)$, proving for any target sequence $t_1,\dots,t_K$:
   $$\sum_{k=1}^K t_k \bar{J}_k \ge -\left(\frac{1}{2}\sum_{j=0}^K q_j^2 + \sum_{k=1}^K |t_k - \mathrm{corr}_k(q)|\right) = -\mathrm{rhs\_bound}.$$
   In 1D Gallai problems, 5-homothet parity gadgets ($-2$) combine with dyadic-breaking single-homothet slacks ($r_1,\dots,r_{2D} \ge 0$, zero extra dilation beyond $2D$) and exact missing-pair boundary accounting $B_{\mathrm{bdy}}$, giving both $\kappa_G(S, 2) \le 2D - 1$ (`parity_sos_certs`) and minimized finite-interval thresholds $N_{\mathrm{SOS}}^*(S) = \lfloor B_{\mathrm{bdy}} / (2 - \mathrm{rhs\_bound}) \rfloor + 1$ (`min_N_sos_certs`).
2. **Cyclic $\mathbb{Z}_N$ Max-Cut SDP:**
   Exact zero-diagonal integer circulant matrices $M_{\mathrm{int}} \in \mathbb{Z}^{N\times N}$ satisfy $x^\top M_{\mathrm{int}} x \le -B_{\mathrm{rhs}}$ for any modular $S$-homothet-free $x \in \{\pm 1\}^N$. Exact arbitrary-precision Python `int` inner products $L_{\mathrm{int}} L_{\mathrm{int}}^\top$ ($L_{\mathrm{bits}}=28$) plus exact `Fraction` Gershgorin row-sum radii verify $D_{\mathrm{cert}} + M_{\mathrm{int}} \succeq 0$ and $\mathrm{tr}(D_{\mathrm{cert}}) < B_{\mathrm{rhs}}$.

### D. Deterministic Binary Totalizer & $S_3$-Canonical Cube-Split DRUP Proofs
All cardinality constraints inside DRUP-certified SAT instances (`T6_twosided_ge2.drup`, `T7_cube_*.drup`, and `offdiag_r*_N*.drup`) use the exact 30-line recursive `totalizer_atmost` / `totalizer_atleast` encoding shared cleanly in [`verify_all_upper_bounds.py`](../verify_all_upper_bounds.py). For $T_7^{(3)\pm} \ge 5$, fixing corner $(0,0,7)$ to colour $0$ leaves exact $1 \leftrightarrow 2$ swap invariance; the verifier recursively confirms that the `T7_cube_*.drup` leaves exhaustively cover the canonical prefix tree (requiring $\{0,1\}$ at all-zero prefixes and $\{0,1,2\}$ otherwise) and checks every leaf proof via trail-reset 2-Watched-Literal RUP checking.
