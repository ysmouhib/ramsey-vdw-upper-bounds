# Research Discovery Log & Negative Findings Ledger

Living record of verified breakthroughs, algorithmic root causes, negative results, and scaling cliffs observed during development of `ramsey-vdw-upper-bounds`.

---

## Major Positive Discoveries

1. **Multicolour Propagation Gap in `Lachy-Dauth` & DS1 Rev. #18:**
   While neighbourhood counting with full 2-colour $(3,k)$ and $(4,k)$ edge censuses dominates on 3-colour numbers (`R(3,3,6)<=86`, `R(3,4,5)<=137`, `R(4,4,4)<=198`), neither DS1 Rev. #18 nor Dauth ran a symmetry-quotient Level-1 / recursive Level-2 Cherry–Triangle LP on 4-, 5-, and 6-colour targets.
   - **Track A (DS1 #18 only):** $R_6(3) \le 1730$ (`+108`), $R_5(3) \le 290$ (`+17`), $R(4,4,4,4) \le 6066$ (`+235`), $R(3,4,4,4) \le 1517$ (`+59`), $R(3,3,4,4) \le 432$ (`+18`), $R(3,3,3,4) \le 146$ (`+3`).
   - **Track B (Tatarević + Dauth):** $R_6(3) \le 1718$ (`+120` vs DS1), $R_5(3) \le 287$ (`+20` vs DS1, invariant under `R_4(3)<=60` because `d_a <= 59` edge bounds in `(3,3,3,3)` are already governed by `R(3,3,3)=17`), $R(4,4,4,4) \le 5938$ (`+144` over Dauth `6082`), $R(3,4,4,4) \le 1485$ (`+36` over Dauth `1521`).

2. **Triangle-Variable Column Scaling (`z_scale`) Eliminates Simplex Basis Singularity:**
   Raw integer Cherry–Triangle matrices mix `prob_norm` (`b=1`) with `tri_total` (`b=(n-1)(n-2) ~ 3.6e7`) and `z_oid` values $\sim 10^7$ vs $x_j \sim 10^{-2}$, triggering `phase1_singular_basis` / `phase2_singular_basis` on `(4,4,4,4)` (`n=6068`) and `(3,4,4,4)`. Scaling only the float solve via $z = ((n-1)(n-2))\tilde{z}$ plus $L_\infty$ row normalization (and mapping `y_std` back cleanly before exact integer Farkas rounding) completely eliminated singular-basis failures across all 21 targets while preserving exact integer Farkas checking.

3. **Breaking the Dyadic Fourier Obstruction $\theta = \pi / 2^r$ in 1D Gallai Parity SOS:**
   Adding nonnegative single-homothet slacks $r_1,\dots,r_{2D} \ge 0$ (zero dilation expansion beyond $2D$) cleanly annihilates the $\theta = \pi/2^r$ obstruction across all 8 four-point patterns `S`, pushing `6/8` patterns down to $\kappa_G(S,2) \le 21$ and slashing analytical interval bounds $N_{\mathrm{SOS}}^*(S)$ to `2,128..4,573` (over `130x` tighter on 4-AP via larger-$D$ certificates `D=17`).

4. **Off-Diagonal VdW Collision Deficit ($2r_3(N) - p_2(N) \ge 2$):**
   Bijecting $(2^{r-2}, 3, 3)$-$r$-colourings onto disjoint 3-AP-free packings $|A| + |B| \ge N - (r-2)$ yields fast exact `.drup` proofs through $r = 9$ (`28`), revealing an exact disjoint-packing collision penalty of $\ge 2$ (and `4` at $r=3, N=14$) strictly tightening over the doubled single-set ceiling $2 r_3(N)$.

---

## Negative Findings, Literature Corrections & Scaling Cliffs

1. **2-Colour $R(5,7)$ and $R(6,7)$ Census Check (CRITICAL LITERATURE CORRECTION):**
   Pure degree-cap Cherry-L1 recovers $R(5,7)\le 137$ (`+6` over pre-2024 `143`) and $R(6,7)\le 288$ (`+10` over pre-2024 `298`), AND injecting full Angeltveit–McKay Table 1 `(4,5)` edge counts still stops at $R(4,6)\le 41$. However, updated survey tables already establish **$R(5,7)\le 133$** and **$R(6,7)\le 273$** via edge-extremal $(4,5)$/$(5,5)$ census analysis; hence our 2-colour Cherry-L1 bounds are re-improvements over naive recurrence, **not** new frontier records.

2. **Joint Moving-Target `(q, c, r)` Divergence in 1D Fejér–Riesz Optimization:**
   Updating $(c, r)$ inside the `q` Adam loop with unnormalized gradient steps (`R_max=30.0`) destabilized spectral convergence (worsening 4-AP from $D=11$ to $D=15$ and stalling `G_0124`). Holding `(c_ints, r_ints)` fixed after stabilized `solve_trig_saddle_1d(..., R_max=20.0)` restored clean convergence and pushed `4` additional patterns to `D=11` ($\kappa_G \le 21$).

3. **Unscaled Open-Interval Max-Cut SDP vs Cyclic $\mathbb{Z}_N$ Lifting:**
   Attempting direct 1D Max-Cut SDP on open $[0..N-1]$ fails below $N \sim 10^4$ because boundary triangles miss $\Theta(K)$ lags while forcing constant asymptotic slack. Lifting strictly positive `(c_ints, r_ints)` cleanly to circulant matrices on $\mathbb{Z}_N$ ($N \ge 2 D S_3 + 1$) certifies finite cyclic thresholds $N_{\mathrm{cyc,SDP}} \in [67, 155]$.

4. **SAT Scaling Cliff at $w(29; 2^{27}, 3, 3), N=65$:**
   Direct joint packing $(|A|+|B|\ge 38)$ on `[1..65]` saturates CaDiCaL at 150k–1.5M conflicts, whereas single-set `r_3(63..69) <= 20` settles in `4.8s..104s` and proves $w(r; 2^{r-2}, 3, 3) \le r + 39$ cleanly for $24 \le r \le 30$.
