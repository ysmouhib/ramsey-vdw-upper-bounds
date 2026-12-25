# ramsey-vdw-upper-bounds

[![CI](https://github.com/ysmouhib/ramsey-vdw-upper-bounds/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/ysmouhib/ramsey-vdw-upper-bounds/actions/workflows/ci.yml)
[![Verification](https://img.shields.io/badge/verifier-Python%203.11%2B%20stdlib%20only-brightgreen)](verify_all_upper_bounds.py)
[![Certificates](https://img.shields.io/badge/certificates-272%20SHA--256%20verified-blue)](certificates/manifest.json)
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](LICENSE)
[![DOI](https://img.shields.io/badge/DOI-10.5281%2Fzenodo.24862350-007ec6.svg)](https://doi.org/10.5281/zenodo.24862350)

Zero-float machine-checkable upper-bound certificates for **multicolour classical Ramsey numbers**, **one-sided & two-sided Potts/Gallai pullbacks and Rado thresholds**, **1D Banded Zero-TV Cholesky–Gershgorin SDPs**, and **off-diagonal Van der Waerden disjoint packing**—verifiable end-to-end using **only the Python standard library** (paired with pure-kernel Lean 4 proofs in [`lean/UpperBoundsFormal.lean`](lean/UpperBoundsFormal.lean)). Note the explicit provenance boundary below: all classical Ramsey LPs, Flag-SDPs, 1D Zero-TV SDPs, two-sided `W(3, 3) ≤ 289` & distinct Rado `289..721` (from BDRUP-backed `HJ_sym^±(3, 3) ≤ 144`), and split `.drup` thresholds (`w(19)=50`, `w(30)=69`, `w(31)=70`, `w(29) ≤ 68`) are 100% solver-free verified, whereas the one-sided pullbacks via `132` and `229` import external `CaDiCaL`-assisted constants from `hj-vdw-reproducibility v3.0.0`.

---

## 30-Second Quickstart (Zero External Dependencies)

Verification requires **no** third-party libraries (`numpy`, `pysat`, and solvers are only used if you regenerate certificates from scratch):

```bash
git clone https://github.com/ysmouhib/ramsey-vdw-upper-bounds.git
cd ramsey-vdw-upper-bounds

# Verify all 272 certificate files (Farkas dual trees, rational Cholesky-Gershgorin SDPs, 2WL DRUP proofs, SAT witnesses)
python verify_all_upper_bounds.py

# Optional subset modes (also bundled inside Paper A / Paper B anc/ directories):
python verify_all_upper_bounds.py --ramsey-only
python verify_all_upper_bounds.py --additive-json-only

# Run full verifier + negative tamper regression tests (requires pytest)
pytest tests/test_upper_bounds.py -v
```

> [!TIP]
> To regenerate every JSON and `.drup` certificate from source (`requirements.txt` needed), run `python scripts/regenerate_all.py`.

---

## Headline Verified Upper Bounds

All classical Ramsey claims deliberately eschew unverified external 2-colour edge censuses (using **only Mantel's theorem** on 2-colour subgraphs + recursive `Stab(C)` stabilizer-sound Farkas sub-LPs) and are split strictly across two accounting tracks (full rules in [`docs/METHODOLOGY_AND_TRACKS.md`](docs/METHODOLOGY_AND_TRACKS.md)):

- **Track A (`PUBLISHED_DS1_ONLY`):** Inputs restricted strictly to Radziszowski's Dynamic Survey *Small Ramsey Numbers* (DS1 Rev. #18, April 2026) and peer-reviewed tables (`18` strict improvements).
- **Track B (`FRONTIER_2026_OCT`):** Augments Track A with Tatarević ([`arXiv:2610.36648`](https://arxiv.org/abs/2610.36648), `v1`: $R_4(3)\le 61$; `v2`: $R_4(3)\le 60$ sensitivity sweep below), DS1 Rev. #18 Table Ib updates $R(4,6)\le 40$ (`[AnM2]`; published Table Ia lists `41` `[MR5]`) and $R(4,8)\le 79$ (`[AnM3]`; published Table Ia lists `84` `[Mac]`), and [`Lachy-Dauth/ramsey-neighbourhood-counting`](https://github.com/Lachy-Dauth/ramsey-neighbourhood-counting) ($R(3,3,6)\le 86\dots R(4,4,4)\le 198, R(3,3,4,4)\le 442, R(3,4,4,4)\le 1521, R(4,4,4,4)\le 6082$), achieving `13` strict new frontier records.

### 1. Multicolour Classical Ramsey (`CERT_RAMSEY_TRACK_A.json` & `CERT_RAMSEY_TRACK_B.json`)

| Target | DS1 Rev. #18 | Track A (`PUBLISHED_DS1_ONLY`) | Track B Baseline (DS1 + Oct 2026) | Track B (`FRONTIER_2026_OCT`) | Track B Mechanism |
| :--- | :---: | :---: | :---: | :---: | :--- |
| **$R(3,3,4,4)$** | $450$ | **$433$** (`+17`) | $442$ *(Dauth)* | **$433$** (`+9`) | Farkas L1 LP *(beats Dauth using DS1 only!)* |
| **$R(3,4,4,4)$** | $1576$ | **$1526$** (`+50`) | $1521$ *(Dauth)* | **$1495$** (`+26`) | Cap prop.\ from $433, 198$ |
| **$R(4,4,4,4)$** | $6301$ | **$6102$** (`+199`) | $6082$ *(Dauth)* | **$5978$** (`+104`) | Cap prop.\ from $1495$ *(breaks `6000`)* |
| **$R(4,5,5)$** | $1441$ | **$1404$** (`+37`, L2) | $1257$ *(rec)* | **$1240$** (`+17`) | Farkas L1 LP |
| **$R(3,6,6)$** | $1621$ | **$1500$** (`+121`, L2) | $1403$ *(rec)* | **$1384$** (`+19`) | Farkas L1 LP |
| **$R(3,3,4,5)$** | $1079$ | **$1056$** (`+23`, L2) | $1031$ *(rec)* | **$1023$** (`+8`) | Cap prop.\ from $433, 137$ |
| **$R(3,3,4,6)$** | $2241$ | **$2165$** (`+76`, L2) | $2096$ *(rec)* | **$2062$** (`+34`) | Farkas L1 LP |
| **$R(3,4,4,5)$** | $4273$ | **$4165$** (`+108`, L1) | $4052$ *(rec)* | **$4006$** (`+46`) | Farkas L1 LP |
| **$R_5(3)$** | $307$ | $307$ *(base)* | $307$ | **$302$** (`+5`) | Cap prop.\ from $R_4(3)\le 61$ |
| **$R(3,3,3,3,4)$** | $900$ | $900$ *(base)* | $900$ | **$895$** (`+5`) | Cap prop.\ from $149, 302$ |
| **$R(3,3,3,4,4)$** | $3147$ | **$3095$** (`+52`, rec) | $3123$ *(rec)* | **$3086$** (`+37`) | Cap prop.\ from $433, 895$ |
| **$R_6(3)$** | $1838$ | $1838$ *(base)* | $1838$ | **$1808$** (`+30`) | Cap prop.\ from $R_5(3)\le 302$ |
| **$R_7(3)$** | $12861$ | $12861$ *(base)* | $12861$ | **$12650$** (`+211`) | Parity Farkas L1 LP (`2` rows) |
| **3-col Track A gains** | `88, 129, 155, 276, 346, 538, 683, 1065` | (Track A L1/L2 + $579$ on `(3,3,3,6)`) | Dauth `86..964` | Dauth baselines | Mantel-only vs census tables |

Under the hypothetical sensitivity case $R_4(3)\le 60$: $R_5(3)\le \mathbf{297}$, $R(3,3,3,3,4)\le \mathbf{885}$ (`L1_LP`), $R(3,3,3,4,4)\le \mathbf{3085}$ (`L2_LP`, `5` subcerts), $R_6(3)\le \mathbf{1778}$, and $R_7(3)\le \mathbf{12441}$.

> [!NOTE]
> **$K_{56}$ Rigidity, $R(4,6)$ Frontier Audit, 2-Colour Excess & Blow-Up Flag SDP (`CERT_RAMSEY_2COLOR_EXCESS.json`, `CERT_R46_FRONTIER.json`, `CERT_FLAG_BLOWUP_SDP.json`):**
> - **$`K_{56}`$ Rigidity ($`R(3,3,5)`$):** Any critical $`(3,3,5)`$-colouring of $`K_{56}`$ is proven rigidly $`(13,13,29)`$-regular with global edges $`(364,364,812)`$, pointwise $`N_R(v)`$ edges $`(0,26,52)`$, and uniquely forced triangle counts (`RRR=BBB=0, RRB=BBR=1456, RRG=BBG=2912, RBG=3640, GGR=GGB=5824, GGG=3696`).
> - **$`R(4,6)`$ Dual-Sided Frontier ($`36 \le R(4,6) \le 40`$ remains open):** Using our $`K_4`$-free Tetrahedral Identity ($`\sum_v \tau_3(v)=0`$) paired with Angeltveit–McKay degree excess ($`\mathrm{ex}_2`$), we prove $`R(4,6)\le 42`$ (`W_36>=206, W_40>=230`) and **$`R(4,6)\le 41`$ (`W_36>=1, W_40>=3` at `d=17, e_+=42, e_-=102`; `W_48>=4`)** with **zero** $`\mathcal{R}(3,6)`$ census and **zero** SAT gluing, and isolate the $`n=40`$ zero-excess saddle (`d=16, e_+=40, e_-=104`). On the lower-bound side, `CERT_R46_FRONTIER.json` independently verifies all `37` Exoo $`(4,6,35)`$ witnesses (`BlueK4=1694..1810`), records exhaustive $`K_{36}`$ UNSAT barriers (`Poly_1x36`, `Poly_2x18`, `Z17_2plus2x17`, `Z35_1plus35`, `k=0` `37/37`, `k=1` `1,295/1,295`, full Seidel+1-ext `37/37`, `k=2` `G35[0]` `595/595`), and includes a concrete $`K_{36}`$ near-witness with **`12` total conflicts (`12` Red $`K_4`$, `0` Blue $`K_6`$, `E_R=262`)**, halving the prior `25`-conflict benchmark.
> - **2-Colour Excess, Blow-Up Flag SDP, Ramsey–Turán DAG & 5-Vertex Flag-SOS (`CERT_RAMSEY_2COLOR_EXCESS.json`, `CERT_FLAG_BLOWUP_SDP.json`, `CERT_RAMSEY_TURAN_DAG.json`, `CERT_FLAG_5VERTEX_OVERLAP_SOS.json`):** Also verified: Table 1 `(5,5)`-excess minima (`0, -1, -3, -5` at `n=49..46`), pedagogical pre-2024 Cherry-L1 bounds $R(5,7)\le 137$ and $R(6,7)\le 288$ (explicitly superseded by DS1 `133, 273`), `10` zero-float blow-up Flag Algebra SDP certificates, `390` recursive `Stab(C)` Ramsey–Turán Farkas DAG checks (`CERT_RAMSEY_TURAN_DAG.json`), and `9` exact rational 5-vertex hypergeometric overlap Flag-SOS certificates (`CERT_FLAG_5VERTEX_OVERLAP_SOS.json`).

---

### 2. Pair-Correlation Dichotomy, Pullbacks & Two-Sided Potts (`CERT_TWOSIDED_POTTS_SOS.json`, `CERT_RADO_GALLAI_FRAMES.json`)

- **Pair-Correlation Polynomial Dichotomy:** $(k-1)((r-1)k - 2r) \le 0 \iff k \le 2 + \frac{2}{r-1}$, isolating Ising $(4,2)$ (`+6` vs `{-2,0}`) and Potts $(3,3)$ (`+6` vs `{-3,0}`) as the exact zero-sum boundary pairs.
- **One-Sided & Two-Sided Pullbacks & 11 Sound Fused Cepstral SOS Certificates (`CERT_FUSED_SOS_AND_3DCUBE_PULLBACK.json`):** From `hj-vdw-reproducibility v3.0.0` ($`\mathrm{HJ}_{\mathrm{sym}}(4,2)\le 36`$, pure Lean Zero-SAT $`\kappa_{\mathrm{sym}}(4,2)\le 17 \implies \kappa_{\mathrm{gal}}(\{0,p,q,r\},2)\le 17`$, BDRUP-backed $`\mathrm{HJ}_{\mathrm{sym}}^\pm(3,3)\le 144`$ & $`\kappa_{\mathrm{sym}}^\pm(3,3)\le 58`$, alongside solver-trusted `Exact + CaDiCaL 7-Venn SAT` $`\mathrm{HJ}_{\mathrm{sym}}(3,3)\le 229`$ [BDRUP $`\le 332`$] & $`\kappa_{\mathrm{all}}(3,3)\le 132`$ [BDRUP $`\le 135`$]):
  - *Standalone BDRUP-backed two-sided pullbacks:* `CR_grid(4,2) <= 37`, 4-term distinct-variable Rado pullbacks (`[0,1,5,2] -> 181`, `[0,1,4,2] -> 145`), two-sided 3-term 3-colour distinct-variable Rado pullbacks ($`c\cdot \mathrm{HJ}_{\mathrm{sym}}^\pm(3,3)+1`$: $`x+y=2z\le 289`$ beating 1D Zero-TV SDP `465`, $`x+2y=3z\le 433`$, $`x+3y=4z\le 577`$, $`2x+3y=5z\le 721`$, formalized in `UpperBoundsFormal.rado_3term_twosided_pullback`), $`W(3,3)\le 289`$ two-sided (standalone BDRUP one-sided $`\le 665`$; direct 1D Zero-TV SDP $`\le 465`$), plus `11` sound fused dyadic-slack Fejér–Riesz rational SOS bounds (`W33_012` $`\kappa_{\mathrm{gal}}\le 39`$ and `10` `G2_*` patterns $`\kappa_{\mathrm{gal}}\le 15..18`$ with standalone 2WL DRUP proofs incl. `G_0127` & 125-cube `G_0128`; unsound `G3_013`/`G3_014` excluded).
  - *Conditional one-sided pullbacks importing `132` / `229` (`CaDiCaL`-assisted in `hj-vdw-reproducibility v3.0.0`):* `kappa_gal(S,3) <= 132`, oriented one-sided simplex pullbacks `W(3,3) <= 459`, $W(4,3)\le 43{,}970{,}745$, $W(5,3)\le 6{,}480{,}307{,}420{,}476{,}264{,}349$, $G_3(\{0,1,3\})\le 688$, $G_3(\{0,1,6\})\le 1{,}375$, $G_3(\{0,1,7\})\le 1{,}604$, $G_3(\{0,2,7\})\le 1{,}604$, $G_4(\{0,1,3\})\le 65{,}956{,}117$.
- **Two-Sided Potts Simplex $`T_m^{(3)\pm}`$:** $`T_6^{(3)\pm}\ge 2`$ (`3,717`-step RUP $`\implies \kappa_{\mathrm{sym}}^\pm\le 221, \mathrm{HJ}_{\mathrm{sym}}^\pm\le 345{,}668`$) and $`T_7^{(3)\pm}\ge 5`$ (`64`-leaf $`S_3`$-canonical cube DRUP, `202,458` steps, rational SOS $`D=20 \implies \kappa_{\mathrm{sym}}^\pm(3,3)\le \mathbf{139},\ \mathrm{HJ}_{\mathrm{sym}}^\pm(3,3)\le \mathbf{88{,}107}`$; tightened via `hj-vdw-reproducibility v3.0.0` direct Zero-TV SDP + BDRUP to $`\mathrm{HJ}_{\mathrm{sym}}^\pm(3,3)\le 144`$, $`\kappa_{\mathrm{sym}}^\pm(3,3)\le 58`$).
- **Two-Sided Simplex vs. Internal $T_7^{(3)\pm}$ Restricted-Step ($s\le 139$) vs. Exact Unconstrained Distinct Rado Numbers on $[1..N]$:**
  `x+y=2z`: $\le 289$ (1D Zero-TV $\le 465$; one-sided pullback $\le 459$; internal $T_7^{(3)\pm}$ $\le 176{,}215$) vs **`27`**; `x+2y=3z`: $\le 433$ (oriented Gallai $\le 688$; internal $\le 264{,}322$) vs **`29`**; `x+3y=4z`: $\le 577$ (oriented $\le 917$; internal $\le 352{,}429$) vs **`54`**; `2x+3y=5z`: $\le 721$ (oriented $\le 1{,}146$; internal $\le 440{,}536$) vs **`48`**; 2-colour 4-term (distinct-variable pullback tuples `[0,1,5,2]` and `[0,1,4,2]`): `x1+x2+x3=3*x4` $\le 181$ vs **`21`**, `x1+2*x2+2*x3=5*x4` $\le 145$ vs **`14`**.

---

### 3. 1D Gallai Parity SOS, Cyclic Max-Cut SDPs & Banded Zero-TV SDPs (`CERT_1D_*.json`)

| Pattern $S$ | $\kappa_G(S,2) \le$ | Min $N_{\mathrm{SOS}}^* \le$ ($D$) | $G_2(S)$ / $G_2^{\mathrm{cyc}}(S)$ | Cyclic SDP $N_{\mathrm{cyc}} \le$ | Zero-TV 1D Cholesky SDP $N_{\mathrm{SDP}} \le$ |
| :--- | :---: | :---: | :---: | :---: | :---: |
| `4AP_0123` (`{0,1,2,3}`) | **$21$** | **$2{,}128$** ($17$) | $35$ / $13$ | **$67$** | **$275$** (`751`-step DRUP, $b=13$) |
| `G_0124` (`{0,1,2,4}`) | **$21$** | **$2{,}613$** ($17$) | $38$ / $11$ | **$89$** | **$330$** (`2,441`-step DRUP, $b=13$) |
| `G_0125` (`{0,1,2,5}`) | **$23$** | **$3{,}725$** ($16$) | $44$ / $11$ | **$121$** | **$385$** (`3,244`-step DRUP, $b=15$) |
| `G_0126` (`{0,1,2,6}`) | **$21$** | **$4{,}475$** ($17$) | $56$ / $13$ | **$133$** | **$470$** (`13,586`-step DRUP, $b=19$) |
| `G_0134` (`{0,1,3,4}`) | **$21$** | **$2{,}899$** ($17$) | $41$ / $9$ | **$89$** | **$325$** (`2,435`-step DRUP, $b=14$) |
| `G_0145` (`{0,1,4,5}`) | **$23$** | **$3{,}335$** ($16$) | $45$ / $11$ | **$121$** | **$420$** (`4,227`-step DRUP, $b=15$) |
| `G_0156` (`{0,1,5,6}`) | **$21$** | **$3{,}683$** ($17$) | $80$ / $17$ | **$133$** | **$580$** (`22,318`-step DRUP, $b=16$) |
| `G_0137` (`{0,1,3,7}`) | **$21$** | **$4{,}573$** ($17$) | $60$ / $17$ | **$155$** | **$585$** (`36,948`-step DRUP, $b=21$) |
| 3-colour `W33_potts` (`{0,1,2}`) | — | — | $27$ / — | — | **$465$** (`12,524`-step DRUP, $b=12$) |
| 3-colour `G3_013` (`{0,1,3}`) | — | — | — | — | **$1{,}080$** (`65,244`-step DRUP, $b=8$) |

---

### 4. Off-Diagonal Van der Waerden & Zero-Collision Plateau Packing (`CERT_OFFDIAG_VDW.json`)

- **Exact DRUP-verified series $w(r; 2^{r-2}, 3, 3)$ ($r=2\dots 10$):** **`9, 14, 17, 20, 21, 24, 25, 28, 31`** (`139..17,382` steps) with disjoint 3-AP-free collision deficits $2 r_3(N) - p_2(N) \ge 2$ ($\ge 4$ at $r=3$).
- **Zero-Collision Plateau Exactness (`r = 19, 30, 31` & `r = 29`):** Pairing antipalindromic disjoint 3-AP-free witnesses (`N=49: 16+16=32`, `N=65: 19+19=38`, `N=68: 20+20=40`) with standalone disjoint-half reflection-cut DRUP ($r_3(50)\le 16$, `24,120` steps, `1.67 MB`) and 4-block composition DRUP ($r_3(70)\le 20$, `47` files, `693,804` steps) proves:
  - **$w(19; 2^{17}, 3, 3) = 50$**, **$w(30; 2^{28}, 3, 3) = 69$**, **$w(31; 2^{29}, 3, 3) = 70$** (standalone DRUP-verified exact!), and **$66 \le w(29; 2^{27}, 3, 3) \le 68$** (closed to exact `w(29) = 66` via SAT in companion repo [`vdw-exact-research v1.4.0`](https://github.com/ysmouhib/vdw-exact-research)).

---

## Repository Map & Preprint Packages

| Path | Role |
| :--- | :--- |
| [`verify_all_upper_bounds.py`](verify_all_upper_bounds.py) | Standalone Python stdlib-only verifier checking all `272` certificate files |
| [`lean/UpperBoundsFormal.lean`](lean/UpperBoundsFormal.lean) | Pure-kernel Lean 4.35.0 theorems (dichotomy, pullbacks, corner parity, witnesses) |
| [`src/`](src/) | Generators for classical Ramsey LP/SDP (`classical_ramsey_lp_sdp.py`, `ramsey_farkas_dag.py`, `r46_frontier_attack.py`, `flag_blowup_sdp.py`), Potts/Rado (`vdw_rado_frames.py`), 1D Gallai & Zero-TV SDPs (`vdw_parity_potts_sdp.py`), and off-diagonal VdW (`offdiag_vdw_upper.py`) |
| [`certificates/`](certificates/) | JSON dual/SOS/SDP certificates, `.drup` RUP proofs (all `< 10 MB`, zero `.npz`), and SHA-256 [`manifest.json`](certificates/manifest.json) |
| [`tests/test_upper_bounds.py`](tests/test_upper_bounds.py) | End-to-end verification & negative tamper test suite |
| [`docs/METHODOLOGY_AND_TRACKS.md`](docs/METHODOLOGY_AND_TRACKS.md) & [`docs/NOVELTY_AND_SHARING_STRATEGY.md`](docs/NOVELTY_AND_SHARING_STRATEGY.md) | Methodology, soundness proofs, four-tier novelty audit, and dissemination plan |

## Citation & License

Released under the [MIT License](LICENSE). Permanent Zenodo Concept DOI: [`10.5281/zenodo.24862350`](https://doi.org/10.5281/zenodo.24862350). Machine-readable citation metadata is in [`CITATION.cff`](CITATION.cff) and [`.zenodo.json`](.zenodo.json).
