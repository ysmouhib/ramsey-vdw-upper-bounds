# ramsey-vdw-upper-bounds

[![CI](https://github.com/ysmouhib/ramsey-vdw-upper-bounds/actions/workflows/ci.yml/badge.svg)](https://github.com/ysmouhib/ramsey-vdw-upper-bounds/actions/workflows/ci.yml)
[![Verification](https://img.shields.io/badge/verifier-Python%203.11%2B%20stdlib%20only-brightgreen)](verify_all_upper_bounds.py)
[![Certificates](https://img.shields.io/badge/certificates-82%20SHA--256%20verified-blue)](certificates/manifest.json)
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](LICENSE)

Zero-float machine-checkable upper-bound certificates for **multicolour classical Ramsey numbers**, **restricted-dilation 1D Gallai patterns**, **two-sided Potts rainbow forcing & Rado thresholds**, and **off-diagonal Van der Waerden disjoint packing**—verifiable end-to-end using **only the Python standard library**.

---

## 30-Second Quickstart (Zero External Dependencies)

Verification requires **no** third-party libraries (`numpy`, `scipy`, `pysat`, and solvers are only used if you regenerate certificates from scratch):

```bash
git clone https://github.com/ysmouhib/ramsey-vdw-upper-bounds.git
cd ramsey-vdw-upper-bounds

# Verify all 82 certificate files (Farkas duals, rational Cholesky-Gram SDPs, 2WL DRUP proofs, SAT witnesses)
python verify_all_upper_bounds.py

# Optional: run full verifier + negative tamper regression tests (requires pytest)
pytest tests/test_upper_bounds.py -v
```

> [!TIP]
> To regenerate every JSON and `.drup` certificate from source (`requirements.txt` needed), run `python scripts/regenerate_all.py`.

---

## Headline Verified Upper Bounds

All classical Ramsey claims are split strictly across two accounting tracks so every bound can be evaluated without mixing literature baselines (full accounting rules in [`docs/METHODOLOGY_AND_TRACKS.md`](docs/METHODOLOGY_AND_TRACKS.md)):

- **Track A (`PUBLISHED_DS1_ONLY`):** Inputs restricted strictly to Radziszowski's Dynamic Survey *Small Ramsey Numbers* (DS1 Rev. #18, April 2026) and peer-reviewed tables.
- **Track B (`FRONTIER_2026_OCT`):** Augments Track A with October 2026 preprints: Tatarević ($R_4(3) \le 61$) and [`Lachy-Dauth/ramsey-neighbourhood-counting`](https://github.com/Lachy-Dauth/ramsey-neighbourhood-counting) ($R(3,3,6)\le 86$, $R(3,4,4)\le 73$, $R(3,4,5)\le 137$, $R(4,4,4)\le 198$, $R(3,3,4,4)\le 442$, $R(3,4,4,4)\le 1521$, $R(4,4,4,4)\le 6082$).

### 1. Multicolour Classical Ramsey (`CERT_RAMSEY_TRACK_A.json` & `CERT_RAMSEY_TRACK_B.json`)

| Target | DS1 Rev. #18 | Track A (`PUBLISHED_DS1_ONLY`) | Track B Baseline (DS1 + Oct 2026) | Track B (`FRONTIER_2026_OCT`) | Method |
| :--- | :---: | :---: | :---: | :---: | :--- |
| **$R_6(3) = R(3,3,3,3,3,3)$** | $1838$ | **$1730$** (`+108`) | $1838$ | **$1718$** (`+120`) | Level-2 / Level-1 Cherry–Triangle LP |
| **$R_5(3) = R(3,3,3,3,3)$** | $307$ | **$290$** (`+17`) | $307$ *(naive `302`)* | **$287$** (`+20` / `+15`) | Level-2 LP (`17` subcerts; invariant at $R_4(3)\le 60$) |
| **$R(4,4,4,4)$** | $6301$ | **$6066$** (`+235`) | $6082$ *(Dauth)* | **$5938$** (`+144` vs Dauth) | Level-1 Cherry–Triangle LP |
| **$R(3,4,4,4)$** | $1576$ | **$1517$** (`+59`) | $1521$ *(Dauth)* | **$1485$** (`+36` vs Dauth) | Level-2 LP (`14` / `21` subcerts) |
| **$R(3,3,4,4)$** | $450$ | **$432$** (`+18`) | $442$ *(Dauth)* | **$432$** (`+10` vs Dauth) | Level-1 Cherry–Triangle LP |
| **$R(3,3,3,4)$** | $149$ | **$146$** (`+3`) | $149$ | **$146$** (`+3`) | Level-2 LP (`34` subcerts) |
| **$R(3,3,3,3,4)$** | $900$ *(rec)* | **$871$** (`+29`) | $900$ *(rec)* | **$867$** (`+33`) | Certified recurrence |
| **$R(3,3,4,5)$** | $1079$ *(rec)* | **$1055$** (`+24`) | $1031$ *(rec)* | **$1016$** (`+15`) | Recurrence / Level-1 LP |
| **$R(3,3,3,5)$ / $R(3,3,3,6)$** | $318$ / $589$ | **$315$ / $577$** | $318$ / $573$ | **$315$ / $571$** | Certified recurrence |
| **$R(4,4,5)$ / $R(4,5,5)$** | $542$ / $1441$ | **$538$ / $1404$** | $471$ / $1257$ | **$470$ / $1239$** | Level-2 / Level-1 LP |
| **$R(3,5,6)$** | $731$ *(rec)* | **$683$** (`+48`) | $622$ *(Dauth)* | $622$ *(baseline)* | Track A Level-2 LP (`21` subcerts) |
| **$R(3,4,6)$ / $R(3,5,5)$ / $R(3,3,6)$ / $R(3,3,7)$ / $R(3,4,5)$** | $288 / 359 / 91 / 136 / 157$ | **$276 / 346 / 88 / 129 / 155$** | Dauth (`247..86`) | Dauth baselines | Track A L1/L2 LP |

> [!NOTE]
> **2-Colour Excess & Blow-Up Flag SDP (`CERT_RAMSEY_2COLOR_EXCESS.json`, `CERT_FLAG_BLOWUP_SDP.json`):**
> Pure Cherry-L1 improves $R(5,7)\le 137$ and $R(6,7)\le 288$ over pre-2024 recurrence (`143`, `298`), though Angeltveit–McKay's $(4,5)/(5,5)$ census bounds in DS1 already give **$R(5,7)\le 133$** and **$R(6,7)\le 273$**. Also verified are exact Table 1 excess minima (`0, -1, -3, -5` at `n=49..46`), $R(4,6)\le 41$, and `10` zero-float blow-up Flag Algebra SDP certificates (`R(K_3,K_3)\le 6`, `R(C_4,C_4)\le 7`, `R(K_3,C_4)\le 14`, `R(K_3,K_4)\le 10`, plus `l=5` and $K_4^-$ blow-up barriers).

---

### 2. Two-Sided Potts Rainbow Forcing & Rado Thresholds (`CERT_TWOSIDED_POTTS_SOS.json`, `CERT_RADO_GALLAI_FRAMES.json`)

- **Two-Sided Potts Simplex $T_m^{(3)\pm}$:**
  - **$T_6^{(3)\pm} \ge 2$:** sharp `2`-rainbow witness + standalone `3,717`-step RUP proof $\implies \kappa_{\mathrm{sym}}^\pm(3,3)\le 221,\ \mathrm{HJ}_{\mathrm{sym}}^\pm(3,3)\le 345{,}668$.
  - **$T_7^{(3)\pm} \ge 5$:** sharp `5`-rainbow witness + exhaustive `64`-leaf $S_3$-($1\leftrightarrow 2$)-canonical cube-split RUP proof (`202,458` steps) + exact `Fraction` Fejér–Riesz SOS ($D=20$) $\implies \kappa_{\mathrm{sym}}^\pm(3,3)\le \mathbf{139},\ \mathrm{HJ}_{\mathrm{sym}}^\pm(3,3)\le \mathbf{88{,}107}$.
- **Restricted-Step ($s \le 139$) vs. Exact Unconstrained Distinct Rado Numbers on $[1..N]$:**
  - `x + y = 2z`: **$\le 176{,}215$** *(restricted $s\le 139$)* vs exact unconstrained **$27$** (sharp witness $N=26$)
  - `x + 2y = 3z`: **$\le 264{,}322$** vs exact unconstrained **$29$** ($N=28$)
  - `x + 3y = 4z`: **$\le 352{,}429$** vs exact unconstrained **$54$** ($N=53$)
  - `2x + 3y = 5z`: **$\le 440{,}536$** vs exact unconstrained **$48$** ($N=47$)
  - 2-colour 4-term (from $\mathrm{HJ}_{\mathrm{sym}}(4,2)\le 48$): `x1+x2+x3=3*x4` **$\le 145$** vs exact **$21$** (`20`); `x1+2*x2+2*x3=5*x4` **$\le 241$** vs exact **$14$** (`13`).

---

### 3. 1D Gallai Parity SOS & Cyclic Max-Cut SDP (`CERT_1D_GALLAI_PARITY_SOS.json`, `CERT_1D_GALLAI_MAXCUT_SDP.json`)

Every 4-point Gallai pattern $S$ carries rational Fejér–Riesz SOS certificates (minimum dilation bound $\kappa_G(S,2)$ at $D_{\min}$, and tighter finite-interval bound $N_{\mathrm{SOS}}^*$ at $D\in\{16,17\}$) plus an exact Cholesky–Gershgorin Cyclic $\mathbb{Z}_N$ Max-Cut SDP:

| Pattern $S$ | $D_{\min}$ | $\kappa_G(S,2) \le$ | $N_{\mathrm{SOS}}^*(D_{\min}) \le$ | Min $N_{\mathrm{SOS}}^* \le$ ($D$) | $G_2(S)$ (`[1..N]`) | $G_2^{\mathrm{cyc}}(S)$ | Cyclic SDP $N_{\mathrm{cyc}} \le$ |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `4AP_0123` (`{0,1,2,3}`) | $11$ | **$21$** | $21{,}382$ | **$2{,}128$** ($17$) | $35$ | $13$ | **$67$** |
| `G_0124` (`{0,1,2,4}`) | $11$ | **$21$** | $53{,}022$ | **$2{,}613$** ($17$) | $38$ | $11$ | **$89$** |
| `G_0125` (`{0,1,2,5}`) | $12$ | **$23$** | $8{,}984$ | **$3{,}725$** ($16$) | $44$ | $11$ | **$121$** |
| `G_0126` (`{0,1,2,6}`) | $11$ | **$21$** | $33{,}863$ | **$4{,}475$** ($17$) | $56$ | $13$ | **$133$** |
| `G_0134` (`{0,1,3,4}`) | $11$ | **$21$** | $27{,}697$ | **$2{,}899$** ($17$) | $41$ | $9$ | **$89$** |
| `G_0145` (`{0,1,4,5}`) | $12$ | **$23$** | $11{,}269$ | **$3{,}335$** ($16$) | $45$ | $11$ | **$121$** |
| `G_0156` (`{0,1,5,6}`) | $11$ | **$21$** | $165{,}711$ | **$3{,}683$** ($17$) | $80$ | $17$ | **$133$** |
| `G_0137` (`{0,1,3,7}`) | $11$ | **$21$** | $42{,}611$ | **$4{,}573$** ($17$) | $60$ | $17$ | **$155$** |

---

### 4. Off-Diagonal Van der Waerden & Disjoint Packing (`CERT_OFFDIAG_VDW.json`)

Exact SAT + standalone `.drup` refutations certify $w(r; 2^{r-2}, 3, 3)$ for $r=2\dots 9$ (`9, 14, 17, 20, 21, 24, 25, 28`) and exact disjoint 3-AP-free collision deficits $2r_3(N) - p_2(N) \ge 2$ (`>= 4` at $r=3, N=14$); CaDiCaL solver status entries also confirm $r_3(63)\le 20,\ r_3(65)\le 20,\ r_3(67)\le 20$ (Dybizbański 2012, without `.drup` archives due to size), while $w(29; 2^{27}, 3, 3)$ at $N=65$ (`target_sum = 65 - 27 = 38`) hits `BUDGET_REACHED` (higher $r=29..31$ bounds are tracked separately in the `upper_bounds_vdw_and_ramsey` SAT package).

---

## Repository Map & Further Documentation

| Path | Role |
| :--- | :--- |
| [`verify_all_upper_bounds.py`](verify_all_upper_bounds.py) | Standalone Python stdlib-only verifier checking all 82 certificate files |
| [`src/`](src/) | Generators for classical Ramsey LP/SDP (`classical_ramsey_lp_sdp.py`, `flag_blowup_sdp.py`), Potts/Rado (`vdw_rado_frames.py`), 1D Gallai (`vdw_parity_potts_sdp.py`), and off-diagonal VdW (`offdiag_vdw_upper.py`) |
| [`certificates/`](certificates/) | JSON dual/SOS/SDP certificates, `.drup` RUP proofs (`offdiag_r*_*.drup`, `T6_twosided_ge2.drup`, `T7_cube_*.drup`), and SHA-256 [`manifest.json`](certificates/manifest.json) |
| [`tests/test_upper_bounds.py`](tests/test_upper_bounds.py) | End-to-end verification & negative tamper test suite |
| [`docs/METHODOLOGY_AND_TRACKS.md`](docs/METHODOLOGY_AND_TRACKS.md) | Track A vs. Track B rules, Farkas conditioning, DRUP canonical cube-splitting, and Cholesky–Gram SDP methodology |
| [`docs/NOVELTY_AND_SHARING_STRATEGY.md`](docs/NOVELTY_AND_SHARING_STRATEGY.md) | Four-tier honest novelty evaluation and two-paper + Zenodo + DS1 dissemination roadmap |
| [`CONTRIBUTING.md`](CONTRIBUTING.md) & [`AGENTS.md`](AGENTS.md) | Development workflow and invariants (`stdlib`-only verifier, zero personal paths) |

---

## Citation & License

Released under the [MIT License](LICENSE). Machine-readable citation metadata is in [`CITATION.cff`](CITATION.cff) and [`.zenodo.json`](.zenodo.json).
