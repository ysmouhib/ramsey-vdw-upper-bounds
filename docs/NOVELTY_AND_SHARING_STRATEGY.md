# Novelty Audit & Dissemination Strategy

## Part I — Four-Tier Honest Novelty Matrix

Every bound in `ramsey-vdw-upper-bounds` is machine-checked in zero-float arithmetic by [`verify_all_upper_bounds.py`](../verify_all_upper_bounds.py), but mathematical **novelty** varies cleanly across four distinct tiers depending on existing published and October 2026 preprint baselines:

### Tier 1 — Unconditional Improvements Over Published Literature (DS1 Rev. #18, Apr 2026)

These bounds use **strictly published** inputs (`TRACK_A_PUBLISHED_DS1_ONLY` — zero dependence on unpublished Oct 2026 preprints) and carry standalone integer Farkas dual proofs:

| Target | DS1 Rev. #18 | Track A Certified | Gain | Method & Sub-LP Tree |
| :--- | :---: | :---: | :---: | :--- |
| **$R_6(3) = R(3,3,3,3,3,3)$** | $1838$ | **$1730$** | **$+108$** | Level-2 Cherry–Triangle LP (`6` Farkas subcerts) |
| **$R_5(3) = R(3,3,3,3,3)$** | $307$ | **$290$** | **$+17$** | Level-2 Cherry–Triangle LP (`17` Farkas subcerts) |
| **$R(4,4,4,4)$** | $6301$ | **$6066$** | **$+235$** | Level-1 Cherry–Triangle LP |
| **$R(3,4,4,4)$** | $1576$ | **$1517$** | **$+59$** | Level-2 Cherry–Triangle LP (`14` subcerts) |
| **$R(3,3,4,4)$** | $450$ | **$432$** | **$+18$** | Level-1 Cherry–Triangle LP *(even beats Dauth's `442` using only published `R(3,4,4)<=77`!)* |
| **$R(3,3,3,4)$** | $149$ | **$146$** | **$+3$** | Level-2 Cherry–Triangle LP (`34` subcerts) |
| **$R(3,5,6)$** | $731$ *(rec)* | **$683$** | **$+48$** | Level-2 Cherry–Triangle LP (`21` subcerts) |
| **$R(4,5,5)$** | $1441$ *(rec)* | **$1404$** | **$+37$** | Level-2 Cherry–Triangle LP (`5` subcerts) |
| **$R(3,3,3,3,4)$** | $900$ *(rec)* | **$871$** | **$+29$** | Certified recurrence from `R_5(3)<=290`, `R(3,3,3,4)<=146` |
| **$R(3,3,4,5)$** | $1079$ *(rec)* | **$1055$** | **$+24$** | Certified recurrence |
| **$R(3,3,3,6)$** | $589$ *(rec)* | **$577$** | **$+12$** | Certified recurrence |
| **$R(3,4,6)$ / $R(3,5,5)$ / $R(3,3,7)$** | $288 / 359 / 136$ | **$276 / 346 / 129$** | $+12 / +13 / +7$ | Level-1 / Level-2 LP *(note: Track B / Dauth pushes these 3-colour targets further via edge censuses)* |

### Tier 2 — Strict Frontier Improvements Over October 2026 Preprints (Track B: Tatarević + `Lachy-Dauth`)

Track B starts from Tatarević (`arXiv:2610.36648`, $R_4(3)\le 61$) **and** every tighter 3-colour/4-colour value in `Lachy-Dauth/ramsey-neighbourhood-counting` (`R(3,3,6)<=86`, `R(3,4,4)<=73`, `R(3,4,5)<=137`, `R(4,4,4)<=198`, `R(3,3,4,4)<=442`, `R(3,4,4,4)<=1521`, `R(4,4,4,4)<=6082`), and pushes the global frontier strictly further:

| Target | Best Track B Baseline (DS1 + Tatarević + Dauth) | Track B Certified | Gain Over Oct 2026 Frontier | Method |
| :--- | :---: | :---: | :---: | :--- |
| **$R_6(3) = R(3,3,3,3,3,3)$** | $1838$ | **$1718$** | **$+120$** *(vs DS1)* | Level-1 Cherry–Triangle LP (`6.99s`) |
| **$R_5(3) = R(3,3,3,3,3)$** | $307$ *(naive `302`)* | **$287$** | **$+20$** *(vs DS1)* / **$+15$** *(vs `302`)* | Level-2 LP (`17` subcerts) *(invariant at `287` even if `R_4(3)<=60`!)* |
| **$R(4,4,4,4)$** | $6082$ *(Dauth)* | **$5938$** | **$+144$** *(breaks `6000` barrier)* | Level-1 Cherry–Triangle LP |
| **$R(3,4,4,4)$** | $1521$ *(Dauth)* | **$1485$** | **$+36$** | Level-2 LP (`21` subcerts) |
| **$R(4,5,5)$** | $1257$ *(rec)* | **$1239$** | **$+18$** | Level-1 LP |
| **$R(3,3,4,5)$** | $1031$ *(rec)* | **$1016$** | **$+15$** | Level-1 LP |
| **$R(3,3,4,4)$** | $442$ *(Dauth)* | **$432$** | **$+10$** | Level-1 LP *(conditional only on DS1 inputs!)* |
| **$R(3,3,3,4)$** | $149$ *(DS1)* | **$146$** | **$+3$** | Level-2 LP (`34` subcerts) |
| **$R(3,3,3,3,4)$** | $900$ *(rec)* | **$867$** | **$+33$** | Certified recurrence |
| **$R(3,3,3,5)$ / $R(3,3,3,6)$ / $R(4,4,5)$** | $318 / 573 / 471$ | **$315 / 571 / 470$** | $+3 / +2 / +1$ | Recurrence / Level-2 LP (`34` subcerts) |

### Tier 3 — New Quantitative Additive Bounds & Exact Off-Diagonal Disjoint-Packing Results

1. **First Explicit Finite Restricted-Dilation 1D Gallai Bounds ($\kappa_G(S,2) \le 21..23$ & Tight Interval Bounds $N_{\mathrm{SOS}}^*(S) \le 2{,}128..4{,}573$):**
   Unlike classical unconstrained Gallai numbers $G_2(S)$ (where finite SAT solves $N \le 80$ directly, incl. $G_2(\{0,1,5,6\})=80$), restricted-step infinite-domain thresholds $\kappa_G(S,2)$ defeat Fourier/density bounds at low explicit constants and cannot be refuted by SAT on $\mathbb{Z}$. Single-homothet slacks break the dyadic $\pi/2^r$ obstruction cleanly to yield $\kappa_G \le 21$ on 6 of 8 four-point patterns (`4AP`, `0124`, `0126`, `0134`, `0156`, `0137`) and $\kappa_G \le 23$ on `{0125}`, `{0145}`, plus cyclic $\mathbb{Z}_N$ Max-Cut SDPs down to $N_{\mathrm{cyc}} \le 67$ (`4AP`) and analytical interval thresholds `2,128 .. 4,573`.
2. **100% Standalone RUP-Verified Two-Sided Potts Rainbow Forcing ($T_7^{(3)\pm} \ge 5$) & Restricted-Step Rado Bounds:**
   Upgrades Paper I's one-sided $\kappa_{\mathrm{sym}}(3,3) \le 159$ to **$\kappa_{\mathrm{sym}}^\pm(3,3) \le 139$** and $\mathrm{HJ}_{\mathrm{sym}}^\pm(3,3) \le 88{,}107$, now fully RUP-certified via an exhaustive $S_3$-canonical cube split, inducing explicit **restricted-step** ($s \le 139$) 3-colour 3-term Rado thresholds on $\mathbb{Z}$ (`176,215` .. `440,536`). *(Crucial distinction below: unconstrained small Rado numbers on $[1..N]$ are exact constants `14..54`, e.g. `27` for `x+y=2z`!)*
3. **Exact DRUP-Certified Off-Diagonal VdW Series $w(r; 2^{r-2}, 3, 3)$ ($r = 2..9$) + Disjoint-Packing Collision Deficits:**
   Through the exact bijection between $r$-colour $(2^{r-2}, 3, 3)$-avoidance and disjoint 3-AP-free packing $|A| + |B| \ge N - (r-2)$, SAT + standalone 2WL `.drup` proofs settle $r = 2..9$ (`9, 14, 17, 20, 21, 24, 25, 28`) and measure exact collision deficits $2r_3(N) - p_2(N) \ge 2..4$.

### Tier 4 — Honest Non-Novelty & Scope Caveats (What NOT to Overclaim)

- **2-Colour $R(5,7) \le 137$ and $R(6,7) \le 288$:** While our pure Cherry-L1 LP strictly beats the naive/pre-2024 recurrence bounds (`143` and `298`) using only `R(5,5)<=46` and `R(6,6)<=160`, Angeltveit & McKay's $(4,5)$ and $(5,5)$ census-based DS1 bounds already establish **$R(5,7) \le 133$** and **$R(6,7) \le 273$**. These two entries are **pedagogical zero-float demonstrations**, NOT new world records.
- **3-Colour Off-Diagonals:** `Lachy-Dauth`'s neighbourhood-counting LP using detailed 2-colour $(3,k)$ and $(4,k)$ edge-count tables already beats our general Cherry-L2 LP on `(3,3,6)` (`86` vs `88`), `(3,3,7)` (`125` vs `129`), `(3,4,4)` (`73` vs `77`), `(3,4,5)` (`137` vs `155`), `(3,4,6)` (`247` vs `276`), `(3,5,5)` (`316` vs `346`), `(3,5,6)` (`622` vs `683`), and `(4,4,4)` (`198` vs `229`).
- **Blow-Up Flag Algebra SDP (`R(K3,K3)<=6`, etc.) & Single-Set $r_3(63..69)\le 20$:** Independent zero-float Cholesky–Gram / CaDiCaL re-verifications of known classical results (Lidický–Pfender 2017; Dybizbański 2012 OEIS `A003002`), not new numerical records.
- **Unconstrained vs. Restricted-Step Rado Numbers:** Unconstrained classical Rado numbers on $[1..N]$ (e.g. $R_3(x+y=2z) = W(3;3) = 27$) allow arbitrary steps $s$ and are explicitly verified separately via SAT in `CERT_RADO_GALLAI_FRAMES.json`; our $176{,}215\dots 440{,}536$ numbers bound the much harder **step-restricted** ($s \le 139$) threshold embedded cleanly from $\Delta_M$.

---

## Part II — Concrete Dissemination & Publication Strategy

### 1. Why Separate Papers Beat One Monolithic Manuscript

Do **NOT** merge classical graph Ramsey LP bounds with Fourier/SOS Gallai/Potts additive Ramsey theory into a single paper — referees in graph Ramsey theory and Fourier/additive combinatorics come from disjoint communities. Instead, execute a **1-Repo, 2-Paper, 1-Survey-Update** strategy:

1. **GitHub + Zenodo Release (`ysmouhib/ramsey-vdw-upper-bounds`, `v1.1.0`):**
   - Already structured to production standard (`verify_all_upper_bounds.py` runs in pure stdlib with zero external packages, `pytest` tamper tests, MIT license, `CITATION.cff`, `.zenodo.json`, CI workflow).
   - Enable GitHub -> Zenodo integration, create annotated tag `v1.1.0` once ready to publish, and embed the resulting `10.5281/zenodo.<ID>` DOI in both papers.
   - *(Note on portfolio architecture: keeping `ramsey-vdw-upper-bounds` separate from `hj-vdw-reproducibility` is right here because the domain shifted from Lean 4 Hales–Jewett formalization to pure-Python Farkas/SDP/DRUP classical Ramsey + additive certificates without Lean toolchain dependencies.)*

2. **Paper A (Short, Fast-Track, High-Citation Computational Combinatorics Note):**
   - **Title:** *New Upper Bounds for Multicolour Classical Ramsey Numbers via Recursive Symmetry-Quotient Cherry–Triangle Linear Programs and Exact Farkas Certificates*
   - **Target Venue:** *arXiv (`math.CO`)* -> *Electronic Journal of Combinatorics* (natural home alongside DS1, Boza, Tatarević, and Dauth) or *Graphs and Combinatorics*.
   - **Core Content (~12–15 pages):**
     - Symmetry-quotient degree-orbit & triangle-orbit LP formulation + recursive Level-2 sub-LP Farkas tree architecture (`Z_SCALE` conditioning + arbitrary-precision integer Farkas dual rounding).
     - Complete Track A (published DS1 Rev. #18 inputs only: $R_6(3)\le 1730$, $R_5(3)\le 290$, $R(4,4,4,4)\le 6066$, $R(3,4,4,4)\le 1517$, $R(3,3,4,4)\le 432$, $R(3,3,3,4)\le 146$) and Track B (augmenting Tatarević $R_4(3)\le 61$ + Dauth's 3-colour table: $R_6(3)\le 1718$, $R_5(3)\le 287$, $R(4,4,4,4)\le 5938$, $R(3,4,4,4)\le 1485$, $R(4,5,5)\le 1239$, $R(3,3,4,5)\le 1016$, $R(4,4,5)\le 470$).
     - Full explicit acknowledgement + comparison with `Lachy-Dauth` (`R(3,3,6)..R(4,4,4)`) and honest attribution of census-based $R(5,7)\le 133, R(6,7)\le 273$.
   - **Direct Action — Email Stanisław Radziszowski (`spr@cs.rit.edu`) & Brendan McKay / Miloš Tatarević / Lachlan Dauth:**
     Right upon posting Paper A on arXiv, send a concise note with the arXiv link, Zenodo DOI, and pure-stdlib verifier (`python verify_all_upper_bounds.py`, zero dependencies) so Track A (`R(3,3,3,4)<=146`, `R(3,3,4,4)<=432`, `R(3,4,4,4)<=1517`, `R(4,4,4,4)<=6066`, `R_5(3)<=290`, `R_6(3)<=1730`) and Track B conditional values can be considered for **DS1 Revision #19**.

3. **Paper B (Additive Combinatorics — Companion Paper or Hales–Jewett Paper II Chapter):**
   - **Title:** *Restricted-Dilation Gallai Homothety Thresholds, Two-Sided Potts Rainbow Forcing, and Off-Diagonal Van der Waerden Packing*
   - **Target Venue:** *arXiv (`math.CO` / `math.NT`)* -> *Discrete Mathematics*, *European Journal of Combinatorics*, or *Experimental Mathematics*.
   - **Core Content:**
     - Two-sided $120^\circ$ Potts rainbow forcing on $T_m^{(3)\pm}$ with $S_3$-canonical cube-split RUP proofs ($\kappa_{\mathrm{sym}}^\pm(3,3)\le 139$, $\mathrm{HJ}_{\mathrm{sym}}^\pm(3,3)\le 88{,}107$) and restricted-step Rado projection theorems.
     - Parity-locked 5-homothet + dyadic-breaking single-homothet rational Fejér–Riesz SOS certificates ($\kappa_G(S,2)\le 21..23$, $N_{\mathrm{SOS}}^*(S)\le 2{,}128..4{,}573$) and exact Cholesky–Gershgorin Cyclic $\mathbb{Z}_N$ Max-Cut SDPs.
     - Exact DRUP-certified off-diagonal Van der Waerden sequence $w(r; 2^{r-2}, 3, 3)$ ($r=2..9$) and disjoint 3-AP-free collision deficits.

---

## Part III — Ready-to-Use Outreach & Preprint Templates

### A. Copy-Pasteable `arXiv:math.CO` Abstract for Paper A

> We establish improved, zero-float machine-certified upper bounds for multicolour classical Ramsey numbers $R(k_1,\dots,k_r)$ ($3 \le r \le 6$) via a symmetry-quotient Cherry–Triangle linear programming hierarchy with recursive Level-2 neighbourhood edge constraints and exact arbitrary-precision integer Farkas dual certificates. Collapsing both degree profiles and monochromatic-free triangles into symmetry orbits and pairing triangle-variable scaling with exact dual rounding, our framework produces standalone proof trees checkable using only the Python standard library.
>
> Strictly separated across two accounting tracks relative to Radziszowski's Dynamic Survey DS1 (Rev. #18, April 2026) and October 2026 preprints (Tatarević $R_4(3)\le 61$ and Dauth's neighbourhood-counting 3-colour bounds): using **only** published DS1 Rev. #18 inputs (Track A), we prove $R(3,3,3,4)\le 146$ ($+3$), $R(3,3,4,4)\le 432$ ($+18$), $R(3,4,4,4)\le 1517$ ($+59$), $R(4,4,4,4)\le 6066$ ($+235$), $R_5(3)\le 290$ ($+17$), and $R_6(3)\le 1730$ ($+108$), together with off-diagonal improvements $R(3,5,6)\le 683$ and $R(4,5,5)\le 1404$. Propagating Track B's October 2026 inputs yields $R(4,4,5)\le 470$, $R(4,5,5)\le 1239$, $R(3,3,4,5)\le 1016$, $R(3,4,4,4)\le 1485$ ($+36$ over Dauth), $R(4,4,4,4)\le 5938$ ($+144$ over Dauth), $R_5(3)\le 287$ ($+20$ over DS1; $+15$ over direct recurrence), and $R_6(3)\le 1718$ ($+120$ over DS1). Full Farkas certificates and a zero-dependency standard-library verifier are openly archived.

### B. Draft Submission Note to Stanisław Radziszowski (`DS1 Rev. #19`)

> **Subject:** New upper bounds for multicolour classical Ramsey numbers (zero-float Farkas certificates)
>
> Dear Prof. Radziszowski,
>
> I am writing to share new upper bounds on several multicolour classical Ramsey numbers for possible inclusion in a future revision of *Small Ramsey Numbers* (DS1), accompanied by standalone exact-integer Farkas dual certificates checkable with zero external dependencies (`python verify_all_upper_bounds.py`, Python 3.11+ stdlib only):
>
> - **Using only published DS1 Rev. #18 inputs (Track A):**
>   $R(3,3,3,4) \le 146$ (from $149$), $R(3,3,4,4) \le 432$ (from $450$), $R(3,4,4,4) \le 1517$ (from $1576$), $R(4,4,4,4) \le 6066$ (from $6301$), $R_5(3) \le 290$ (from $307$), and $R_6(3) \le 1730$ (from $1838$), plus $R(3,5,6)\le 683$, $R(4,5,5)\le 1404$, $R(3,3,3,5)\le 315$, $R(3,3,3,6)\le 577$.
> - **Propagating Tatarević ($R_4(3)\le 61$) and Dauth's Oct 2026 bounds (Track B):**
>   $R(3,4,4,4) \le 1485$, $R(4,4,4,4) \le 5938$, $R_5(3) \le 287$, $R_6(3) \le 1718$, $R(4,4,5) \le 470$, $R(4,5,5) \le 1239$, $R(3,3,4,5) \le 1016$.
>
> Preprint: `<arXiv link>` | Code & Certificates: `https://github.com/ysmouhib/ramsey-vdw-upper-bounds` (DOI: `<Zenodo DOI>`).
>
> Best regards,  
> Younes Mouhib
