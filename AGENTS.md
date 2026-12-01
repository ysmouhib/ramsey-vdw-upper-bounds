# Agent & Developer Guide (`ramsey-vdw-upper-bounds`)

## Canonical Architecture & Trust Model

- `src/`: Solver engines (`core_exact.py`, `classical_ramsey_lp_sdp.py`, `flag_blowup_sdp.py`, `vdw_rado_frames.py`, `vdw_parity_potts_sdp.py`, `offdiag_vdw_upper.py`). Treated as **untrusted search + certificate emitters**.
- `certificates/`: Machine-readable JSON certificates + DRUP proofs indexed by `certificates/manifest.json` (SHA-256 + byte lengths).
- `verify_all_upper_bounds.py`: **Trusted verification kernel**. Imports ONLY Python stdlib (`argparse`, `fractions`, `hashlib`, `itertools`, `json`, `math`, `pathlib`, `time`). Zero shared code with `src/`, zero `numpy`, zero `pysat`.

## Canonical Invariants & Soundness Rules

1. **Never import `src/`, `numpy`, or `pysat` inside `verify_all_upper_bounds.py`.**
2. **Never commit personal home-directory paths** (e.g., user directories on Windows/Linux) in any tracked file. Always use `Path(__file__).resolve().parent.parent`.
3. **Never alter `certificates/` files without regenerating `certificates/manifest.json`** via `python verify_all_upper_bounds.py --write-manifest` and running `python verify_all_upper_bounds.py && pytest -v`.
4. **Preserve mathematical Track separation:**
   - Track A (`TRACK_A_PUBLISHED_DS1_ONLY`): Published Radziszowski DS1 Rev. #18 inputs only.
   - Track B (`TRACK_B_FRONTIER_2026_OCT`): Track A + Tatarevic (`arXiv:2610.36648`, `R_4(3)<=61`) + `Lachy-Dauth/ramsey-neighbourhood-counting`.
   - 2-Colour Audit: Explicitly distinguishes pre-2024 recurrence re-improvements (`R(5,7)<=137`, `R(6,7)<=288`) from current DS1 census bounds (`133`, `273`).
   - Additive / Rado Audit: Explicitly distinguishes restricted-step Rado bounds ($d \in \{1,\dots,\kappa\}$) from exact classical unconstrained pairwise-distinct Rado numbers.

## Verification Commands

```bash
python verify_all_upper_bounds.py
pytest -v
```
