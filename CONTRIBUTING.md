# Contributing to `ramsey-vdw-upper-bounds`

Thank you for contributing to reproducible, zero-float machine-verified bounds in Ramsey and additive combinatorics.

## Non-Negotiable Repository Standards

1. **Zero-Shared-Code Independent Verification:**
   - Every certificate in `certificates/` must pass `python verify_all_upper_bounds.py` using **only** the Python standard library (`numpy` and `pysat` are strictly forbidden inside `verify_all_upper_bounds.py`).
   - Do not weaken `certificates/manifest.json` SHA-256 verification or relax assertions in `tests/test_upper_bounds.py`.

2. **Strict Separation of Literature Baselines (Track A vs Track B vs Pre-2024 Excess Audit):**
   - Never mix unpublished Oct 2026 preprints into `TRACK_A_BASE`.
   - Cite `DS1 Rev. #18 (Apr 2026)` exact census values faithfully (`R(5,7)<=133`, `R(5,8)<=194`, `R(6,7)<=273`).

3. **No Personal Paths or Large Blobs in Git History:**
   - Do not commit absolute workstation paths (Windows, macOS, or Linux user home directories), virtual environments, `.env` files, or single files > 10 MB.
   - Always resolve paths relative to `Path(__file__).resolve().parent.parent`.

4. **Pre-PR Verification Checklist:**
   ```bash
   python verify_all_upper_bounds.py
   pytest -v
   ```
   All tests and negative tamper checks must pass after your final edit.
