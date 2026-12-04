#!/usr/bin/env python3
"""
scripts/regenerate_all.py --
  Working-directory-independent end-to-end certificate regeneration +
  manifest update + pure-stdlib verification + pytest runner.
"""
from __future__ import annotations

import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def _run(cmd: list[str], label: str) -> None:
    print(f"\n>>> [{label}] {' '.join(cmd)}", flush=True)
    t0 = time.perf_counter()
    res = subprocess.run(cmd, cwd=str(ROOT), check=False)
    dt = time.perf_counter() - t0
    if res.returncode != 0:
        raise SystemExit(f"Step '{label}' failed with exit code {res.returncode} ({dt:.2f}s)")
    print(f"<<< [{label}] completed in {dt:.2f}s", flush=True)


def main() -> int:
    py = sys.executable
    _run([py, str(ROOT / "src" / "classical_ramsey_lp_sdp.py"), "--mode", "all"], "Classical Ramsey Track A/B & 2-Colour")
    _run([py, str(ROOT / "src" / "r46_frontier_attack.py")], "R(4,6) Frontier Proof & Obstruction Census")
    _run([py, str(ROOT / "src" / "flag_blowup_sdp.py")], "Blow-up Flag Algebra SDP")
    _run([py, str(ROOT / "src" / "vdw_rado_frames.py")], "Two-Sided Potts RUP/SOS & Rado")
    _run([py, str(ROOT / "src" / "vdw_parity_potts_sdp.py")], "1D Gallai Parity SOS & Cyclic Max-Cut SDP")
    _run([py, str(ROOT / "src" / "offdiag_vdw_upper.py")], "Off-Diagonal VdW & r_3")
    _run([py, str(ROOT / "verify_all_upper_bounds.py"), "--write-manifest"], "Write Manifest & Stdlib Verify")
    _run([py, "-m", "pytest", "-v"], "Pytest Verification & Tamper Suite")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
