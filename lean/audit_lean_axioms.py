#!/usr/bin/env python3
"""Static lint, Lean 4 compile, and kernel axiom check for UpperBoundsFormal.lean."""
from __future__ import annotations

import argparse
import re
import shutil
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
UPPER_FORMAL = Path(__file__).resolve().parent / "UpperBoundsFormal.lean"

FORBIDDEN = [
    ("sorry", re.compile(r"\bsorry\b")),
    ("admit", re.compile(r"\badmit\b")),
    ("native_decide", re.compile(r"\bnative_decide\b")),
    ("@[extern]", re.compile(r"@\[[^\]]*\bextern\b")),
    ("@[csimp]", re.compile(r"@\[[^\]]*\bcsimp\b")),
    ("unsafe", re.compile(r"\bunsafe\b")),
    ("axiom", re.compile(r"(?m)^\s*(?:private\s+|protected\s+)?axiom\b")),
]


def strip_lean_comments_and_strings(text: str) -> str:
    out: list[str] = []
    i, n = 0, len(text)
    block_depth, in_line, in_str = 0, False, False
    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        if in_line:
            out.append("\n" if ch == "\n" else " ")
            if ch == "\n":
                in_line = False
            i += 1
        elif block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                out.extend((" ", " "))
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                out.extend((" ", " "))
                i += 2
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
        elif in_str:
            if ch == "\\" and i + 1 < n:
                out.extend((" ", "\n" if nxt == "\n" else " "))
                i += 2
            else:
                if ch == '"':
                    in_str = False
                out.append("\n" if ch == "\n" else " ")
                i += 1
        elif ch == "-" and nxt == "-":
            in_line = True
            out.extend((" ", " "))
            i += 2
        elif ch == "/" and nxt == "-":
            block_depth = 1
            out.extend((" ", " "))
            i += 2
        elif ch == '"':
            in_str = True
            out.append(" ")
            i += 1
        else:
            out.append(ch)
            i += 1
    return "".join(out)


def audit_static() -> None:
    cleaned = strip_lean_comments_and_strings(UPPER_FORMAL.read_text(encoding="utf-8"))
    for label, pat in FORBIDDEN:
        m = pat.search(cleaned)
        if m:
            ln = cleaned[: m.start()].count("\n") + 1
            raise AssertionError(f"Forbidden token {label!r} in UpperBoundsFormal.lean:{ln}")


def audit_kernel() -> int:
    if shutil.which("lean") is None:
        raise RuntimeError("`lean` executable not found on PATH.")
    subprocess.run(["lean", str(UPPER_FORMAL)], cwd=ROOT, check=True)
    src = UPPER_FORMAL.read_text(encoding="utf-8")
    metaprog = (
        "import Lean\n"
        + src
        + """
open Lean in
#eval show Elab.Command.CommandElabM Unit from do
  let env ← getEnv
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let mut total : Nat := 0
  let mut bad : List String := []
  for (name, cinfo) in env.constants.toList do
    let s := name.toString
    if (s.startsWith "UpperBoundsFormal." || (env.getModuleIdxFor? name).isNone) && !cinfo.isUnsafe then
      match cinfo with
      | .thmInfo _ =>
        if !(name.isInternal && (env.getModuleIdxFor? name).isSome) then
          total := total + 1
          let axs ← collectAxioms name
          for ax in axs do
            if !allowed.contains ax then
              bad := s!"{name}: [{String.intercalate ", " (axs.toList.map toString)}]" :: bad
      | _ => pure ()
  IO.println s!"UPPER_AXIOMS total={total} bad={bad.length}"
  if !bad.isEmpty then
    for msg in bad do
      IO.eprintln s!"FORBIDDEN_AXIOM {msg}"
    throwError "Forbidden axioms found in UpperBoundsFormal"
"""
    )
    proc = subprocess.run(["lean", "--stdin"], input=metaprog, text=True, capture_output=True, cwd=ROOT)
    out = proc.stdout + "\n" + proc.stderr
    if proc.returncode != 0:
        raise RuntimeError(f"UpperBoundsFormal axiom audit failed:\n{out}")
    m = re.search(r"UPPER_AXIOMS total=(\d+) bad=(\d+)", out)
    if not m:
        raise RuntimeError(f"Missing UPPER_AXIOMS output:\n{out}")
    total, bad = int(m.group(1)), int(m.group(2))
    assert bad == 0 and total > 0
    return total


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--static-only", action="store_true")
    args = ap.parse_args()
    audit_static()
    if args.static_only:
        print("[OK] Static Lean lint clean for lean/UpperBoundsFormal.lean (0 sorry, 0 native_decide).")
        return
    total = audit_kernel()
    print(f"[OK] Pure-kernel Lean 4.35.0 audit PASS: {total} UpperBoundsFormal `.thmInfo` decls (0 sorryAx, 0 native_decide).")


if __name__ == "__main__":
    main()
