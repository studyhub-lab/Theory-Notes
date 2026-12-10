#!/usr/bin/env python3
"""Rebuild and independently replay the exact 16-module SpecGF closure."""
from pathlib import Path
import json
import os
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
ORDER = ["CompactScalarShears","CompactFiniteShears","CompactAllWidthsSL2","CompactTwoColumnRing","PolarSignedSeparation","RelativeScalePolynomial","RegularizedScalarShears","ClippedScalarUniversality","RelativeBlockCusp","RectangularOriginalSeparation","RectangularLowerShears","RectangularWidthOneComplete","RectangularPerspective","GramPencilKernel","RectangularSubcritical","RectangularSharpThreshold"]

def run(*args):
    return subprocess.check_output(args, text=True, cwd=ROOT).strip()

if sys.version_info < (3, 11):
    raise SystemExit("Python 3.11+ is required")
subprocess.run([sys.executable, str(ROOT / "check_source.py")], cwd=ROOT, check=True)
sysroot = Path(run("lake", "env", "lean", "--print-prefix"))
lean_bin = sysroot / "bin"
search = run("lake", "env", "printenv", "LEAN_PATH").split(os.pathsep)
project_build = (ROOT / ".lake" / "build").resolve()
resolved = [(ROOT / s).resolve() for s in search if s]
deps = os.pathsep.join(str(p) for p in resolved if p != project_build and project_build not in p.parents)
if not deps:
    raise SystemExit("No dependency search path; run lake update and lake exe cache get first")
with tempfile.TemporaryDirectory(prefix="specgf-native-replay-") as out:
    for name in ORDER:
        expected = json.loads((ROOT / "receipts" / name / "result.json").read_text())
        argv = [sys.executable, str(ROOT / "replay_one_exact.py"),
                "--source-root", str(ROOT), "--lean-bin", str(lean_bin), "--out", out,
                "--deps", deps, "--module", f"SpecGFAudit.{name}",
                "--git-blob", expected["source_git_blob"]]
        subprocess.run(argv, cwd=ROOT, check=True)
print(f"All {len(ORDER)} modules replayed and axiom-audited.")
