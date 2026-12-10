#!/usr/bin/env python3
"""Check included source bytes and archived receipts; this does not execute Lean."""
import hashlib
import json
import re
from pathlib import Path

root = Path(__file__).resolve().parent
modules = sorted((root / "SpecGFAudit").glob("*.lean"))
assert len(modules) == 16
names = {x.stem for x in modules}
for file in modules:
    b = file.read_bytes()
    receipt = json.loads((root / "receipts" / file.stem / "result.json").read_text())
    assert receipt["source_bytes"] == len(b), file
    assert receipt["source_sha256"] == hashlib.sha256(b).hexdigest(), file
    assert receipt["source_git_blob"] == hashlib.sha1(b"blob " + str(len(b)).encode() + b"\0" + b).hexdigest(), file
    assert all(receipt[key]["exit"] == 0 for key in ("elaboration", "recheck_from_imports", "axiom_run")), file
    assert not receipt["sorryAx"] and not receipt["additional_axioms"], file
    imports = set(re.findall(r"^import SpecGFAudit\.([a-zA-Z0-9_]+)", b.decode(), re.M))
    assert imports <= names, (file, imports - names)
for line in (root / "SOURCE-SHA256.txt").read_text().splitlines():
    sha, name = line.split("  ", 1)
    assert hashlib.sha256((root / name).read_bytes()).hexdigest() == sha, name
print("16 source blobs, import paths, pinned files, and archived receipts verified. Lean was not run.")
