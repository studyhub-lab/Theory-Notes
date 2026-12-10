#!/usr/bin/env python3
"""Check bundled source fingerprints and the exact declared import closure."""
import hashlib
import json
import re
from pathlib import Path

root = Path(__file__).resolve().parent
doc = json.loads((root / 'verification/source-export.json').read_text())
records = {r['module']: r for r in doc['sourceRecords']}
assert len(records) == doc['sourceModuleCount']
externals = set(doc['externalImports'])
seen = set()

def verify(name):
    if name in seen or name in externals:
        return
    row = records[name]
    seen.add(name)
    assert row['path'] == name.replace('.', '/') + '.lean'
    raw = (root / row['path']).read_bytes()
    assert hashlib.sha256(raw).hexdigest() == row['sha256'], name
    assert hashlib.sha1(f'blob {len(raw)}\0'.encode() + raw).hexdigest() == row['gitBlob'], name
    imports = [
        item
        for line in raw.decode().splitlines()
        if re.match(r'^(?:public |meta )*import ', line)
        for item in re.sub(r'^(?:public |meta )*import ', '', line).split(' --', 1)[0].split()
        if not item.startswith('--')
    ]
    assert imports == row['imports'], name
    for dep in imports:
        verify(dep)

verify(doc['entry'])
assert seen == set(records)
print(f'Checked {len(seen)} Lean source modules and their import graph.')
