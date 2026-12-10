# Strict Descent for Nonerasing Pattern Languages at Upper Excess Three

**Chengjin Li and Yifan Zeng (equal contribution)**

## Statement

Let the terminal alphabet have decidable equality and at least two letters. Let p
be a nonempty pattern and q be any pattern. If L(p) is properly contained in L(q)
and the excess of q is at most 3, then the Luo measure strictly decreases from
p to q. Here excess is length minus the number of distinct variables and the Luo
measure is length plus excess. Substitutions are nonerasing. Both pattern
lengths and the positions of literals are unrestricted.

This verifies a bounded-excess instance of Conjecture 1 in
[Wei Luo's COLT 2005 note](https://doi.org/10.1007/11503415_48)
([author-prepared version](https://arxiv.org/abs/2605.30389)). It does not settle
the full conjecture or certify the distinct excess-four proof.

## Reproduce

Requirements: Elan (Lean 4.28.0), Git, and sufficient time/CPU for a mathlib build
or cache. The package pins mathlib's 4.28.0 release commit. It is source-only:
no pre-built Lean objects, dependencies, or executables are bundled. Run from the
extracted artifact directory:

```sh
python3 verify_sources.py
lake update
lake exe cache get
lake build
lake env lean CheckTheorem.lean
lake env leanchecker PatternOriginalAllExcessThree
```

`verify_sources.py` checks the transitive source closure and fingerprints, not
the mathematical claim. `CheckTheorem.lean` independently restates the entry
statement and prints its transitive axioms. The expected entries are
`Classical.choice`, `Quot.sound`, and `propext`. `leanchecker` checks the compiled
target's declarations from the environment of its imports.

## Verification and scope

The main theorem is `E3CompleteOriginal.all_upper_excess_at_most_three`.
`verification/original/` contains the archived individual target's successful
elaboration, independent Lean kernel replay and axiom audit. These receipts
record the original Linux build. This public extract was checked for exact
project-source fingerprints (404 transitively reachable project modules,
including 14 original manifest boundary dependencies) and a closed import
graph. A fresh from-source build of the standalone extract was not performed
for the export. Rebuilt binary hashes can differ across build environments.

Repository: https://github.com/studyhub-lab/Theory-Notes

All rights reserved. No additional license is granted by this distribution.
