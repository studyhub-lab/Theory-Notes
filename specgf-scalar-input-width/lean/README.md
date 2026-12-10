# Scalar-input SpecGF: a sharp threshold for polynomial conservation

This is a standalone Lean source artifact for **A Sharp Width Threshold for Polynomial First Integrals of Scalar-Input Spectral Gradient Flow**, by Chengjin Li and Yifan Zeng. The theorem holds for every fixed real 1×n target and positive regularization, for every positive output dimension n and hidden width r. A nonconstant real polynomial first integral exists exactly when r ≥ n + 1. This does not classify every above-threshold invariant or claim a result about discrete Muon. The Lean hypothesis is initially stated on the locus where both gradient blocks are nonzero; the separate polynomial identities extend over all factor states.

## Main declarations

- `SpecGFAudit.RectangularOriginal.actual_nonconstant_exists_iff`
- `SpecGFAudit.RectangularOriginal.actual_subcritical_iff_constant`
- `SpecGFAudit.RectangularOriginal.determinant_witness_integral`
- `SpecGFAudit.RectangularOriginal.determinant_witness_nonconstant`

## Reproduce

This extract carries all 16 project-owned source modules in the transitive import closure. It does not bundle Mathlib, binaries, or compiled objects. `lean-toolchain` pins Lean 4.28.0 and `lakefile.toml` pins Mathlib to `8f9d9cff6bd728b17a24e163c9402775d9e6a365`. Install Elan and that Lean release, then use:

```sh
lake update
lake exe cache get
lake build +SpecGFAudit.RectangularSharpThreshold
python3 check_source.py
python3 replay.py
```

The optional replay needs Python 3.11 or later. It re-elaborates the captured source modules in dependency order in a fresh temporary directory, then uses Lean's official replay function on each exact module and checks the transitive axiom lists. The main result and all 15 project dependencies have archived successful receipts in `receipts/`. These receipts are from the archived source builds, not a fresh replay of this public package. `check_source.py` verifies byte identity against their Git blobs and SHA-256 digests; it does not run Lean. `SOURCE-SHA256.txt` also covers the pin files and replay helper.

No new license is granted for the authored material. Mathlib and other upstream dependencies retain their own licenses.
