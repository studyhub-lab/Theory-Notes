# Theory Notes

Selected mathematical results with inspectable proofs and reproducible verification.

## Read and cite

| Resource | DOI |
| --- | --- |
| **Preprint (PDF):** *Symmetric Power-Mean Matrix Moduli: Lean-Verified Results for Real Matrices*, Chengjin Li and Yifan Zeng | [10.5281/zenodo.25021436](https://doi.org/10.5281/zenodo.25021436) |
| **Lean 4 proof archive:** source snapshot and verification excerpt | [10.5281/zenodo.25020585](https://doi.org/10.5281/zenodo.25020585) |

## Additional notes

Each Zenodo v1 record contains both the standalone preprint and its Lean source archive.

| Field | Note and Lean source | Preprint | Zenodo DOI |
| --- | --- | --- | --- |
| Dynamical systems / transformer theory | [An Attracting Period-Two Orbit in Three-Token Causal Softmax Attention](causal-attention-period-two/) | [PDF](causal-attention-period-two/Causal-Attention-Period-Two.pdf) | [10.5281/zenodo.25036038](https://doi.org/10.5281/zenodo.25036038) |
| Formal languages / theoretical computer science | [Strict Descent for Nonerasing Pattern Languages at Upper Excess Three](pattern-language-inclusion/) | [PDF](pattern-language-inclusion/Pattern-Languages-Upper-Excess-Three.pdf) | [10.5281/zenodo.25036057](https://doi.org/10.5281/zenodo.25036057) |
| Optimization / machine learning theory | [A Sharp Width Threshold for Polynomial First Integrals of Scalar-Input Spectral Gradient Flow](specgf-scalar-input-width/) | [PDF](specgf-scalar-input-width/SpecGF-Scalar-Input-Sharp-Width.pdf) | [10.5281/zenodo.25036065](https://doi.org/10.5281/zenodo.25036065) |

## Symmetric power-mean matrix moduli

This note records the real-matrix core of the symmetric-modulus result. For the power-mean symmetric modulus

```text
M_p(X) = ((|X|^p + |Xᵀ|^p) / 2)^(1/p),   |X| = (XᵀX)^(1/2).
```

* **For every real exponent `p ≥ 1` with `p ≠ 2`:** the Lean development constructs real 2×2 counterexamples to the triangle inequality for the induced operator-norm functional, and formalizes their zero-padding lift to every dimension at least two.
* **For `p = 2`:** the Lean development verifies a block-embedding argument establishing the norm axioms for the pullback from a compatible larger-dimensional real norm. The formal theorem states its square-root, norm, orthogonal-invariance, and Gram-invariance hypotheses explicitly.

The quadratic positive case is prior work; it is stated in [Bourin and Zhang, Corollary 6.5](https://arxiv.org/html/2610.30538v1#S6), and the question is [Conjecture 8.7](https://arxiv.org/html/2610.30538v1#S8). Earlier [work by Teng Zhang](https://arxiv.org/html/2602.01463v3#S9) also gives a trace-norm obstruction for `p > 2`. The fixed operator-norm witness is distinct from that trace obstruction. This repository makes no claim of priority for every individual case.

The Lean scope here is real matrices, not a full complex or two-parameter Schatten classification.

## Verify

The package pins Lean and mathlib to 4.28.0. With [Elan](https://github.com/leanprover/elan) installed:

```sh
cd symmetric-modulus-norms/lean
lake exe cache get
lake build
lake env lean Audit.lean
shasum -a 256 -c verification/source-sha256.txt
```

[Audit.lean](symmetric-modulus-norms/lean/Audit.lean) lists the three core declarations. The four proof modules are unchanged from the verified source package; the two entry files in this export narrow the imports and audit. The [archived excerpt](symmetric-modulus-norms/lean/verification/archived-core-excerpt.txt) records the full source package's successful build and the three declarations' axiom reports. It is not a fresh run of this extracted repository.

Cite the preprint for the mathematical exposition and the Lean archive for the formal artifact. For a specific formal result, also give the Lean declaration and the [archived source commit](https://github.com/studyhub-lab/Theory-Notes/tree/9c1ca8f40f860b61a940a9f1407896d33e964fad).
