<div align="center">
  <h1>Theory Notes</h1>
  <p><strong>Proofs, counterexamples, and formal verification</strong></p>
  <p>
    <a href="#verification"><img src="https://img.shields.io/badge/Proofs-Lean_4.28.0-5B46AE" alt="Lean 4.28.0"></a>
    <a href="#verification"><img src="https://img.shields.io/badge/Library-mathlib-4353A4" alt="mathlib"></a>
    <a href="#verification"><img src="https://img.shields.io/badge/Checks-Python-3776AB?logo=python&amp;logoColor=white" alt="Python"></a>
    <a href="#citation"><img src="https://img.shields.io/badge/Archive-Zenodo-1682D4" alt="Zenodo"></a>
  </p>
  <p>
    <a href="#overview">Overview</a> · <a href="#research-directions">Research directions</a> · <a href="#quick-start">Quick start</a> · <a href="#verification">Verification</a> · <a href="#citation">Citation</a> · <a href="README.zh-CN.md">中文索引</a>
  </p>
</div>

## Overview

Selected research notes by **Chengjin Li and Yifan Zeng**. Each note states the result, its assumptions, and what it does not resolve. The public collection includes preprints and the Lean sources needed to inspect the stated formal results.

## Research directions

**12 December 2026 update.** The gap-two descent note extends to 28 double variables without a fixed-letter count condition, and to 73 over a three-symbol alphabet. A new attention note describes a local transition to period two. The existing Lean and Zenodo archives do not cover these updates.

<table>
  <thead>
    <tr><th>Field</th><th>Research note</th><th>Result and scope</th><th>Materials and verification</th></tr>
  </thead>
  <tbody>
    <tr>
      <td><strong>Matrix analysis</strong></td>
      <td><a href="symmetric-modulus-norms/">Symmetric power-mean matrix moduli</a></td>
      <td>In the real-matrix setting, every exponent except <i>p</i> = 2 has an operator-norm counterexample. The quadratic positive result is prior work; its Lean formulation states compatibility assumptions explicitly.</td>
      <td><a href="https://zenodo.org/records/25021436/files/Symmetric-Power-Mean-Matrix-Moduli-Review-v6.pdf?download=1">PDF</a> · <a href="symmetric-modulus-norms/lean/">Lean</a><br><a href="https://doi.org/10.5281/zenodo.25021436">Zenodo preprint</a><br><a href="https://doi.org/10.5281/zenodo.25020585">Zenodo Lean archive</a></td>
    </tr>
    <tr>
      <td><strong>Transformer theory / dynamical systems</strong></td>
      <td><a href="causal-attention-period-two/">An attracting period-two orbit in causal attention</a></td>
      <td>One explicit three-token layer has an attracting two-cycle. The basin allows all three tokens to move; no general Transformer convergence claim is made.<br><strong>New:</strong> <a href="causal-attention-period-two/matched-causal-convergence.md">Point convergence with tied biases</a> for the specified planar and common rank-one matched models. <a href="causal-attention-period-two/score-mismatch-bifurcation.md">Score mismatch and onset of a two-cycle</a> in a separate two-token example.</td>
      <td><a href="causal-attention-period-two/Causal-Attention-Period-Two.pdf">PDF</a> · <a href="causal-attention-period-two/lean/">Lean</a><br><a href="https://doi.org/10.5281/zenodo.25036038">Zenodo preprint + Lean</a></td>
    </tr>
    <tr>
      <td><strong>Formal languages / theoretical computer science</strong></td>
      <td><a href="pattern-language-inclusion/">Strict descent for nonerasing pattern languages</a></td>
      <td>Proves the strict-descent part of Luo’s conjecture for upper excess at most 3, with no bound on pattern length. The unrestricted conjecture remains open.<br><strong>New:</strong> <a href="pattern-language-inclusion/length-gap-two-descent.md">Gap-two descent through 28 double variables (73 over three symbols)</a>.</td>
      <td><a href="pattern-language-inclusion/Pattern-Languages-Upper-Excess-Three.pdf">PDF</a> · <a href="pattern-language-inclusion/lean/">Lean</a><br><a href="https://doi.org/10.5281/zenodo.25036057">Zenodo preprint + Lean</a></td>
    </tr>
    <tr>
      <td><strong>Numerical linear algebra</strong></td>
      <td><a href="nystrom-kernel-column-selection/">Nyström column selection from kernel products</a></td>
      <td>With a relative gap and a near-block leading projector, selects exactly <i>k</i> original columns with a guarantee on the original-matrix loss.</td>
      <td>Analytic note; no Lean archive or DOI</td>
    </tr>
    <tr>
      <td><strong>Machine learning theory / optimization</strong></td>
      <td><a href="specgf-scalar-input-width/">Sharp width threshold for scalar-input SpecGF</a></td>
      <td>In the positively regularized continuous flow, a nonconstant polynomial first integral exists exactly when the latent width exceeds the output dimension. This does not address discrete Muon.</td>
      <td><a href="specgf-scalar-input-width/SpecGF-Scalar-Input-Sharp-Width.pdf">PDF</a> · <a href="specgf-scalar-input-width/lean/">Lean</a><br><a href="https://doi.org/10.5281/zenodo.25036065">Zenodo preprint + Lean</a></td>
    </tr>
  </tbody>
</table>

## Quick start

1. **Read** the PDF for the statement and proof.
2. **Inspect** the Lean source and its README for the exact declarations, pinned dependencies, and replay commands.
3. **Archive or cite** a specific version using its Zenodo DOI.

## Verification

The packages use Lean 4.28.0 and pinned mathlib dependencies. Archived build, kernel replay, and axiom reports are identified per project. Those logs document the stated source snapshots; they are not fresh rebuilds of the public exports. Numerical checks and results outside the formalized scope are identified separately.

## Citation

For the new analytic notes, cite the note at a pinned Git commit. They have no separate DOI and are not included under the archived DOIs below.

To cite a mathematical result, copy the BibTeX entry for its preprint. Each DOI identifies a specific version. [Download all entries as a BibTeX file](CITATIONS.bib).

### Symmetric power-mean matrix moduli

```bibtex
@misc{LiZeng2026MatrixModuli,
  author       = {Li, Chengjin and Zeng, Yifan},
  title        = {{Symmetric Power-Mean Matrix Moduli: Lean-Verified Results for Real Matrices}},
  year         = {2026},
  howpublished = {Zenodo},
  note         = {Preprint, version v1},
  doi          = {10.5281/zenodo.25021436},
  url          = {https://doi.org/10.5281/zenodo.25021436}
}
```

### Causal attention period-two orbit

```bibtex
@misc{LiZeng2026CausalAttentionCycle,
  author       = {Li, Chengjin and Zeng, Yifan},
  title        = {{An Attracting Period-Two Orbit in Three-Token Causal Softmax Attention}},
  year         = {2026},
  howpublished = {Zenodo},
  note         = {Preprint, version v1},
  doi          = {10.5281/zenodo.25036038},
  url          = {https://doi.org/10.5281/zenodo.25036038}
}
```

### Nonerasing pattern-language descent

```bibtex
@misc{LiZeng2026PatternLanguageDescent,
  author       = {Li, Chengjin and Zeng, Yifan},
  title        = {{Strict Descent for Nonerasing Pattern Languages at Upper Excess Three}},
  year         = {2026},
  howpublished = {Zenodo},
  note         = {Preprint, version v1},
  doi          = {10.5281/zenodo.25036057},
  url          = {https://doi.org/10.5281/zenodo.25036057}
}
```

### Scalar-input SpecGF width threshold

```bibtex
@misc{LiZeng2026SpecGFWidth,
  author       = {Li, Chengjin and Zeng, Yifan},
  title        = {{A Sharp Width Threshold for Polynomial First Integrals of Scalar-Input Spectral Gradient Flow}},
  year         = {2026},
  howpublished = {Zenodo},
  note         = {Preprint, version v1},
  doi          = {10.5281/zenodo.25036065},
  url          = {https://doi.org/10.5281/zenodo.25036065}
}
```

### Matrix moduli: companion Lean artifact

Use this separate entry when citing the matrix proof sources or verification artifact itself. The other three preprints share their DOI with the accompanying Lean ZIP.

```bibtex
@misc{LiZeng2026MatrixModuliLean,
  author       = {Li, Chengjin and Zeng, Yifan},
  title        = {{Symmetric Power-Mean Matrix Moduli: Lean-Verified Results for Real Matrices}},
  year         = {2026},
  howpublished = {Zenodo},
  note         = {Lean software artifact, version v1},
  doi          = {10.5281/zenodo.25020585},
  url          = {https://doi.org/10.5281/zenodo.25020585}
}
```
