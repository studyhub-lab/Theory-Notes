# Lean artifact: An Attracting Period-Two Orbit in Three-Token Causal Softmax Attention

Chengjin Li and Yifan Zeng

The entry point, `AttentionCycle.raw_three_token_attractor`, gives an attracting two-cycle for the original discrete causal softmax layer with three planar unit tokens. At any prescribed positive step \(h\), choose \(Q=K=0\) and \(V=(3/h)\begin{pmatrix}7&-85/6\\0&1\end{pmatrix}\). Repeating this one layer alternates between two explicit states; all three tokens can be perturbed within a full open basin and then converge to the two phase limits. The claim is not about fixed \(V\) for varying \(h\), an open weight regime, or trained models.

## Replay

Install [elan](https://github.com/leanprover/elan) and run from this folder. The five proof modules use only each other and the pinned mathlib dependency. No unpublished repository, test data, GPU, or cached project objects are required. Allow time and disk space for the initial dependency download.

```sh
shasum -a 256 -c source-sha256.txt
lake update
lake exe cache get
lake build
for module in Layer Estimates Basin Attractor Original; do
  lake env leanchecker --verbose "AttentionCycle.$module" || exit 1
done
lake env lean Verification.lean
python3 matrix_control.py | diff -u matrix_control.json -
```

The `Verification.lean` file prints axiom dependencies for key declarations. The permitted trusted Lean axioms are `propext`, `Quot.sound`, and `Classical.choice`. `receipts/` contains historical source-matched elaboration, official independent kernel replay, and full module-owned theorem axiom audit receipts on Linux for all five modules. These are not new clean-build transcripts of the repackaged standalone Lake project. The rational Python diagnostic reproduces both exact transitions and their linearization; the Lean proof does not depend on it.

Rights are retained. The publication and its archive record are linked in the public project's README.
