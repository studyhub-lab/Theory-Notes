# Point convergence for matched causal attention with tied biases

*Research update, 11 December 2026 · Analytic proof and exact checks in the research record; not Lean-formalized.*

## Result

Consider a depth-shared causal attention layer with synchronous, unit-normalized residual updates. The heads use separate softmaxes, fixed finite causal masks that retain the self token, positive temperatures, and positive-semidefinite value matrices $W_h$. Head $h$ uses the matched score matrix $\beta_h W_h$. The update uses the gain-preserving head mixing and a positive step $\eta$ with $\eta\max_h\|W_h\|_{\mathrm{op}}<1$.

Suppose the states are two-dimensional and all active heads share the same strict leading axis, or the initial states lie in a common invariant plane on which the heads’ restrictions share that axis. **Every such unit initialization converges to a fixed state**, for every fixed finite sequence length. Biases may all be zero or tied by relative distance; they need not vary independently from row to row. The same all-start conclusion holds for heads with a common rank-one range in arbitrary ambient dimension, via an exact two-dimensional reduction.

## Proof idea and limits

Causality lets the proof proceed one token at a time. Once earlier tokens converge, the limiting update for the next token is governed by a potential on the circle. The strict axis gap rules out a flat potential: on complexifying the circle, the self term has the dominant growth. The real analytic potential thus has finitely many stationary points, so the connected limiting set for the token reduces to one point. The rank-one case reduces to the projected coordinate and the length of the orthogonal component.

The limit can depend on the initialization; the theorem does not assert consensus, a uniform convergence rate, or convergence for generic pretrained Transformers. It concerns a different layer class from the [published attracting two-cycle](README.md); that counterexample and its archived DOI are unchanged.

## 中文

在上述**因果掩码保留自身、各头分别做 softmax、匹配的打分和值矩阵、正温度与小步长**条件下，对任意固定的有限序列长度，若状态是二维的且各头有同一严格主轴，或初始状态位于各头共享同一严格主轴的共同不变平面，**从任意单位初始状态都会收敛到某个固定状态**。偏置可以为零，也可以按相对距离共享。各头共享同一秩一值域时，可用精确的二维约化把结果扩展到任意环境维数。不同起点未必收敛到同一点；这不是任意 Transformer 的收敛定理，也不改动原有二周期反例。此处是解析结果的札记，不是 Lean 证明包。
