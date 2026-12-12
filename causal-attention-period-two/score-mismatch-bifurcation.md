# Score mismatch and the onset of a two-cycle in repaired causal attention

*Research update, 12 December 2026 · Analytic proof with exact certificates in the research record; not Lean-formalized.*

## Two scoped results

1. **A positive convergence neighborhood.** In the specified planar two-token, two-head example with its gain-preserving self-probability correction, simultaneous score-only perturbations of operator norm at most $10^{-6}$ per head preserve convergence to a point from every planar unit start. The value matrices, biases, separate causal softmaxes, and normalized synchronous update are held fixed. This is a certified neighborhood for this fixture, not an optimal radius or an ambient-normal perturbation guarantee.
2. **A local transition to period two.** In the same corrected two-token model, hold the second head fixed and vary the first head's effective score along one prescribed symmetric, indefinite, fixed-logit path. At its critical parameter $\tau_*\approx88.302226$, a fixed point has multiplier $-1$ and is still locally attracting. Just above $\tau_*$, the fixed point is unstable and there is exactly one nearby attracting orbit of least period two. Just below, there is no nontrivial two-cycle in the chosen neighborhood. Attraction is for the full planar state, including perturbations of the first token, and for the specified split width-four embedding.

## Why the transition occurs

The path keeps the fixed point and its head logits unchanged while varying the true angular derivative of the second-token update. In a local coordinate $x$ with $\mu=\tau-\tau_*$, the tail update has derivative $-1-d\mu$ at $x=0$, where $d>0$. At criticality, write the map as $-x+a x^2+b x^3+O(x^4)$. The exact sign check gives $a^2+b>0$. In the two-step map the quadratic term cancels and the leading nonlinear correction is $-2(a^2+b)x^3$. This yields two nearby nonzero return-map fixed points on the positive side, exchanged by the one-step map. The first-token dynamics contract transversely; in the specified embedding the normal directions do too.

The small-error bound and the local bifurcation are different statements. They do not identify the largest convergence neighborhood or a universal mismatch threshold. The score path is for a constructed layer, not a claim about trained Transformers, and the result does not extend the original [three-token archived counterexample](README.md). See also [matched tied-bias convergence](matched-causal-convergence.md) for a different setting.

## 中文

在一个明确构造的两 token、两头因果注意力模型里，保留修正后的更新规则，只小幅改动打分矩阵，所有平面单位初始状态仍会收敛。沿一条指定的打分变化路径跨过临界点时，原来的固定点失稳，附近出现一对稳定地来回切换的状态。证明允许第一个 token 也受到扰动。这给出了该模型中二周期何时出现的局部机制，不是所有 Transformer 的临界值，也未纳入原有 Zenodo／Lean 档案。
