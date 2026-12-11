# Nyström column selection from kernel products

*Research update, 11 December 2026 · Analytic guarantees with exact finite-matrix controls in the research record; not Lean-formalized.*

## Result

Given exact matrix–vector products with a finite real or complex positive-definite kernel $K$, a target $1\le k<n$, and a block-width cap $b$, suppose:

- The relative gap satisfies $\lambda_{k+1}/\lambda_k \le 1-\tau$ for a promised $0<\tau\le 1/2$.
- The leading rank-$k$ projector is within operator distance $1/(128b)$ of an unknown block-diagonal projector with physical coordinate blocks of size at most $b$.

An algorithm can construct and certify a model and then select **exactly $k$ original columns**, with high probability. It does not receive the partition, leading eigenvalues, or a candidate basis. The matrix itself need not be block diagonal.

Writing $T$ for the sum of the eigenvalues below rank $k$, the model-only route bounds the original Schur-trace loss by $(1+\zeta)[1+(32/9)\max_i r_i(m_i-r_i+1)]T$, where $m_i,r_i$ are the computed local block sizes and ranks and $\zeta>0$ is the certification tolerance. Here the loss is the trace left after Nyström interpolation, not an error measured on a surrogate projector.

## Proof idea and limits

The pipeline first uses powers of the kernel to obtain a candidate leading subspace, then checks its tail energy and the angular error needed for structural transfer. It locates usable coordinate groups and rounds the resulting local models to physical columns. A separate result removes the spectral-gap condition **when a sufficiently near-block projector is supplied**; providing such a projector is extra information, so this does not give a gap-free algorithm from $K$ alone.

This is a structural column-selection theorem, not an unconditional improvement over DPP sampling or a uniformly sublinear algorithm. The oracle budget for constructing the model is distinct from the cost of fetching the selected columns or estimating the final loss.

## 中文

只给核矩阵乘向量的接口，不给特征向量或分块方案。在有**相对谱间隔**，且主子空间的投影**接近某个小块对角投影**的前提下，算法能以高概率恰好选出 $k$ 个原始列，并对原矩阵的 Nyström 残差迹给出上界。核矩阵本身可以是稠密的。若已经给出合格的近分块投影，另一个版本不需要谱间隔；这不等于只给核矩阵也能去掉间隔假设。本项是有结构前提的解析保证，不是一般 Nyström 对 DPP 问题的解答。
