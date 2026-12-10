<div align="center">
  <h1>Theory Notes · 理论研究札记</h1>
  <p><strong>数学证明、反例与形式化核验</strong></p>
  <p>
    <a href="#核验"><img src="https://img.shields.io/badge/Proofs-Lean_4.28.0-5B46AE" alt="Lean 4.28.0"></a>
    <a href="#核验"><img src="https://img.shields.io/badge/Library-mathlib-4353A4" alt="mathlib"></a>
    <a href="#核验"><img src="https://img.shields.io/badge/Checks-Python-3776AB?logo=python&amp;logoColor=white" alt="Python"></a>
    <a href="#引用"><img src="https://img.shields.io/badge/Archive-Zenodo-1682D4" alt="Zenodo"></a>
  </p>
  <p>
    <a href="#概览">概览</a> · <a href="#研究方向">研究方向</a> · <a href="#快速开始">快速开始</a> · <a href="#核验">核验</a> · <a href="#引用">引用</a> · <a href="README.md">English</a>
  </p>
</div>

## 概览

李承锦、曾逸帆的公开研究札记。每项分别说明证明了什么、需要哪些假设、还有哪些问题没有解决，并提供预印本与相应的 Lean 证明材料。

## 研究方向

<table>
  <thead>
    <tr><th>研究领域</th><th>研究札记</th><th>已证结果与边界</th><th>PDF · Lean · DOI</th></tr>
  </thead>
  <tbody>
    <tr>
      <td><strong>矩阵分析</strong></td>
      <td><a href="symmetric-modulus-norms/">对称幂平均矩阵模</a></td>
      <td>实矩阵情形下，除 <i>p</i> = 2 外，每个指数都有算子范数反例。平方情形的正面结论是已有结果，Lean 定理明确列出相容性假设。</td>
      <td><a href="https://zenodo.org/records/25021436/files/Symmetric-Power-Mean-Matrix-Moduli-Review-v6.pdf?download=1">PDF</a> · <a href="symmetric-modulus-norms/lean/">Lean</a><br><a href="https://doi.org/10.5281/zenodo.25021436">Zenodo 预印本</a><br><a href="https://doi.org/10.5281/zenodo.25020585">Zenodo Lean 档案</a></td>
    </tr>
    <tr>
      <td><strong>Transformer 理论 / 动力系统</strong></td>
      <td><a href="causal-attention-period-two/">因果注意力中的吸引二周期</a></td>
      <td>构造了一个三 token 因果注意力层，其吸引域允许同时扰动三个 token。这不是一般 Transformer 的收敛结论。</td>
      <td><a href="causal-attention-period-two/Causal-Attention-Period-Two.pdf">PDF</a> · <a href="causal-attention-period-two/lean/">Lean</a><br><a href="https://doi.org/10.5281/zenodo.25036038">Zenodo 预印本与源码</a></td>
    </tr>
    <tr>
      <td><strong>形式语言 / 理论计算机</strong></td>
      <td><a href="pattern-language-inclusion/">非擦除模式语言的严格下降</a></td>
      <td>证明了 Luo 猜想中的严格下降结论在上侧模式超额不超过 3 时成立，不限制模式长度。一般情形仍未解决。</td>
      <td><a href="pattern-language-inclusion/Pattern-Languages-Upper-Excess-Three.pdf">PDF</a> · <a href="pattern-language-inclusion/lean/">Lean</a><br><a href="https://doi.org/10.5281/zenodo.25036057">Zenodo 预印本与源码</a></td>
    </tr>
    <tr>
      <td><strong>机器学习理论 / 优化</strong></td>
      <td><a href="specgf-scalar-input-width/">标量输入 SpecGF 的精确宽度阈值</a></td>
      <td>在正则参数为正的连续流里，隐藏宽度严格大于输出维度时，才存在非平凡多项式守恒量。不涉及离散 Muon。</td>
      <td><a href="specgf-scalar-input-width/SpecGF-Scalar-Input-Sharp-Width.pdf">PDF</a> · <a href="specgf-scalar-input-width/lean/">Lean</a><br><a href="https://doi.org/10.5281/zenodo.25036065">Zenodo 预印本与源码</a></td>
    </tr>
  </tbody>
</table>

## 快速开始

1. **读论文**：从表格里的 PDF 看命题、证明和适用范围。
2. **查证明**：进入 Lean 目录，查看定理名称、依赖版本和复跑命令。
3. **下载与引用**：通过 Zenodo DOI 获取对应版本的 PDF 和证明档案。

## 核验

证明包使用 Lean 4.28.0，mathlib 依赖版本已锁定。各目录分别标注已归档的编译、内核重放与公理审计记录。这些记录对应注明的源码快照，不代表对公开导出包做过新的完整编译。数值检查与未形式化的结论另行注明。

## 引用

引用数学结论时用预印本 DOI。引用形式化证明时用 Lean 档案或合并记录的 DOI，并附定理名称和源码版本。矩阵模的论文和证明档案有独立 DOI，其余三项各用一条记录收录 PDF 和 Lean ZIP。
