# 《数值分析》第 7 章复合 Simpson 权重与双网格消元

[局部逐对象索引](SOURCE_INDEX.jsonl)记录教材修订 `37c3c1b29ead8fc126872ee508b73188422f7a03`、原文区间、SHA-256、题解锚、Lean 签名和传递公理。[稳定锚文稿](../../../../../source-anchors/book-numerical-analysis/07-simpson-composite.md)覆盖定义 7.4 和练习 7.2 的完整配对对象。

- `simpsonComposite` 用 `m` 表示 Simpson 单元数，因此教材的细分数 `n` 在 Lean 中为 `2 * m`。`simpsonComposite_weights` 从单元和推出式（7.4），包括 `m = 1` 的空内和。
- `simpsonComposite_from_trapezoids` 用单元公式及 Mathlib 的相邻梯形区间求和定理把两张网格相加。教材在连续函数上提出该纯代数恒等式，Lean 直接证明任意实函数的采样恒等式。
- `shifted_square_error_ratio` 在真实函数 `q(x) = (x - a)^2` 上使用第 4 章的已核验常二阶导数误差公式。题解第 567 行的「对 $q=2$」对应 $q''=2$。`trapezoidal_refinement_coefficients` 证明两个系数的充要条件和唯一性，精确性量化于所有常数函数，并另检验该平方函数。
