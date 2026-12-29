# 《复分析》第二章的 Lean 来源

本批覆盖修订 `83557766cc91383beb8d514e1de88083b5494b33` [第二章](../../../books/complex-analysis/02_complex_line_integrals_and_cauchy.md)的五个正文对象。原文和随文证明的行区间与 SHA-256 见[来源索引](../../source-anchors/book-complex-analysis/SOURCE_INDEX.jsonl)。命题的稳定标识见[锚文稿](../../source-anchors/book-complex-analysis/02-line-integral-ml-and-primitives.md)。

| 正文条目 | 原文与证明行 | 对应数学内容 |
| --- | --- | --- |
| 定义 2.1　分段 $C^1$ 曲线与长度 | 9–15 | 参数区间满足 $a<b$。有限分割严格递增，每个闭子区间上的曲线为 $C^1$。曲线的迹是参数区间的像，闭曲线由首尾相等定义。长度等于各段单侧速度的模的积分之和。 |
| 定义 2.2　复曲线积分 | 16–22 | 每段的复被积函数连续到两端。复积分等于各段 $f(\gamma(t))\gamma'(t)$ 的积分之和，实部和虚部可分别积分。任意合用分割的求和都给出同一长度及复积分。 |
| 命题 2.4　ML 估计 | 45–60 | 用区间积分的范数不等式和单调性证明 $\bigl\lVert\int_\gamma f(z)\,dz\bigr\rVert\le M L(\gamma)$。连续性与参数区间的紧性保证 $\lVert f\circ\gamma\rVert$ 取到最大值。 |
| 定义 2.5　全纯与原函数 | 61–74 | 复导数等价于开集内的穿孔差商极限。全纯性复用第一章的逐点差商判据。逐点导数等式刻画原函数。核对式 (2.1) 的余项、基点零值和极限，复可导蕴含连续由 Mathlib 给出。 |
| 命题 2.6　原函数端点公式 | 75–86 | 在各分段内部用实参数与复导数的链式法则，再用区间积分基本定理取端点差。中间分点的值成对相消，闭曲线的积分为零。 |

Lean 使用 Mathlib 的实参数区间积分。在每个闭子区间上用 `derivWithin` 表示含端点单侧值的速度。它在开区间上与 `deriv` 相同，几乎处处相等使两者给出同一段积分，从而可直接用区间积分的可加性处理任意分割。复积分的两个分量由连续线性投影与区间积分的交换公式给出。

在 `formalization/` 使用锁定的 Lean `4.29.1` 和 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6` 复核。

```sh
lake --no-cache --no-ansi --wfail build MathLibrary.ComplexAnalysis.PiecewiseC1LineIntegral
python3 verify_sources.py --index source-anchors/book-complex-analysis/SOURCE_INDEX.jsonl
```
