# 泛函分析第一章来源说明

来源为《泛函分析》第一章和配套题解，修订为 `83557766cc91383beb8d514e1de88083b5494b33`。[来源索引](SOURCE_INDEX.jsonl)记录原文和题解的行区间、SHA-256、题目配对和 Lean 声明。稳定标识见以下锚页。

- [范数与完备性](../../source-anchors/book-functional-analysis/01-norms-and-banach-spaces.md)
- [多项式与幂函数](../../source-anchors/book-functional-analysis/02-polynomial-limits-and-interval-powers.md)
- [端点消失的子空间与绝对收敛级数](../../source-anchors/book-functional-analysis/03-vanishing-subspaces-and-absolute-series.md)
- [积分范数及其不完备性](../../source-anchors/book-functional-analysis/04-integral-norm-and-incompleteness.md)

| 对象 | Lean 对应 |
| --- | --- |
| 例题 1.6 | 调和部分和的相邻差趋零，任一正下标处的倍增块至少增加 `1/2`，故部分和列不是 Cauchy 列。 |
| 例题 1.12 | 原例的几何多项式在上确界范数下一致收敛到 `1 / (2 - t)`。用多项式根数证明该函数不属于多项式限制子空间，故该子空间不闭且不完备。 |
| 例题 1.13 | 在连续函数空间上构造积分范数，并核对它与原书的 Darboux 积分一致。正整数次幂在该范数下趋零，而其上确界范数恒为一。 |
| 练习 1.1 | 实平面上的范数由差坐标的两个绝对值之和定义。在 `(1,1)` 与 `(1,-1)` 分别取得最优常数 `1` 与 `3`。完备性由两条比较不等式推出。 |
| 练习 1.2 | 正整数次幂的逐点极限在右端点不连续。相隔倍增下标的函数之间，上确界距离恰为 `1/4`，在 `2^(-1/m)` 取到。这给出直接的 Cauchy 条件反证。 |
| 练习 1.3 | 在零点附近恒为零的连续函数组成子空间，其闭包为零点取值为零的子空间。原题解的截断逼近给出全部一致极限；大子空间完备，小子空间不完备。 |
| 练习 1.4 | 绝对可和推出 Banach 空间中的收敛及尾项范数估计。原题解的几何多项式项的范数可和，部分和在多项式限制子空间中没有极限。 |
| 练习 1.5 | 分段线性函数在积分范数下构成 Cauchy 列。任何极限都必须在中点左侧取零、在右侧取一，与连续性矛盾。 |

在 `formalization/` 下运行以下命令。

```sh
lake build +MathLibrary.FunctionalAnalysis.HarmonicPartialSums
lake build +MathLibrary.FunctionalAnalysis.DifferencePlane
lake build +MathLibrary.FunctionalAnalysis.PolynomialLimits
lake build +MathLibrary.FunctionalAnalysis.IntervalPowers
lake build +MathLibrary.FunctionalAnalysis.VanishingSubspaces
lake build +MathLibrary.FunctionalAnalysis.AbsoluteSeries
lake build +MathLibrary.FunctionalAnalysis.IntegralNorm
lake build +MathLibrary.FunctionalAnalysis.IntegralNormIncompleteness
python3 verify_sources.py --index MathLibrary/FunctionalAnalysis/SOURCE_INDEX.jsonl
```

复核使用 Lean 4.29.1 和清单固定的 Mathlib 修订 `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。每题按一个原对象计数，题解使用独立的来源和锚点。当前索引覆盖八个原对象，其中五题核对了配套题解。
