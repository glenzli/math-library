# 泛函分析第一章来源说明

来源为《泛函分析》第一章和配套题解，修订为 `83557766cc91383beb8d514e1de88083b5494b33`。局部索引记录原文和题解的行区间、SHA-256、题目配对和 Lean 声明。逐对象证据见[来源索引](SOURCE_INDEX.jsonl)，稳定标识见[范数与完备性锚页](../../source-anchors/book-functional-analysis/01-norms-and-banach-spaces.md)和[多项式与幂函数锚页](../../source-anchors/book-functional-analysis/02-polynomial-limits-and-interval-powers.md)。

| 对象 | Lean 对应 |
| --- | --- |
| 例题 1.6 | 调和部分和的相邻差趋零，任一正下标处的倍增块至少增加 `1/2`，故部分和列不是 Cauchy 列。 |
| 例题 1.12 | 原例的几何多项式在上确界范数下一致收敛到 `1 / (2 - t)`。用多项式根数证明该函数不属于多项式限制子空间，故该子空间不闭且不完备。 |
| 练习 1.1 | 实平面上的范数由差坐标的两个绝对值之和定义。在 `(1,1)` 与 `(1,-1)` 分别取得最优常数 `1` 与 `3`。完备性由两条比较不等式推出。 |
| 练习 1.2 | 正整数次幂的逐点极限在右端点不连续。相隔倍增下标的函数之间，上确界距离恰为 `1/4`，在 `2^(-1/m)` 取到。这给出直接的 Cauchy 条件反证。 |

在 `formalization/` 下运行以下命令。

```sh
lake build +MathLibrary.FunctionalAnalysis.HarmonicPartialSums
lake build +MathLibrary.FunctionalAnalysis.DifferencePlane
lake build +MathLibrary.FunctionalAnalysis.PolynomialLimits
lake build +MathLibrary.FunctionalAnalysis.IntervalPowers
python3 verify_sources.py --index MathLibrary/FunctionalAnalysis/SOURCE_INDEX.jsonl
```

复核使用 Lean 4.29.1 和清单固定的 Mathlib 修订 `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。每题按一个原对象计数，题解使用独立的来源和锚点。当前索引覆盖四个原对象，其中两题核对了配套题解。
