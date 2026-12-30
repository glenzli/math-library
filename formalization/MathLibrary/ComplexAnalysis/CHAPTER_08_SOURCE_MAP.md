# 《复分析》第八章的留数与圆周积分

本章据教材修订 `83557766cc91383beb8d514e1de88083b5494b33` 的[第八章原文](../../../books/complex-analysis/08_residue_theorem_and_contour_examples.md)的原始字节定位。整章 SHA-256 为 `ff8ac8681f9bb9179887486ea870e4d8224ea9a58fc8e702ca8e190c2babff09`。逐对象散列、公理和声明见[来源索引](../../source-anchors/book-complex-analysis/SOURCE_INDEX.jsonl)，稳定标识见[锚文稿](../../source-anchors/book-complex-analysis/08-residue-theorem-and-contour-examples.md)。

| 正文 | 原文行 | Lean 核对 |
| --- | --- | --- |
| 定义 8.1　留数 | 9–13 | 从任意正半径去心圆盘的 Laurent 表示取 $c_{-1}$。在公共小圆比较系数，核对半径选择无关，且只需在去心圆盘上比较函数值。 |
| 命题 8.2　小圆积分 | 15–22 | 对第七章系数公式取指数 $-1$，得到每个容许正向小圆的积分为 $2\pi i$ 乘留数。复用圆周矩，并核对可去奇点的零留数及二阶极点 $(z-a)^{-2}$ 的零留数。 |
| 命题 8.6　从全纯因子读出留数 | 66–72 | 将实际商的小圆积分识别为全纯因子的 $m-1$ 次 Taylor 系数。核对因子中心值非零时的精确极点阶，以及 $m=1$ 时给出留数的去心极限。 |
| 例题 8.7　两个内点和一个外点 | 76–86 | 核对实际有理式的三个简单极点与留数。对三项部分分式应用圆内、圆外的 Cauchy 公式，半径为 2 的整圆积分为 $-\pi i/3$。 |
| 例题 8.8　正方形内的二阶极点 | 88–93 | 核对 $0$ 在正方形内、$2$ 在外，$0$ 处是二阶极点且留数为 $-1/4$。沿实际四条正向边，原函数的端点差相消，余下 $-1/4$ 倍的倒数积分，得到 $-\pi i/2$。第 93 行含章内解答。 |
| 例题 8.9　边界极点反例 | 99–111 | 在正向单位圆的实际参数下给出一阶极点两侧的截断积分。右侧实部为 $-\log\sin(\varepsilon/2)$ 并趋于正无穷，左侧实部趋于负无穷。对称截断趋于 $i\pi$，普通单位圆积分不满足可积性。 |

练习 8.1 的题面为第 117–121 行，配答为[题解第 612–627 行](../../../books/complex-analysis/SOLUTIONS.md#第八章)。核对 $e^{1/z}$ 和 $(e^{1/z}-1)/z$ 的 Laurent 级数、闭子环域上的一致收敛和无穷多个非零负幂系数。两者在 $0$ 处都为本性奇点，留数分别为 $1$ 和 $0$，任意正半径的正向圆周积分分别为 $2\pi i$ 和 $0$。前者的本性奇点分类复用第六章的 `expReciprocal_essential`，后者由 Laurent 系数排除可去性和有限阶极点。

练习 8.2 的题面为第 123–131 行，配答为[题解第 629–650 行](../../../books/complex-analysis/SOLUTIONS.md#第八章)。题解整文件 SHA-256 为 `3b19e75893d7a727b123d6b7de015635799995003cffcdcdea41faef392ce130`。核对约分后的实际函数、$1$ 处全纯补值 $-2$、其余两个简单极点及留数 $-1/2,3/2$、分半径积分及 $r=1$ 的结果。积分证明对两项部分分式使用圆内、圆外的 Cauchy 公式。

练习 8.3 的题面为第 133–141 行，配答为[题解第 652–664 行](../../../books/complex-analysis/SOLUTIONS.md#第八章)。核对实际三角形、内点 $1$、外点 $-2$，以及全纯因子的二阶导数和 $1$ 处的留数 $(b-2)/27$。在三条实际边上使用相应的对数分支，得到积分 $2\pi i(b-2)/27$。积分恰在 $b=2$ 时为零，此时被积函数在 $1$ 附近等于 $(z-1)^{-3}$，极点仍为三阶。另核对 $b=-1$ 时分子约去一阶的情形。

练习 8.4 的题面为第 143–147 行，配答为[题解第 666–679 行](../../../books/complex-analysis/SOLUTIONS.md#第八章)。用 Mathlib 的多项式渐近界核对大圆上 $P/Q$ 的一致 $O(R^{-2})$ 估计，圆周积分因而趋于零。对部分分式分别计算大圆与各根附近的小圆积分，证明大圆积分为各留数之和的 $2\pi i$ 倍。按分子与分母在每一点的根重数判定实际极点，消去的根贡献零，全部有限极点的留数和为零。

练习 8.5 的题面为第 149–153 行，配答为[题解第 681–694 行](../../../books/complex-analysis/SOLUTIONS.md#第八章)。核对实际二阶极点的半角参数公式、偶性及两侧截断，对称截断恰为 $-i\cot(\varepsilon/2)$。其虚部趋于负无穷，因此普通和对称反常积分均无有限极限。

固定 Lean `4.29.1` 和 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6` 可复核。

```sh
lake --no-cache --no-ansi --wfail build MathLibrary.ComplexAnalysis.Chapter8Rational
lake --no-cache --no-ansi --wfail build MathLibrary.ComplexAnalysis.Chapter8Boundary
lake --no-cache --no-ansi --wfail build MathLibrary.ComplexAnalysis.Chapter8Exponential
lake --no-cache --no-ansi --wfail build MathLibrary.ComplexAnalysis.Chapter8Square
lake --no-cache --no-ansi --wfail build MathLibrary.ComplexAnalysis.Chapter8Triangle
lake --no-cache --no-ansi --wfail build MathLibrary.ComplexAnalysis.Chapter8PolynomialResidues
python3 verify_sources.py --index source-anchors/book-complex-analysis/SOURCE_INDEX.jsonl
```
