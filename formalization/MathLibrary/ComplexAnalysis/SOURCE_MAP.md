# 《复分析》第一章的 Lean 来源

本索引对应教材 Git 修订 `83557766cc91383beb8d514e1de88083b5494b33` 的 [第一章](../../../books/complex-analysis/01_complex_plane_and_holomorphic_derivative.md)和[配对题解](../../../books/complex-analysis/SOLUTIONS.md#第一章)。原文、随文证明和题解区间的 SHA-256 见[来源索引](../../source-anchors/book-complex-analysis/SOURCE_INDEX.jsonl)。稳定标识及习题配对见[锚文稿](../../source-anchors/book-complex-analysis/01-plane-and-derivative-exercises.md)。

| 正文条目 | 原文与证明行 | 对应数学内容 |
| --- | --- | --- |
| 定义 1.1　复导数与全纯 | 37–44 | 核对穿孔差商极限的 $\varepsilon$–$\delta$ 表述，其中同一个半径同时保证域内取值与所有方向的误差控制。开集上全纯等价于处处存在复差商极限，在一点全纯等价于在该点的某个开圆盘上全纯。 |
| 例 1　平方与共轭 | 45–57 | 平方的差商为 $2z+h$，误差的模恰为 $\lVert h\rVert$，故处处复可微且导数为 $2z$。共轭保持增量的模且连续。沿实轴与虚轴，其差商分别恒为 $1$ 和 $-1$，故处处不复可微。 |
| 命题 1.2　复可微必连续 | 58–72 | 将标准复导数转为穿孔差商极限，证明余项比值等于差商误差的模并趋于零。核对邻域内的估计 $\lVert f(z+h)-f(z)\rVert\le(\lVert L\rVert+1)\lVert h\rVert$ 和连续性，也适用于 $L=0$。 |
| 例 2　一个三次多项式 | 73–86 | 对实际三次多项式展开差商，核对含增量的各项。通过差商极限得到每点的复导数 $3(1-i)z^2-4iz+3+i$。 |
| 命题 1.3　Cauchy–Riemann 条件的必要性 | 97–118 | 取水平和竖直实切片，将复导数 $L$ 分别转为切片导数 $L$ 与 $iL$。核对四项实偏导、两条方程及导数的两种坐标公式，并核对共轭函数的符号冲突。 |
| 定义 1.4　实可微 | 121–130 | 将实平面用复数坐标表示，核对实 Fréchet 微分与线性近似余项比值趋零的等价性。两项系数就是坐标切片的偏导。复值函数的实可微性等价于两个实分量均实可微。 |
| 命题 1.5　实可微时的充分性 | 131–144 | 在实部与虚部均实可微的假设下，Cauchy–Riemann 方程当且仅当复可微。合并两分量的余项，核对复导数 $u_x+iv_x$。把仓库的有限维连续偏导定理应用到实平面的两个坐标，同时覆盖附近存在、在一点连续的偏导所给出的实微分，以及开集上的全纯结论。 |
| 例 3　偏导都存在，仍不能推出复可微 | 145–162 | 核对原点四项偏导为零、全平面的模界及原点连续性。实轴差商为零，正斜线的差商为 $1/(\sqrt2(1+i))$、归一化实余项为 $1/2$，分别排除复导数和实部的实微分。 |

考察点属于给定开集时，该开集是考察点的邻域。用 Mathlib 的 `HasDerivWithinAt.hasDerivAt` 可将相对导数转成任意全平面延拓在该点的导数。
两个定义在锚文稿中按术语查找，在来源索引中按登记编号和原文字节区间定位。

| 习题 | 题面行 | 题解行 | 状态 | 对应数学内容 |
| --- | --- | --- | --- | --- |
| `ch01-ex01` | 167–171 | 5–23 | 完成 | 重合端点给出全平面，`Complex.re_add_im` 给出坐标参数式。不同端点时平移至中点并除以端点差，将等距条件化为归一化坐标实部为零。参数式双向成立，方向非零，并由 Mathlib 的实内积定理得到与端点差垂直。 |
| `ch01-ex02` | 173–177 | 25–40 | 完成 | 对每个非零增量给出原题解的精确差商。以穿孔邻域极限刻画复导数，限制到实轴和虚轴后比较极限，再在原点沿全复平面取极限。可微点恰为原点，导数为 $2-i$，任何非空开集都包含不可微点。 |
| `ch01-ex03` | 179–185 | 42–67 | 完成 | 由实坐标方向的导数求出虚部的两项偏导，再用中值定理给出 $v(x,y)=2xy+2y+C$ 的完整分类。反向用多项式给出复导数 $2z+2$。对 $x^2+y^2$，在开矩形上先沿竖直线求出虚部的差，再沿水平线求导得到矛盾。 |
| `ch01-ex04` | 187–191 | 69–84 | 完成 | 模平方界给出实部和虚部在原点的实 Fréchet 导数，以及复导数 $1$。复用仓库的振荡核及其偶振荡点，在正实轴求出横向偏导，并用 $1/(2\pi n)$ 序列证明偏导在原点不连续。 |
| `ch01-ex05` | 193–205 | 86–108 | 完成 | 范数界 $\lVert G(h)\rVert\le\lVert h\rVert/2$ 给出原点连续性。证明每条过原点直线的差商极限为零，并在抛物线 $h=t+it^2$ 上得到精确差商 $1/2$，从而排除原点复可微性。 |

本索引覆盖第一章的全部十三个登记对象，包括八个正文对象与五道习题。

在 `formalization/` 使用 `lean-toolchain` 和 `lake-manifest.json` 锁定的版本复核。

```sh
lake --wfail build MathLibrary.ComplexAnalysis.RealDifferentiabilityAndCauchyRiemann
lake --wfail build MathLibrary.ComplexAnalysis.ComplexDerivativeBasics
lake --wfail build MathLibrary.ComplexAnalysis.PlaneAndDerivativeExercises \
  MathLibrary.ComplexAnalysis.QuadraticRealParts \
  MathLibrary.ComplexAnalysis.OscillatoryPartialDerivative \
  MathLibrary.ComplexAnalysis.CurvedDifferenceQuotients
python3 verify_sources.py --index source-anchors/book-complex-analysis/SOURCE_INDEX.jsonl
```
