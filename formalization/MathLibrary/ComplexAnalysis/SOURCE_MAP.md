# 《复分析》第一章习题的 Lean 来源

本索引对应教材 Git 修订 `83557766cc91383beb8d514e1de88083b5494b33` 的 [第一章](../../../books/complex-analysis/01_complex_plane_and_holomorphic_derivative.md)和[配对题解](../../../books/complex-analysis/SOLUTIONS.md#第一章)。原文与答案的文件及条目 SHA-256 见[来源索引](../../source-anchors/book-complex-analysis/SOURCE_INDEX.jsonl)。五道题的稳定标识和答案配对见[锚文稿](../../source-anchors/book-complex-analysis/01-plane-and-derivative-exercises.md)。

| 习题 | 题面行 | 题解行 | 状态 | 对应数学内容 |
| --- | --- | --- | --- | --- |
| `ch01-ex01` | 167–171 | 5–23 | 完成 | 重合端点给出全平面，`Complex.re_add_im` 给出坐标参数式。不同端点时平移至中点并除以端点差，将等距条件化为归一化坐标实部为零。参数式双向成立，方向非零，并由 Mathlib 的实内积定理得到与端点差垂直。 |
| `ch01-ex02` | 173–177 | 25–40 | 完成 | 对每个非零增量给出原题解的精确差商。以穿孔邻域极限刻画复导数，限制到实轴和虚轴后比较极限，再在原点沿全复平面取极限。可微点恰为原点，导数为 $2-i$，任何非空开集都包含不可微点。 |
| `ch01-ex03` | 179–185 | 42–67 | 完成 | 由实坐标方向的导数求出虚部的两项偏导，再用中值定理给出 $v(x,y)=2xy+2y+C$ 的完整分类。反向用多项式给出复导数 $2z+2$。对 $x^2+y^2$，在开矩形上先沿竖直线求出虚部的差，再沿水平线求导得到矛盾。 |
| `ch01-ex04` | 187–191 | 69–84 | 完成 | 模平方界给出实部和虚部在原点的实 Fréchet 导数，以及复导数 $1$。复用仓库的振荡核及其偶振荡点，在正实轴求出横向偏导，并用 $1/(2\pi n)$ 序列证明偏导在原点不连续。 |
| `ch01-ex05` | 193–205 | 86–108 | 完成 | 范数界 $\lVert G(h)\rVert\le\lVert h\rVert/2$ 给出原点连续性。证明每条过原点直线的差商极限为零，并在抛物线 $h=t+it^2$ 上得到精确差商 $1/2$，从而排除原点复可微性。 |

本索引覆盖第一章末的全部五道习题。正文对象另行复核。

在 `formalization/` 使用 `lean-toolchain` 和 `lake-manifest.json` 锁定的版本复核。

```sh
lake --wfail build MathLibrary.ComplexAnalysis.PlaneAndDerivativeExercises \
  MathLibrary.ComplexAnalysis.QuadraticRealParts \
  MathLibrary.ComplexAnalysis.OscillatoryPartialDerivative \
  MathLibrary.ComplexAnalysis.CurvedDifferenceQuotients
python3 verify_sources.py --index source-anchors/book-complex-analysis/SOURCE_INDEX.jsonl
```
