# 泛函分析来源说明

来源为《泛函分析》及配套题解，修订为 `83557766cc91383beb8d514e1de88083b5494b33`。[来源索引](SOURCE_INDEX.jsonl)记录原文和题解的行区间、SHA-256、题目配对和 Lean 声明。稳定标识见以下锚页。

- [范数与完备性](../../source-anchors/book-functional-analysis/01-norms-and-banach-spaces.md)
- [多项式与幂函数](../../source-anchors/book-functional-analysis/02-polynomial-limits-and-interval-powers.md)
- [端点消失的子空间与绝对收敛级数](../../source-anchors/book-functional-analysis/03-vanishing-subspaces-and-absolute-series.md)
- [积分范数及其不完备性](../../source-anchors/book-functional-analysis/04-integral-norm-and-incompleteness.md)
- [算子空间的完备性及有限支撑反例](../../source-anchors/book-functional-analysis/05-operator-space-completeness.md)
- [变上限积分算子及其幂](../../source-anchors/book-functional-analysis/06-volterra-operator.md)
- [矩阵的最大行和与最大列和范数](../../source-anchors/book-functional-analysis/07-matrix-operator-norms.md)
- [微分算子与图范数](../../source-anchors/book-functional-analysis/08-differentiation-graph-norm.md)
- [点值与加权积分泛函](../../source-anchors/book-functional-analysis/09-evaluation-weighted-integral.md)
- [任意连续权重的积分泛函](../../source-anchors/book-functional-analysis/10-weighted-dual-functional.md)
- [多项式的端点斜率与图范数](../../source-anchors/book-functional-analysis/11-polynomial-endpoint-slope.md)
- [差商泛函与评价泛函列的极限](../../source-anchors/book-functional-analysis/12-pointwise-dual-limits.md)
- [坐标泛函与评价泛函级数](../../source-anchors/book-functional-analysis/13-coordinate-and-atomic-duals.md)
- [单步延拓与平面上的参数范围](../../source-anchors/book-functional-analysis/14-one-step-extension.md)
- [延拓反例与范数保持](../../source-anchors/book-functional-analysis/15-extension-boundaries.md)
- [最近点与正交投影](../../source-anchors/book-functional-analysis/16-hilbert-projection-examples.md)
- [Riesz 表示与数列反例](../../source-anchors/book-functional-analysis/17-riesz-representation-examples.md)

## 第一章　赋范空间与 Banach 空间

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

## 第二章　有界线性算子与算子范数

| 对象 | Lean 对应 |
| --- | --- |
| 例题 2.7 | 闭单位区间上任一点的取值泛函范数为 `1`，由常值函数一取得。 |
| 例题 2.8 | 构造实或复连续函数上的变上限积分算子，并核对实部及虚部的 Darboux 积分。算子与二次复合的范数分别为 `1` 和 `1/2`。 |
| 例题 2.9 | 复用 Mathlib 的最大绝对值行和公式，并核对原例矩阵的算子范数为 `7`，单位向量 `(-1,1)` 的像为 `(-3,7)`。 |
| 例题 2.10 | 用开区间导数及其唯一的连续延拓构造微分。原例幂函数趋于零，导数最大模恒为一，故在最大模范数下微分在零点不连续。 |
| 定理 2.11 | 复用 Mathlib 的连续线性算子完备性实例，结论只要求陪域完备。 |
| 反例 2.12 | 在有限支撑序列空间中构造调和截断。由标量乘法定义的算子列中，第 `m` 项与第 `n` 项的算子范数距离在 `m > n` 时为 `1/(n+1)`。逐坐标极限具有无限支撑，推出算子空间不完备。 |
| 练习 2.1 | 定义域和陪域都取坐标绝对值和范数时，算子范数等于最大绝对值列和。原例矩阵的范数为 `6`，由第二个标准基向量达到。 |
| 练习 2.2 | 对积分算子的每次复合保留逐点因子 `t^n/n!`。常值函数一在右端点给出最优下界，故算子范数为 `1/n!`。 |
| 练习 2.3 | 图范数是函数与导数最大模之和。原例序列的导数范数与图范数之比趋于一，给出算子范数 `1`。图范数没有函数最大模的统一倍数上界。 |
| 练习 2.4 | 用原题解的三段折线逼近权重 `2t−1` 的符号。误差不超过 `4δ²`，故加权积分泛函的范数为 `1/2`。连续性排除任何单位函数取等。 |
| 练习 2.5 | 在完备陪域中逐点取极限，证明极限算子线性，并用适用于所有输入的尾项界证明有界性与算子范数收敛。 |

## 第三章　线性泛函与对偶空间

| 对象 | Lean 对应 |
| --- | --- |
| 例题 3.6 | 任意实或复连续权重的积分泛函，其范数等于权重模的积分。原例的正则化共轭相位给出精确的误差积分和上界 `ε`。 |
| 例题 3.7 | 多项式限制上的零点右导数线性但不连续。几何部分和趋于 `1/(1-t/2)`，该极限不在多项式限制空间中。 |
| 例题 3.9 | 原书的右差商泛函逐点趋于同一多项式限制空间上的端点斜率。该斜率不连续，故右差商列在对偶范数下不是 Cauchy 列。 |
| 练习 3.1 | 最大坐标范数下，线性泛函由标准基上的读数唯一确定且连续，范数恰为系数模之和。 |
| 练习 3.2 | 不同点的评价泛函距离为 `2`，原题解的折线给出取等。同点距离为零。倒数点的评价逐点趋于零点评价，但没有范数极限。 |
| 练习 3.3 | 权重 `2t−1` 给出范数为 `1/2` 的泛函。相位归一后取实部，利用实值情形排除闭单位球上的取等函数。 |
| 练习 3.4 | 取函数与导数最大模之和作为图范数，零点右导数的对偶范数恰为 `1`。原例幂函数的图范数随次数增大而无界，原范数恒为一。 |
| 练习 3.5 | 绝对可和的带权评价泛函在对偶范数下求和，逐点值为同系数的读数级数。有限节点的分段线性插值给出精确范数，极限范数为系数模之和。 |

## 第四章　实 Hahn–Banach 延拓定理

| 对象 | Lean 对应 |
| --- | --- |
| 定义 4.1 | 精确复用 `RealSublinear`，其两个字段为有限实值函数的次可加性及非负齐次性。 |
| 引理 4.2 | 复用 Mathlib 的部分线性映射来添加一个方向。证明两组界非空且有有限界，所求闭区间的每个值唯一确定一个受控延拓。 |
| 例题 4.3 | 绝对值形式的非对称控制给出精确参数区间 `[0,2]`。单独检验竖直方向的两个单位向量给出 `[0,4]`。控制函数在 `(-1,-1)` 取负值。 |
| 反例 4.4 | 两坐标绝对值的最小值满足非负齐次性。四个正负坐标向量的控制要求迫使泛函在对角线上也为零，排除延拓。 |
| 外部输入 4.5 | 直接复用 Mathlib 的 `zorn_le_nonempty`。 |
| 定理 4.6 | 直接复用 `exists_extension_of_le_sublinear`，用部分线性映射携带原定义域。 |
| 推论 4.7 | 直接复用 `Real.exists_extension_norm_eq`，对任意实线性子空间保持算子范数。 |
| 例题 4.8 | 和范数下的对角线读数范数为 `1/2`，唯一等范延拓为坐标平均。最大值范数下读数范数为 `1`，等范延拓恰为坐标的凸组合。 |
| 推论 4.9 | 将 `exists_extension_norm_eq` 特化到复数。 |
| 推论 4.10 | 复用 Mathlib 的范数一见证。任意向量的范数由对偶闭单位球上的最大读数模达到。 |
| 练习 4.1 | 三个线性函数的最大值是次线性的。横轴斜率满足 `−1≤a≤1`，新方向的值满足 `−(1+a)/2≤c≤(1+a)/2`。上界间隙在横坐标 `−1/2` 处达到最小值，恰在 `a=−1` 时延拓唯一。 |
| 练习 4.2 | 扩展实值控制满足两条代数关系，横轴读数仍无受控延拓。题解给出的上端点为负无穷，下端点按同一公式也为负无穷。上端点排除所有实参数。 |
| 练习 4.3 | 实对偶球给出最大读数模。实平面最大值范数下，`(1,1)` 的全部正取等泛函为坐标的凸组合，`(1,0)` 的唯一正取等泛函为第一坐标。 |
| 练习 4.4 | 到任意实线性子空间的距离等于对偶闭单位球中零化该子空间的泛函的最大读数。正距离由范数一的泛函达到，零距离时所有零化泛函的读数均为零。 |
| 练习 4.5 | 限制 Mathlib 的复化等距同构，得到实部和复化在等范延拓之间的双射。复平面最大值范数下的对角线等范延拓也由实区间 `[0,1]` 参数化。 |

## 第五章　Hilbert 空间与闭子空间投影

| 对象 | Lean 对应 |
| --- | --- |
| 定义 5.1 | 直接复用实标量上的 `InnerProductSpace.Core` 及零内积的正交关系。 |
| 命题 5.2 | 直接复用由内积构造的范数，以及 Cauchy–Schwarz、平行四边形恒等式和勾股等式。 |
| 定义 5.3 | 直接复用实内积结构和内积范数下的 `CompleteSpace`。 |
| 定义 5.4 | 复用 `Metric.infDist`，并定义达到下确界的集合成员为 `NormNearestPoint`。 |
| 定理 5.5 | 直接复用完备子空间的最近点存在定理、正交判据和正交投影的唯一性。 |
| 定义 5.6 | 直接复用 `Submodule.orthogonal`，以内积为零描述其成员。 |
| 命题 5.7 | 直接复用 `Submodule.isClosed_orthogonal`。 |
| 定理 5.8 | 直接复用 Mathlib 的正交分解与 `starProjection`，核对原空间上的投影算子及其幂等性、值域、核和范数。 |
| 命题 5.9 | 直接复用实标量上的 `lp` 指数二、逐项乘积内积、平方根范数及完备性。 |
| 例题 5.10 | 到首坐标线的投影只保留首项，距离为其余项平方和的平方根。该投影范数为一。 |
| 例题 5.11 | 几何序列的截断误差平方为 `(1/4)^n/3`。极限位于有限支撑子空间的闭包，因自身有无穷多个非零坐标而不属于该子空间。 |
| 练习 5.1 | 在欧氏三维空间中，从向量的每个坐标减去坐标平均值，得到到坐标和为零的平面的投影。给定点的距离为 `√3`。 |
| 练习 5.2 | 最大值范数违反平行四边形恒等式。`(0,1)` 到横轴的距离为一，全部最近点为 `(t,0)` 且 `−1≤t≤1`。 |
| 练习 5.3 | 直接复用正交补的投影等式和闭子空间的双重正交补公式。 |
| 练习 5.4 | 两种嵌套投影复合都等于较小子空间的投影。两项残差的正交性给出距离平方分解。 |
| 练习 5.5 | 有限支撑空间有 Cauchy 列在该空间内无极限。与几何列正交的核是闭子空间，核在有限支撑空间中的正交补为零，且首坐标向量在核中没有最近点。 |

## 第六章　Hilbert 空间中的 Riesz 表示

原书内积对第一变量线性。在 Lean 中，表示向量 `y` 的读数写为 `innerSL 𝕜 y x`，即 `⟪y, x⟫_𝕜`。

| 对象 | Lean 对应 |
| --- | --- |
| 命题 6.1 | 非零对偶泛函的闭核有一维正交补。由实际投影找到单位方向，并证明分解系数及唯一性。 |
| 定理 6.2 | 直接复用 Mathlib 的 `InnerProductSpace.toDual` 等距共轭线性等价、求值公式和逆映射。 |
| 例题 6.3 | 系数 `(1+i,−2i)` 的读数由 `(1−i,2i)` 表示，其范数 `√6` 在归一化表示向量处取得。 |
| 例题 6.4 | 指数从原书第一项开始。几何系数 `(i/2)^n` 的读数绝对收敛，表示向量为逐项共轭的系数，范数 `1/√3` 在给定单位向量处取得。 |
| 反例 6.5 | 复有限支撑子空间中的几何截断形成无极限的 Cauchy 列。几何读数在该空间上有界且无表示向量。 |
| 反例 6.6 | 实绝对可和空间上，读数系数 `n/(n+1)` 给出范数一的泛函，但闭单位球上全部读数的模都严格小于一。 |
| 定理 6.7 | 实或复 Hilbert 空间中，强制下界使表示算子具有闭值域和零正交补。共轭线性右端给出唯一解，范数估计为 `‖ℓ‖/α`。 |
| 例题 6.8 | 复平方可和空间上的对角型绝对收敛。系数 `1+i/n` 的实部为一，逐项相除给出唯一解。单位坐标右端的范数比趋于一。 |
| §6.5 逐点正性反例 | 权重 `4⁻ⁿ` 使型在非零向量上取正实数。单位坐标排除统一的正下界，右端 `2⁻ⁿ` 强迫解的坐标为 `2ⁿ`，从而无解。 |
| 练习 6.1 | 交换内积变量所得读数不满足复线性。`(1,i)` 所表示的线性读数的范数为 `√2`，取等单位向量是归一化表示向量乘以任意单位相位。 |
| 练习 6.2 | 核投影从输入中减去表示方向的分量。核距离为读数模除以表示向量的范数，读数为一的唯一最小范数输入为表示向量除以其范数平方。 |
| 练习 6.3 | 有限支撑读数有有界延拓当且仅当系数平方可和。逐项共轭的系数给出唯一延拓，其范数是系数平方和的平方根。 |
| 练习 6.4 | 闭子空间读数的延拓表示向量是子空间内的表示向量加任意正交补向量。唯一等范延拓为投影后的读数。 |
| 练习 6.5 | 复有限支撑空间中，几何读数的核闭且真，正交补为零。核外每个点在核中都没有最近点。 |
| 练习 6.6 | 上三角复矩阵的最佳强制性常数 `2−1/√2` 在题解给定向量处达到。指定右端的唯一解为 `(1,1)`，范数估计为 `√2≤√14/(2−1/√2)`。 |
| 练习 6.7 | 扰动后的型仍有界并满足强制下界 `α−δ`。两解之差满足原题的残差方程和范数估计；在 `δ=α` 时构造复标量无解例。 |

## 第七章　Baire 定理与一致有界原理

| 对象 | Lean 对应 |
| --- | --- |
| 例 7.7 | 在赋予上确界范数的实有限支撑序列空间上，加权坐标读数的算子范数为 `n`，每个固定输入的读数最终为零。调和截断证明空间不完备，单坐标扰动证明闭水平集的内部为空。 |
| 练习 7.1 | 对可数个非孤立点分别取稠密开补集。应用 Baire 定理得到删除这些点后的稠密性，并推出可数完备度量空间的孤立点稠密。 |
| 练习 7.2 | 区间平均读数逐点收敛到零点取值，两类泛函的范数均为一。分段仿射试验函数给出差的范数二，而闭单位球上每个输入的误差模严格小于二。 |
| 练习 7.3 | 复用无穷远处趋零的连续函数空间的完备性。截断误差等于尾部坐标模的上确界，故有限支撑序列稠密。加权读数的算子范数为 `n`，在输入 `xₙ=1/√n` 上读数为 `√n`。 |
| 练习 7.4 | 逐点收敛和一致有界原理给出共同的算子范数界，极限具有同一界。在非空紧集上用配答给定半径的有限球覆盖控制误差，误差范数的上确界趋于零。 |
| 练习 7.5 | 算子范数无界时，各整数水平集均闭且内部为空。逐点范数的上确界为正无穷的输入恰好组成这些水平集的补集之交，由 Baire 定理得到稠密性。 |

## 第八章　开映射定理与有界逆

| 对象 | Lean 对应 |
| --- | --- |
| 定义 8.1 | 直接复用 `IsOpenMap`，即每个开集的像在目标空间中开放。 |
| 引理 8.2 | 对线性满射的整数半径球像取闭包，由目标空间的 Baire 性得到其中一个闭包含球。取差并缩放，使单位开球像的闭包包含目标空间中以零为中心的开球。 |
| 引理 8.3 | 用几何递减的半径在定义域逐步选择修正。误差趋于零，修正级数收敛，第一项的严格界保证实际原像的范数小于一。 |
| 定理 8.4 | 复用 Mathlib 的开映射定理。由原文两条球估计得到原点处的包含式，并把同一常数经缩放和平移带到任意球心和半径。 |
| 定理 8.5 | 复用 Mathlib 的连续线性等价构造逆算子。用开球包含式中同一个常数 `c` 证明逆算子范数和解的扰动界均由 `1/c` 控制。 |
| 例题 8.6 | 用积分原函数的闭图刻画初值为零的求导定义域。求导与从零起积分互逆，常值一给出逆算子范数二，常值二分之一给出最大开球半径二分之一。 |
| 反例 8.7 | 用几何截断的范数差和无限支撑极限证明两种有限支撑序列空间都不完备。前 `n` 项均为 `1/n` 的截断证明有界线性恒等双射的逆无界，且单位开球的像不含任何原点开球。 |
| 练习 8.1 | 复用零点消失子空间的完备性。减去端点值的算子是有界线性满射，开球像由极差小于两倍半径刻画。减去目标函数的极值中点可构造范数最小的原像，一个周期的正弦给出最大同心开球的半径。 |
| 练习 8.2 | 把原像范数的下确界识别为定义域模核后的商范数。开球像等于该范数的严格次水平集，算子范数与开映射的球常数给出配答中的两条范数比较。 |
| 练习 8.3 | 将给定的范数下界转换为反 Lipschitz 估计并复用 Mathlib 的闭值域结论。逆向使用闭值域的连续线性等价，取配答给定的下界常数 `1 / (1 + ‖S‖)`。 |
| 练习 8.4 | 第一项占用半径 `a`，再按剩余级数预算 `(1-a)/2` 缩放引理 8.3 的构造，从而保留原来半径。实数恒等算子的像在边界点一处排除闭球版本。 |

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
lake build +MathLibrary.FunctionalAnalysis.OperatorCompleteness
lake build +MathLibrary.FunctionalAnalysis.FiniteSupportOperators
lake build +MathLibrary.FunctionalAnalysis.Volterra
lake build +MathLibrary.FunctionalAnalysis.MatrixOperatorNorms
lake build +MathLibrary.FunctionalAnalysis.Differentiation
lake build +MathLibrary.FunctionalAnalysis.IntegralFunctionals
lake build +MathLibrary.FunctionalAnalysis.WeightedDualFunctional
lake build +MathLibrary.FunctionalAnalysis.PolynomialEndpointSlope
lake build +MathLibrary.FunctionalAnalysis.PointwiseDualLimits
lake build +MathLibrary.FunctionalAnalysis.CoordinateAtomicDuals
lake build +MathLibrary.FunctionalAnalysis.ControlledExtensions
lake build +MathLibrary.FunctionalAnalysis.NormPreservingExtensions
lake build +MathLibrary.FunctionalAnalysis.HilbertProjectionExamples
lake build +MathLibrary.FunctionalAnalysis.RieszRepresentationExamples
lake build +MathLibrary.FunctionalAnalysis.CoerciveVariationalEquations
lake build +MathLibrary.FunctionalAnalysis.BaireFiniteSupportReadouts
lake build +MathLibrary.FunctionalAnalysis.PointwiseUnboundedOperatorFamilies
lake build +MathLibrary.FunctionalAnalysis.PointwiseOperatorLimitsOnCompactSets
lake build +MathLibrary.FunctionalAnalysis.NullSequenceReadouts
lake build +MathLibrary.FunctionalAnalysis.IntervalAveragesAndEndpointEvaluation
lake build +MathLibrary.FunctionalAnalysis.OpenMappingBallEstimates
lake build +MathLibrary.FunctionalAnalysis.QuantitativeOpenMappingAndInverses
lake build +MathLibrary.FunctionalAnalysis.DerivativeWithZeroInitialValue
lake build +MathLibrary.FunctionalAnalysis.FiniteSupportNormComparison
lake build +MathLibrary.FunctionalAnalysis.EndpointSubtraction
lake build +MathLibrary.FunctionalAnalysis.PreimageNorm
lake build +MathLibrary.FunctionalAnalysis.OpenMappingExercises
python3 verify_sources.py --index MathLibrary/FunctionalAnalysis/SOURCE_INDEX.jsonl
```

复核使用 Lean 4.29.1 和清单固定的 Mathlib 修订 `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。每题按一个原对象计数，题解使用独立的来源和锚点。当前索引覆盖九十一个原对象，其中四十一题核对了配套题解。
