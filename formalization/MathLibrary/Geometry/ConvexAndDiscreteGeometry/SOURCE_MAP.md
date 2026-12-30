# 凸几何与离散几何

第一批核对第一章练习 1.1 及其配对解答，教材修订为 `83557766cc91383beb8d514e1de88083b5494b33`。[教材](../../../../books/convex-and-discrete-geometry/01_convex_hulls_and_support.md) · [题解](../../../../books/convex-and-discrete-geometry/SOLUTIONS.md#第一章) · [来源锚](../../../source-anchors/book-convex-and-discrete-geometry/01-convex-hulls-and-support.md) · [来源索引](SOURCE_INDEX.jsonl)

[`RectangleHull.lean`](RectangleHull.lean) 按题设顺序在实坐标平面中定义四个顶点。`rectangle_hull` 证明它们的凸包恰为闭矩形 $[0,2]\times[0,1]$。`rectangle_weights_spec` 验证题解给出的四个权重，对闭矩形内任意点均非负、相加为 $1$，且加权和等于该点。凸包向矩形的包含使用矩形的凸性。

教材对象登记为 `proved`，配对解答登记为 `conclusions_matched`。索引重放核对题面、题解的原文哈希和四个声明。模块的七个内核声明所依赖的公理限于 `propext`、`Classical.choice` 和 `Quot.sound`。

## 三角形、倒数点集与一次消元

第二批沿用同一教材修订，登记例 1.4、例 1.7 和练习 1.2。三个对象均为 `proved`，练习 1.2 的配对解答为 `conclusions_matched`。[第二批来源锚](../../../source-anchors/book-convex-and-discrete-geometry/02-first-chapter-examples.md)

- [`TriangleHull.lean`](TriangleHull.lean) 由坐标确定归一化重心权重，验证三角形的三个不等式和三条边的并的零权重判据。$AB$ 的中点与 $C$ 的组合给出三个权重都为 $1/3$ 的点，验证三条边的并不凸。
- [`ReciprocalHull.lean`](ReciprocalHull.lean) 用足够小的倒数与端点 $1$ 的两点组合证明凸包恰为横轴上的 $(0,1]$。生成点集有界，但其凸包缺少生成点列的极限，因而不闭且不紧。
- [`AffineElimination.lean`](AffineElimination.lean) 验证练习 1.2 中首项为 $1$ 的仿射依赖唯一。最小比值确为 $1/6$，并且恰在第一、第三项取得。按此步长更新权重，两项同时消失，余下的两项凸组合与原式均给出 $(0,1/3)$。

三个新模块共登记二十个声明。三十三个内核声明所依赖的公理限于 `propext`、`Classical.choice` 和 `Quot.sound`。

## 支撑函数与开条带

第三批沿用同一教材修订，登记定义 1.10、命题 1.11 和练习 1.4。三个对象均为 `proved`，练习 1.4 的配对解答为 `conclusions_matched`。[第三批来源锚](../../../source-anchors/book-convex-and-discrete-geometry/03-support-functions.md)

- [`SupportFunctions.lean`](SupportFunctions.lean) 用扩展实数的上确界定义支撑值，并证明非空集合的支撑值为实数或正无穷。坐标泛函给出教材点积，非零方向的取等超平面与集合相交，并使集合位于对应半空间内。取凸包保持支撑值。连续线性泛函在非空紧集上取到有限最大值。有限生成族的取等点组成取等生成点的凸包。
- [`HalfstripSupport.lean`](HalfstripSupport.lean) 验证 $x>0$、$0<y\le 1$ 的条带在 $a>0$ 时支撑值为正无穷，在 $a\le 0$ 时为 $\max(0,b)$。题解中的两个倒数点列给出有限分支的下界。在 $a=0$、$b>0$ 时恰于 $y=1$ 取等，零方向上各点均取等。

两个新模块登记二十三个声明，并引用两个标准库声明核对扩展实数的有限值表示和有限坐标泛函的连续性。三十一个内核声明所依赖的公理限于 `propext`、`Classical.choice` 和 `Quot.sound`。

## 三角形支撑面、单纯形重心与紧凸包

第四批沿用同一教材修订，登记例 1.12、练习 1.3 和练习 1.5。三个对象均为 `proved`，两道练习的配对解答均为 `conclusions_matched`。[第四批来源锚](../../../source-anchors/book-convex-and-discrete-geometry/04-simplex-and-triangle-support.md)

- [`TriangleSupport.lean`](TriangleSupport.lean) 计算三角形在任意方向的支撑值 $\max\{0,2a,3b\}$。验证唯一最大值对应的顶点、两项并列时的整条边，以及零方向时的整个三角形。分别核对方向 $(1,1)$ 和 $(3,2)$ 的取等集，并验证后者的支撑半空间等价于斜边不等式。
- [`SimplexBarycenter.lean`](SimplexBarycenter.lean) 验证零向量和实坐标标准基的重心属于其凸包。在任意有限凸表示中，合并重复顶点后的总权重均为 $1/(d+1)$，所以每个顶点都出现于正权重项，项数至少为 $d+1$。
- [`CompactConvexHull.lean`](CompactConvexHull.lean) 用 Carathéodory 定理为非空紧集的凸包点取得表示，并以零权重补足 $d+1$ 项。证明系数单纯形与 $K^{d+1}$ 的乘积紧，且联合连续的凸组合映射的像恰好是凸包。

三个新模块登记二十五个声明。题 1.5 另逐项引用 Mathlib 的 Carathéodory 表示与系数单纯形紧性。五十一个内核声明所依赖的公理限于 `propext`、`Classical.choice` 和 `Quot.sound`。

## 最近点与投影射线

第五批登记第二章定义 2.1、命题 2.2、例 2.3、命题 2.4 和练习 2.3。五个对象均为 `proved`，练习 2.3 的配对解答为 `conclusions_matched`。[教材第二章](../../../../books/convex-and-discrete-geometry/02_nearest_points_and_separation.md) · [题解](../../../../books/convex-and-discrete-geometry/SOLUTIONS.md#第二章) · [第五批来源锚](../../../source-anchors/book-convex-and-discrete-geometry/05-nearest-points-and-projection-rays.md)

- [`NearestPoint.lean`](NearestPoint.lean) 以 Mathlib 的实值集合距离定义最近点，并在唯一存在时取投影。沿凸组合的平方距离恒等式给出严格凸性，并验证距离与平方距离的最小点一致。有限维实空间的闭球紧性给出最近点存在，严格凸性给出唯一性。模块也验证最近点的内积判据与平方距离下界。
- [`ProjectionExamples.lean`](ProjectionExamples.lean) 核验半开区间缺少最近点及实直线两点集有两个最近点的例子。对闭凸集，非负步长保持投影。负步长保持投影当且仅当法向与每个可行位移正交，并核验半直线的负步长反例。

两个新模块登记二十个声明。六个 Mathlib 声明对应距离的基本性质、有限维空间及闭集的距离取到性质和内积判据。二十四个内核声明所依赖的公理限于 `propext`、`Classical.choice` 和 `Quot.sound`。

## 严格分离与最大支撑差

第六批登记第二章定义 2.5、定理 2.6 和练习 2.5。三个对象均为 `proved`，练习 2.5 的配对题解为 `conclusions_matched`。[第六批来源锚](../../../source-anchors/book-convex-and-discrete-geometry/06-projection-separation-and-support-gap.md)

- [`ProjectionSeparation.lean`](ProjectionSeparation.lean) 把内积的等值集定义为 Mathlib 仿射子空间，验证严格分离时的双侧正余量。对于闭凸集的外点，最近点给出取到支撑值的方向。经过中点的分离面在两侧留下至少半个法向平方范数的读数余量。
- [`SupportGap.lean`](SupportGap.lean) 在支撑值有限的单位方向中，验证最大支撑差等于点到集合的距离。达到该值的方向唯一，等于投影点指向外点的归一化位移。

两个新模块登记十一个声明。三个 Mathlib 声明对应内积泛函、仿射子空间的原像和柯西–施瓦茨不等式。十八个内核声明所依赖的公理限于 `propext`、`Classical.choice` 和 `Quot.sound`。

## 半平面投影与非扩张性

第七批登记第二章例 2.7、练习 2.1 和练习 2.4。三个对象均为 `proved`，两道练习的配对题解均为 `conclusions_matched`。[第七批来源锚](../../../source-anchors/book-convex-and-discrete-geometry/07-halfplane-projections-and-nonexpansiveness.md)

- [`HalfspaceProjection.lean`](HalfspaceProjection.lean) 验证半空间的闭性、凸性、边界点和零法向退化情形。用最近点判据分别处理半空间内外的点，证得投影公式和距离公式。
- [`PlaneProjectionExamples.lean`](PlaneProjectionExamples.lean) 在 Mathlib 欧氏平面中计算开头例子的投影与距离，核对练习 2.1 的三个投影和距离，并验证通过中点的分离直线确为 $2u-v=3$。
- [`ProjectionNonexpansive.lean`](ProjectionNonexpansive.lean) 由投影判据和柯西–施瓦茨不等式证明非扩张性。题解中两外点之间的距离与对应投影之间的距离均为 $1$，验证常数 $1$ 的锐性。

三个模块登记二十个新声明，来源索引另引用三个 Mathlib 声明。三个模块的三十个内核声明所依赖的公理限于 `propext`、`Classical.choice` 和 `Quot.sound`。

## 圆盘与线段的投影

第八批登记第二章例 2.8 和练习 2.2。两项均为 `proved`，练习的配对题解为 `conclusions_matched`。[第八批来源锚](../../../source-anchors/book-convex-and-discrete-geometry/08-disc-and-segment-projections.md)

- [`BallProjection.lean`](BallProjection.lean) 使用 Mathlib 的闭球。内点保持原位，外点沿圆心方向投影到边界。圆盘例题的投影为 $(11/5,3/5)$，距离为 $3$，零半径情形也已证明。
- [`SegmentProjection.lean`](SegmentProjection.lean) 展开距离平方并配方，将最优线参数截断到 $[0,1]$。三个双向判据分别刻画两个端点和开线段，重合端点时投影为公共端点。

两个模块登记十一个新声明，来源索引另引用七个 Mathlib 声明。两个模块的二十五个内核声明所依赖的公理限于 `propext`、`Classical.choice` 和 `Quot.sound`。

## 多面体、支撑面与活跃约束

第九批登记第三章定义 3.1、3.2、3.6、3.7，命题 3.3、推论 3.4、例题 3.5 和练习 3.1。定义 3.6 直接复用 Mathlib 的极点集合，其余七项为 `proved`。练习 3.1 的配对题解为 `conclusions_matched`。[第九批来源锚](../../../source-anchors/book-convex-and-discrete-geometry/09-polyhedra-and-supporting-faces.md)

- [`Polyhedra.lean`](Polyhedra.lean) 用有限约束表定义闭凸可行域，验证空表和零法向行，并给出活跃行与局部可行方向的定义。
- [`SupportingFaces.lean`](SupportingFaces.lean) 将支撑平面的有效上界和接触条件接到 Mathlib 的暴露集与极端子集接口。正权重合成行取等，当且仅当每个参与行均取等。
- [`PolyhedralPlaneExamples.lean`](PolyhedralPlaneExamples.lean) 验证三角形的两条支撑直线截出同一顶点，以及中间截线的反例。退化线段练习逐点给出活跃行，验证活跃法向的张成空间、全部顶点和 $y=0$ 的支撑面。

三个模块登记三十二个新声明，来源索引引用十二个 Mathlib 声明。三个模块的五十八个内核声明所依赖的公理限于 `propext`、`Classical.choice` 和 `Quot.sound`。

## 可行方向、极点与线性目标

第十批登记第三章引理 3.8、命题 3.9、推论 3.10、例题 3.11 和练习 3.4。五项均为 `proved`，练习 3.4 的配对题解为 `conclusions_matched`。[第十批来源锚](../../../source-anchors/book-convex-and-discrete-geometry/10-polyhedral-directions-and-extreme-points.md)

- [`PolyhedralDirections.lean`](PolyhedralDirections.lean) 由有限约束的共同正步长刻画局部可行性。双向可行性等价于属于共同核，极点等价于共同核为零。有限维时，活跃法向张成全空间当且仅当能从中选出一组基。若一条整直线可行，经过任一可行点的平行直线也可行，因而极点集合为空。
- [`PolyhedralObjectives.lean`](PolyhedralObjectives.lean) 验证带状区域的最优线和无界射线的顶点。练习 3.4 中，非单点多面体的极点是活跃法向之和所定义目标的唯一最大点。单点情形中，任意线性目标均在该点唯一取到最大值，并给出活跃法向相互抵消的具体约束表。

两个模块登记二十四个新声明，来源索引引用十二个 Mathlib 声明。两个模块的四十一个内核声明所依赖的公理限于 `propext`、`Classical.choice` 和 `Quot.sound`。

## 冗余约束与顶点存在性

第十一批登记第三章定义 3.12、命题 3.13、例题 3.14 及练习 3.2、3.3、3.5。六项均为 `proved`，三道练习的配对题解均为 `conclusions_matched`。至此，第三章的十四个正文编号条目和五道练习均已登记。[第十一批来源锚](../../../source-anchors/book-convex-and-discrete-geometry/11-redundant-polyhedral-constraints.md)

- [`RedundantConstraints.lean`](RedundantConstraints.lean) 将删行判据写成扩展实数上确界的比较，验证空可行域、非负组合证书和违反待删行的见证。
- [`PolyhedralRedundancyExamples.lean`](PolyhedralRedundancyExamples.lean) 验证三角形删行前后的顶点、六行系统的两张最简等价子表，以及参数化约束的冗余范围、等号集和暴露面。
- [`PolyhedralVertexExistence.lean`](PolyhedralVertexExistence.lean) 从活跃行数最多的可行点出发，证明沿共同核方向走到第一条新等号会增加活跃行数。由此得到非空多面体有顶点与不含整条直线的等价性。

三个模块登记三十六个新声明，来源索引引用十一个 Mathlib 声明。三个模块的八十五个内核声明所依赖的公理限于 `propext`、`Classical.choice` 和 `Quot.sound`。

## Minkowski 和与紧集支撑函数

第十二批登记第四章定义 4.1、命题 4.2、定义 4.3、命题 4.4、反例 4.5、命题 4.6、反例 4.7 及练习 4.2。定义 4.1 和命题 4.2 直接引用 Mathlib。其余六项为 `proved`，练习 4.2 的配对题解为 `conclusions_matched`。[第十二批来源锚](../../../source-anchors/book-convex-and-discrete-geometry/12-minkowski-and-compact-support.md)

- [`CompactSupport.lean`](CompactSupport.lean) 将扩展实数支撑值接到非空紧集上的实数最大值，验证 Minkowski 和及非负数乘的运算规则。归一化分离方向给出单位支撑半空间的交表示和包含判据。
- [`MinkowskiSupportExamples.lean`](MinkowskiSupportExamples.lean) 验证负倍数的区间反例、端点集与线段的支撑函数都为横向投影的绝对值，以及两点集的两次缩放反例。

两个模块登记十五个新声明，来源索引引用十八个 Mathlib 声明。两个模块的三十二个内核声明所依赖的公理限于 `propext`、`Classical.choice` 和 `Quot.sound`。

## 凸集分离、边界支撑与距离

第十三批登记第五章定义 5.1 至推论 5.10，以及练习 5.4。定义 5.1 和命题 5.2 精确复用本书第二章的声明，其余九项有新完整证明。练习 5.4 的配对题解为 `conclusions_matched`。[教材第五章](../../../../books/convex-and-discrete-geometry/05_supporting_hyperplane_separation.md) · [题解](../../../../books/convex-and-discrete-geometry/SOLUTIONS.md#第五章) · [第十三批来源锚](../../../source-anchors/book-convex-and-discrete-geometry/13-convex-separation-boundary-and-distance.md)

- [`SupportingSeparation.lean`](SupportingSeparation.lean) 按第五章的逐点不等式定义固定水平的严格分离。连接接触点、支撑面与达到的支撑值，由归一化投影位移得到全部中间水平的严格分离，并用有实际接触点的支撑半空间之交恢复闭凸集。
- [`BoundarySupport.lean`](BoundarySupport.lean) 用外点的投影、单位球面上的收敛子列和内积极限构造环境边界处的支撑超平面，并证明每个接触点都在边界上。
- [`SeparationExamples.lean`](SeparationExamples.lean) 验证开区间到外点的距离取不到，计算欧氏楔形的投影、距离与分离线，并核对两列外点的极限法向和对应的两条不同支撑线。
- [`ClosedConvexSupportGap.lean`](ClosedConvexSupportGap.lean) 验证闭单位球中有限支撑方向上的最大支撑差，给出内点和外点各自的取等见证，并计算单位圆盘圆心处的单位方向反例。

四个新模块登记二十五个公开声明。三十五个内核声明所依赖的公理限于 `propext`、`Classical.choice` 和 `Quot.sound`。

## 强分离、接触与投影等号

第十四批登记第五章定义 5.11、反例 5.12，以及练习 5.1、5.2、5.3、5.5。四道练习的配对题解均为 `conclusions_matched`。至此，第五章十二个正文编号条目与五道练习均已登记。[第十四批来源锚](../../../source-anchors/book-convex-and-discrete-geometry/14-strong-separation-and-projection-equality.md)

- 强分离的两个水平给出统一的正距离下界。紧集使最近点对取到距离，由两个投影判据得出配答中的单位法向及分离水平。[`StrongSeparation.lean`](StrongSeparation.lean)
- 验证两个双曲闭凸区域分别处于横轴两侧，均非紧，且互相逼近的点对距离趋于零。上方区域向下的支撑值为零且没有接触点。[`NoncompactSeparation.lean`](NoncompactSeparation.lean)
- 验证投影差与残差差的平方和估计、取等条件和单接触假设下的严格缩短。[`ProjectionEquality.lean`](ProjectionEquality.lean)
- 计算单位三角形上两个投影、两个分离水平和对应的接触集。验证抛物线上图集在每个指定边界点的支撑直线及唯一性。[`PlanarSupportingLines.lean`](PlanarSupportingLines.lean)

四个新模块登记三十二个公开声明，原平面例题模块提供两个可复用的坐标接口。五个模块的七十二个内核声明所依赖的公理限于 `propext`、`Classical.choice` 和 `Quot.sound`。

## Radon 分拆与平面四点

第十五批登记第六章引理 6.1 与练习 6.1。练习的配对题解为 `conclusions_matched`。[教材第六章](../../../../books/convex-and-discrete-geometry/06_radon_helly_and_infeasibility_certificates.md) · [题解](../../../../books/convex-and-discrete-geometry/SOLUTIONS.md#第六章) · [第十五批来源锚](../../../source-anchors/book-convex-and-discrete-geometry/15-radon-partitions-and-plane-example.md)

- 用 Mathlib 的仿射依赖版 Radon 定理，验证欧氏空间的维数界与仿射子空间的方向维数界。分拆覆盖全体下标，两组均非空，允许同一坐标的多个下标。[`RadonPartitions.lean`](RadonPartitions.lean)
- 核验平面四点的重心等式与唯一仿射依赖方向，证明两组凸包的交恰为 $P$，且只有这组分拆及其交换。[`RadonPlaneExample.lean`](RadonPlaneExample.lean)

两个新模块登记八个公开声明。十六个内核声明所依赖的公理限于 `propext`、`Classical.choice` 和 `Quot.sound`。

## Helly 界、单纯形刻面与紧性

第十六批登记第六章定理 6.3、例 6.4、推论 6.5、练习 6.2 和练习 6.3。两道练习的配对题解为 `conclusions_matched`。[第十六批来源锚](../../../source-anchors/book-convex-and-discrete-geometry/16-helly-bounds-and-compactness.md)

- 用 Mathlib 的有限 Helly 定理得到欧氏空间的空交子族证书。将仿射子空间中的集合拉回方向子模，得到以方向维数计的界。有限子族的紧交集给出全族公共点。[`FiniteHelly.lean`](FiniteHelly.lean)
- 证明单纯形的每个对面刻面紧且凸，任何真子族都有共同顶点，而所有刻面的交为空。练习 6.2 采用前 $r$ 个坐标方向上的标准单纯形，并核对该子空间的维数。[`SimplexFacets.lean`](SimplexFacets.lean)
- 核验 $d$ 条坐标非负约束和坐标和至多为 $-1$ 的闭半空间。删去和约束取原点，删去某个坐标约束取相应的负标准基向量。[`SharpHellyHalfspaces.lean`](SharpHellyHalfspaces.lean)
- 验证闭射线族的有限交及其最大左端点，以及半开区间和闭收缩区间组成的族。两族的总交都为空，分别缺少紧锚点和一个成员的闭性。[`HellyCounterexamples.lean`](HellyCounterexamples.lean)

四个新模块登记三十个公开声明。四十八个内核声明所依赖的公理限于 `propext`、`Classical.choice` 和 `Quot.sound`。

## 四边形分拆、有限生成锥与 Farkas 证书

第十七批登记第六章例 6.2、引理 6.6、定理 6.7、例 6.8，以及练习 6.4、6.5。两道练习的配对题解为 `conclusions_matched`。至此，第六章八个正文编号条目与五道练习均已登记。[第十七批来源锚](../../../source-anchors/book-convex-and-discrete-geometry/17-finite-cones-and-farkas-certificates.md)

- 用有向面积验证凸四边形两条对角线在各自内部相交，并核验单点落在其他三点凸包内时的分拆。[`RadonQuadrilateral.lean`](RadonQuadrilateral.lean)
- 在非负表示中选取最小正支撑，用最小正比值消去线性相关项。线性无关支撑给出维数界和闭嵌入，由有限并得到锥的闭性。[`FiniteCones.lean`](FiniteCones.lean)
- 用投影分离增广锥，验证 Farkas 证书的归一化、稀疏性和互斥性。有效不等式的配答分别处理分离向量末坐标为正和为零的情况。[`FarkasCertificates.lean`](FarkasCertificates.lean)
- 验证三条约束的两个具体证书、每个删一条后的可行见证，以及空可行域无法生成新法向的反例。[`FarkasPlaneExamples.lean`](FarkasPlaneExamples.lean)

四个新模块登记二十个公开声明。五十九个内核声明所依赖的公理限于 `propext`、`Classical.choice` 和 `Quot.sound`。

## 带权半空间深度与凸包交

第十八批登记第七章定义 7.1 与命题 7.2，两项均为 `proved`。[教材第七章](../../../../books/convex-and-discrete-geometry/07_halfspace_depth_and_colorful_helly.md) · [第十八批来源锚](../../../source-anchors/book-convex-and-discrete-geometry/18-weighted-halfspace-depth.md)

- 用有限下标记录重合点的权重。闭半空间计入边界，有限种质量保证深度取到，提高阈值可使边界经过待测点。[`HalfspaceDepth.lean`](HalfspaceDepth.lean)
- 当 $0<r\le 1$ 时，用投影严格分离与开半空间的凸性，将深度至少为 $r$ 的区域写成权重大于 $1-r$ 的下标集的凸包之交。该区域紧且凸，等权且 $r=k/n$ 时只需使用恰有 $n-k+1$ 个下标的集合。[`HalfspaceDepthRegion.lean`](HalfspaceDepthRegion.lean)

两个新模块登记二十个公开声明。四十四个内核声明所依赖的公理限于 `propext`、`Classical.choice` 和 `Quot.sound`。

## 中心对称与正方形的半空间深度

第十九批登记第七章练习 7.2，配对题解为 `conclusions_matched`。[教材第七章](../../../../books/convex-and-discrete-geometry/07_halfspace_depth_and_colorful_helly.md) · [题解](../../../../books/convex-and-discrete-geometry/SOLUTIONS.md#第七章) · [第十九批来源锚](../../../source-anchors/book-convex-and-discrete-geometry/19-centrally-symmetric-depth.md)

按位置汇总重合点的权重，证明反射保持任意集合的质量。每个包含中心的闭半空间与它的反射覆盖全空间，故中心深度至少为 $1/2$。对等权正方形，四个三点凸包的对角线约束把深度至少为 $1/2$ 的区域缩到中心。右侧闭半平面恰含两个角点，给出 $1/2$ 的上界，与对称性下界相合。[`SymmetricDepth.lean`](SymmetricDepth.lean)

新模块登记八个公开声明。二十四个内核声明所依赖的公理限于 `propext`、`Classical.choice` 和 `Quot.sound`。

## 一维半空间深度与中位数区间

第二十批登记第七章例 7.3。[教材例 7.3](../../../../books/convex-and-discrete-geometry/07_halfspace_depth_and_colorful_helly.md#71-半空间深度等于一族凸包的交) · [第二十批来源锚](../../../source-anchors/book-convex-and-discrete-geometry/20-line-depth-and-medians.md)

由法向的正负把经过待测点的半空间化为两条闭射线。等权时按下标计数，两侧都计入等于待测点的下标。非降序数据用 `Fin n` 从零开始编号，`k` 和 `k.rev` 对应两个端点的顺序统计量。端点倒置时区域为空，两个不同实数的最大深度为 $1/2$，恰在两点间的闭区间取到。[`LineHalfspaceDepth.lean`](LineHalfspaceDepth.lean)

新模块登记八个公开声明。二十四个内核声明所依赖的公理限于 `propext`、`Classical.choice` 和 `Quot.sound`。

## 加权中心点定理

第二十一批登记第七章定理 7.4。[教材第七章](../../../../books/convex-and-discrete-geometry/07_halfspace_depth_and_colorful_helly.md) · [第二十一批来源锚](../../../source-anchors/book-convex-and-discrete-geometry/21-weighted-centerpoint.md)

对每组至多维数加一的凸包，补下标集的权重总和小于一，因而存在一个共有的正权下标。用仿射子空间内的有限 Helly 定理取到公共点，再由凸包交表示读出它在环境空间中的深度。等权情形把质量乘以总下标数并向上取整。零维仿射张成时，全部下标集中在深度为一的同一位置。[`WeightedCenterpoint.lean`](WeightedCenterpoint.lean)

新模块登记六个公开声明。十二个内核声明所依赖的公理限于 `propext`、`Classical.choice` 和 `Quot.sound`。

## 单纯形的深度与最坏界

第二十二批登记第七章例 7.5。[教材第七章](../../../../books/convex-and-discrete-geometry/07_halfspace_depth_and_colorful_helly.md) · [第二十二批来源锚](../../../source-anchors/book-convex-and-discrete-geometry/22-simplex-depth-sharpness.md)

用严格分离给出经过外点、与整个单纯形不交的闭半空间，得到外点深度为零。在单纯形内，用正重心坐标的线性部分构造法向，验证对应闭半空间恰含一个顶点。等权深度区域的凸包交公式说明单纯形内及其边界上的每一点都达到单个顶点的权重。因此在 $d$ 维中，最大深度恰为 $1/(d+1)$。[`SimplexHalfspaceDepth.lean`](SimplexHalfspaceDepth.lean)

新模块登记四个公开声明。六个内核声明所依赖的公理限于 `propext`、`Classical.choice` 和 `Quot.sound`。

## 有限彩色 Helly 定理

第二十三批登记第七章定理 7.6。[教材第七章](../../../../books/convex-and-discrete-geometry/07_halfspace_depth_and_colorful_helly.md) · [第二十三批来源锚](../../../source-anchors/book-convex-and-discrete-geometry/23-colorful-helly.md)

对每个成员收集所有包含该成员的彩虹选择所取的公共点，再取凸包，得到保留相交条件的紧凸子族。选择最近点范数最大的彩虹交集。若范数为零，所有成员都含原点。若范数为正，使用开球和有限 Helly 找到固定子族，其交集与开球相离。替换遗漏颜色的任一成员时，最近距离的最大性与固定子族的投影唯一性使该颜色共享原最近点。[`ColorfulHelly.lean`](ColorfulHelly.lean)

新模块登记三个公开声明。九个内核声明所依赖的公理限于 `propext`、`Classical.choice` 和 `Quot.sound`。

## 加权单纯形的深度与三角形实例

第二十四批登记第七章练习 7.1，并核对原配答。[题目](../../../../books/convex-and-discrete-geometry/07_halfspace_depth_and_colorful_helly.md) · [配答](../../../../books/convex-and-discrete-geometry/SOLUTIONS.md) · [第二十四批来源锚](../../../source-anchors/book-convex-and-discrete-geometry/24-weighted-simplex-depth.md)

深度区域包含于每个参与求交的凸包。若某顶点的权重低于阈值，删去它所得的凸包仍参与求交，仿射独立性使该顶点的重心坐标为零。权重达到阈值的顶点则属于每个参与的下标集。由此得到正阈值区域及正重心坐标上的最小权重公式，涵盖低维单纯形。单顶点深度为一，原题三角形外深度为零，四个指定阈值依次得到全三角形、闭线段、单点及空集。[`WeightedSimplexDepth.lean`](WeightedSimplexDepth.lean)

新模块登记五个公开声明。二十二个内核声明所依赖的公理限于 `propext`、`Classical.choice` 和 `Quot.sound`。

## 重复下标与中心点取整界

第二十五批登记第七章练习 7.3，并核对原配答。[题目](../../../../books/convex-and-discrete-geometry/07_halfspace_depth_and_colorful_helly.md) · [配答](../../../../books/convex-and-discrete-geometry/SOLUTIONS.md) · [第二十五批来源锚](../../../source-anchors/book-convex-and-discrete-geometry/25-repeated-simplex-sharpness.md)

将 $n$ 个下标与单纯形各顶点的副本编号建立双射。整除后的商给出每个顶点的基础副本数，余数给出各得一个额外副本的前若干顶点。实际支撑凸包之外可分离出一个计数为零的闭半空间。凸包之内，未分配顶点的重心坐标为零，正坐标可隔出一个有副本的顶点。结合加权中心点定理，所构造点族的中心点达到取整后的计数界。[`RepeatedSimplexSharpness.lean`](RepeatedSimplexSharpness.lean)

新模块登记九个公开声明。二十六个内核声明所依赖的公理限于 `propext`、`Classical.choice` 和 `Quot.sound`。

## 独立复核

从 `formalization/` 使用 Lean 4.29.1 和 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6` 构建本书模块并重放来源索引。

```sh
lake build \
  +MathLibrary.Geometry.ConvexAndDiscreteGeometry.RectangleHull:olean \
  +MathLibrary.Geometry.ConvexAndDiscreteGeometry.TriangleHull:olean \
  +MathLibrary.Geometry.ConvexAndDiscreteGeometry.ReciprocalHull:olean \
  +MathLibrary.Geometry.ConvexAndDiscreteGeometry.AffineElimination:olean \
  +MathLibrary.Geometry.ConvexAndDiscreteGeometry.SupportFunctions:olean \
  +MathLibrary.Geometry.ConvexAndDiscreteGeometry.HalfstripSupport:olean \
  +MathLibrary.Geometry.ConvexAndDiscreteGeometry.TriangleSupport:olean \
  +MathLibrary.Geometry.ConvexAndDiscreteGeometry.SimplexBarycenter:olean \
  +MathLibrary.Geometry.ConvexAndDiscreteGeometry.CompactConvexHull:olean \
  +MathLibrary.Geometry.ConvexAndDiscreteGeometry.NearestPoint:olean \
  +MathLibrary.Geometry.ConvexAndDiscreteGeometry.ProjectionExamples:olean \
  +MathLibrary.Geometry.ConvexAndDiscreteGeometry.ProjectionSeparation:olean \
  +MathLibrary.Geometry.ConvexAndDiscreteGeometry.SupportGap:olean \
  +MathLibrary.Geometry.ConvexAndDiscreteGeometry.HalfspaceProjection:olean \
  +MathLibrary.Geometry.ConvexAndDiscreteGeometry.PlaneProjectionExamples:olean \
  +MathLibrary.Geometry.ConvexAndDiscreteGeometry.ProjectionNonexpansive:olean \
  +MathLibrary.Geometry.ConvexAndDiscreteGeometry.BallProjection:olean \
  +MathLibrary.Geometry.ConvexAndDiscreteGeometry.SegmentProjection:olean \
  +MathLibrary.Geometry.ConvexAndDiscreteGeometry.Polyhedra:olean \
  +MathLibrary.Geometry.ConvexAndDiscreteGeometry.SupportingFaces:olean \
  +MathLibrary.Geometry.ConvexAndDiscreteGeometry.PolyhedralPlaneExamples:olean \
  +MathLibrary.Geometry.ConvexAndDiscreteGeometry.PolyhedralDirections:olean \
  +MathLibrary.Geometry.ConvexAndDiscreteGeometry.PolyhedralObjectives:olean \
  +MathLibrary.Geometry.ConvexAndDiscreteGeometry.RedundantConstraints:olean \
  +MathLibrary.Geometry.ConvexAndDiscreteGeometry.PolyhedralRedundancyExamples:olean \
  +MathLibrary.Geometry.ConvexAndDiscreteGeometry.PolyhedralVertexExistence:olean \
  +MathLibrary.Geometry.ConvexAndDiscreteGeometry.CompactSupport:olean \
  +MathLibrary.Geometry.ConvexAndDiscreteGeometry.MinkowskiSupportExamples:olean \
  +MathLibrary.Geometry.ConvexAndDiscreteGeometry.SupportingSeparation:olean \
  +MathLibrary.Geometry.ConvexAndDiscreteGeometry.BoundarySupport:olean \
  +MathLibrary.Geometry.ConvexAndDiscreteGeometry.SeparationExamples:olean \
  +MathLibrary.Geometry.ConvexAndDiscreteGeometry.ClosedConvexSupportGap:olean \
  +MathLibrary.Geometry.ConvexAndDiscreteGeometry.StrongSeparation:olean \
  +MathLibrary.Geometry.ConvexAndDiscreteGeometry.NoncompactSeparation:olean \
  +MathLibrary.Geometry.ConvexAndDiscreteGeometry.ProjectionEquality:olean \
  +MathLibrary.Geometry.ConvexAndDiscreteGeometry.PlanarSupportingLines:olean \
  +MathLibrary.Geometry.ConvexAndDiscreteGeometry.RadonPartitions:olean \
  +MathLibrary.Geometry.ConvexAndDiscreteGeometry.RadonPlaneExample:olean \
  +MathLibrary.Geometry.ConvexAndDiscreteGeometry.FiniteHelly:olean \
  +MathLibrary.Geometry.ConvexAndDiscreteGeometry.SimplexFacets:olean \
  +MathLibrary.Geometry.ConvexAndDiscreteGeometry.SharpHellyHalfspaces:olean \
  +MathLibrary.Geometry.ConvexAndDiscreteGeometry.HellyCounterexamples:olean \
  +MathLibrary.Geometry.ConvexAndDiscreteGeometry.FiniteCones:olean \
  +MathLibrary.Geometry.ConvexAndDiscreteGeometry.FarkasCertificates:olean \
  +MathLibrary.Geometry.ConvexAndDiscreteGeometry.RadonQuadrilateral:olean \
  +MathLibrary.Geometry.ConvexAndDiscreteGeometry.FarkasPlaneExamples:olean \
  +MathLibrary.Geometry.ConvexAndDiscreteGeometry.HalfspaceDepth:olean \
  +MathLibrary.Geometry.ConvexAndDiscreteGeometry.HalfspaceDepthRegion:olean \
  +MathLibrary.Geometry.ConvexAndDiscreteGeometry.SymmetricDepth:olean \
  +MathLibrary.Geometry.ConvexAndDiscreteGeometry.LineHalfspaceDepth:olean \
  +MathLibrary.Geometry.ConvexAndDiscreteGeometry.WeightedCenterpoint:olean \
  +MathLibrary.Geometry.ConvexAndDiscreteGeometry.SimplexHalfspaceDepth:olean \
  +MathLibrary.Geometry.ConvexAndDiscreteGeometry.ColorfulHelly:olean \
  +MathLibrary.Geometry.ConvexAndDiscreteGeometry.WeightedSimplexDepth:olean \
  +MathLibrary.Geometry.ConvexAndDiscreteGeometry.RepeatedSimplexSharpness:olean
python3 verify_sources.py --index MathLibrary/Geometry/ConvexAndDiscreteGeometry/SOURCE_INDEX.jsonl
```
