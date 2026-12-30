# 代数拓扑来源对照

## 第一章练习 1.2

本批采用教材修订 `83557766cc91383beb8d514e1de88083b5494b33`，对应第一章练习 1.2 与解答 1.2。原题和配答各自的行区间、整文件及区间 SHA-256 记录于本册索引。 [第一章](../../../books/algebraic-topology/01_homotopy_and_deformation_retracts.md#练习) [配对题解](../../../books/algebraic-topology/SOLUTIONS.md#第一章) [来源索引](SOURCE_INDEX.jsonl) [稳定锚稿](../../source-anchors/book-algebraic-topology/01-interval-endpoints.md)

`endpoint_inclusion` 是实数子空间 $\{0,1\}$ 到 $[0,1]$ 的包含。`not_exists_continuous_endpoint_retraction` 排除以此包含为右逆的连续映射。证明按题解复合到 $\mathbb{R}$ 的包含，取实值映射的两个端点，经中间值定理取得 $1/2$，再以原映射的值域推出矛盾。

从仓库根目录运行以下命令可单独复核本批。Lean 版本为 4.29.1，Mathlib 固定于 `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。首次检出可先通过官方缓存端点获取本模块的两个导入及其传递依赖。

```sh
cd formalization
env -u MATHLIB_CACHE_USE_CLOUDFLARE MATHLIB_CACHE_GET_URL=https://cache.mathlib.org/mathlib4 \
  lake exe cache get Mathlib.Topology.MetricSpace.Pseudo.Lemmas Mathlib.Topology.Order.IntermediateValue
lake --no-cache build +MathLibrary.AlgebraicTopology.IntervalEndpoints:olean
```

## 第一章练习 1.1

同一教材修订中的练习 1.1 与解答 1.1 对应 `AnnulusDeformation`。圆环是欧氏平面 `EuclideanSpace ℝ (Fin 2)` 中范数介于 1 和 2 的子空间。外圆是以零为中心、半径为 2 的度量球面。 [原题](../../../books/algebraic-topology/01_homotopy_and_deformation_retracts.md#练习) [配对题解](../../../books/algebraic-topology/SOLUTIONS.md#第一章) [稳定锚稿](../../source-anchors/book-algebraic-topology/02-annulus-outer-circle.md)

`radial_scale` 与 `radial_motion` 实现解答中的径向公式。`radial_motion_norm` 证明运动点的范数是原半径与 2 的凸组合，`radial_motion_mem` 给出圆环的两条界。`retraction_apply` 给出末时刻的径向投影，`retraction_comp_inclusion` 核对回缩等式。`deformation` 将联合连续性、两端映射与全程固定外圆组合为 `HomotopyRel`，时间为积空间的第一坐标。

```sh
cd formalization
env -u MATHLIB_CACHE_USE_CLOUDFLARE MATHLIB_CACHE_GET_URL=https://cache.mathlib.org/mathlib4 \
  lake exe cache get Mathlib.Analysis.InnerProductSpace.PiL2 Mathlib.Topology.Homotopy.Basic
lake --no-cache build +MathLibrary.AlgebraicTopology.AnnulusDeformation:olean
```

## 第一章命题 1.4 与练习 1.3

`MappingCylinder` 是以 $(x,0)\sim f(x)$ 为生成关系的不交并商。`top_embedding` 和 `base_embedding` 对应柱顶和目标端的实际拓扑嵌入。回缩在每条柱线上取附着点，在目标端取恒等。两个复合等式分别给出到目标端的回缩和原映射 $f$。 [第一章](../../../books/algebraic-topology/01_homotopy_and_deformation_retracts.md#14-映射柱) [稳定锚稿](../../source-anchors/book-algebraic-topology/03-mapping-cylinder.md)

`deformation` 在柱线上按 $(1-s)t$ 改变柱坐标，通过 Mathlib 的商映射乘积连续下降定理证明联合连续，并逐时刻固定目标端。`id_homeomorph` 对应练习 1.3 的两张互逆连续映射，`id_homeomorph_base_range` 将目标端的像识别为 $X\times\{0\}$。 [配对题解](../../../books/algebraic-topology/SOLUTIONS.md#第一章)

```sh
cd formalization
lake --no-cache build +MathLibrary.AlgebraicTopology.MappingCylinder:olean
```

## 第一章映射锥的泛性质与练习 1.4

`MappingCone` 是三分支不交并在两端粘合后的商空间。`induced_homotopy` 从锥上的连续映射取回柱线同伦，`existsUnique_lift` 由底部映射、锥顶值与相容同伦给出唯一的连续下降。`empty_source_homeomorph` 给出空源时与目标和单点的不交并的同胚。 [第一章](../../../books/algebraic-topology/01_homotopy_and_deformation_retracts.md#15-锥与映射锥) [稳定锚稿](../../source-anchors/book-algebraic-topology/04-mapping-cone-circle.md)

练习 1.4 用离散 `Bool` 表示两点、`PUnit` 表示单点，值域是 Mathlib 的复数单位圆。`half_circle_re` 和 `half_circle_im` 核对上下半圆的两套坐标公式。`circle_map` 将附着点送到 $1$，将锥顶送到 $-1$。余弦严格单调和正弦在内部的符号给出单射，主值辐角给出满射。`cone_homeomorph` 由紧空间到 Hausdorff 空间的连续双射得到。 [配对题解](../../../books/algebraic-topology/SOLUTIONS.md#第一章)

```sh
cd formalization
env -u MATHLIB_CACHE_USE_CLOUDFLARE MATHLIB_CACHE_GET_URL=https://cache.mathlib.org/mathlib4 \
  lake exe cache get Mathlib.Analysis.SpecialFunctions.Complex.Circle Mathlib.Topology.Homotopy.Basic
lake --no-cache build +MathLibrary.AlgebraicTopology.MappingConeCircle:olean
```

## 第一章引理 1.3

`isQuotientMap_prod_unitInterval` 证明任意商映射与闭单位区间上的恒等映射取积后仍为商映射。证明使用区间内的紧邻域和管状引理得到开条带，再利用它对商映射纤维的饱和性，将条带下降为商空间中的开集。 [原文](../../../books/algebraic-topology/01_homotopy_and_deformation_retracts.md#13-商拓扑中的时间参数) [稳定锚稿](../../source-anchors/book-algebraic-topology/05-quotient-interval.md)

```sh
cd formalization
lake --no-cache build +MathLibrary.AlgebraicTopology.QuotientInterval:olean
```

## 第一章引理 1.1 与命题 1.2

`existsUnique_continuousMap_finite_closed_cover` 用 Mathlib 的集合粘贴构造全空间函数。目标空间中每个闭集的原像是各闭分支原像在全空间中的有限并，由此得到连续性。覆盖条件也给出粘贴映射的唯一性。 [原文](../../../books/algebraic-topology/01_homotopy_and_deformation_retracts.md#11-随参数连续变化的映射) [稳定锚稿](../../source-anchors/book-algebraic-topology/06-closed-cover-relative-homotopy.md)

命题 1.2 的等价关系、拼接公式与后复合直接引用 Mathlib 的相对同伦结果。`homotopyRel_precomp` 将连续映射前复合到同伦的空间变量上，`homotopyRel_precomp_apply` 给出逐点公式。由此前复合后的固定集取原固定集的原像。

```sh
cd formalization
lake --no-cache build +MathLibrary.AlgebraicTopology.ClosedCoverHomotopy:olean
```

## 第二章命题 2.3 与练习 2.1

`change_basepoint` 在 `FundamentalGroup` 的乘法反群上给出基点变换，使命题与配答中的乘积按教材的顺序先走左边的路径。`based_loop_class_mul` 核对乘积与路径拼接，`change_basepoint_path` 给出 $[\bar u*\alpha*u]$ 的公式。同伦的路径方形等式使用 Mathlib 的 `Path.Homotopic.map_trans_evalAt`，在路径类上用 `mk_trans` 与 `eq` 核对等式。 [原文](../../../books/algebraic-topology/02_fundamental_group_and_van_kampen.md#22-改变空间与移动基点) [稳定锚稿](../../source-anchors/book-algebraic-topology/07-basepoint-change.md)

`basepoint_conjugator` 是以 $y$ 为基点的 $[\bar v*u]$，其逆为 $[\bar u*v]$。`change_basepoint_conj` 在路径类上约去两处 $u*\bar u$，得到配答中的 $c\,\Phi_u(a)\,c^{-1}=\Phi_v(a)$。 [配对题解](../../../books/algebraic-topology/SOLUTIONS.md#第二章)

```sh
cd formalization
env -u MATHLIB_CACHE_USE_CLOUDFLARE MATHLIB_CACHE_GET_URL=https://cache.mathlib.org/mathlib4 \
  lake exe cache get Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
lake --no-cache build +MathLibrary.AlgebraicTopology.BasepointChange:olean
```

## 第二章命题 2.1 与练习 2.4

命题 2.1 直接对应 Mathlib 的 `FundamentalGroupoid`。箭头是固定端点同伦的路径类，复合是 `Path.Homotopic.Quotient.trans`。常值路径、反向路径与路径拼接的公式，以及结合律和逆律，已在该群胚和路径商上核验。 [原文](../../../books/algebraic-topology/02_fundamental_group_and_van_kampen.md#21-路径怎样组成群) [稳定锚稿](../../source-anchors/book-algebraic-topology/08-fundamental-groupoid-cylinder.md)

练习 2.4 沿用第一章的映射柱包含 `base`、回缩 `retraction` 和相对同伦 `deformation`。`fundamentalGroup_mapOfEq_eq_of_relative_homotopy` 将相对同伦限制到环路，并利用两个参数端点仍在固定集合中得到端点固定的路径同伦。`retraction_induced_comp_base` 与 `base_induced_comp_retraction` 给出两条复合的恒等式，据此构造教材乘法顺序下的基本群同构。 [配对题解](../../../books/algebraic-topology/SOLUTIONS.md#第二章)

```sh
cd formalization
lake --no-cache build +MathLibrary.AlgebraicTopology.MappingCylinderFundamentalGroup:olean
```

## 第二章练习 2.2

`fundamental_group_product` 由连续投影在基本群上诱导的两张同态组成。逆映射用 `Path.Homotopic.prod` 将两个路径类的代表逐点配对。Mathlib 的积路径同伦保证代表的选择无关，两条投影等式和坐标重组等式给出互逆性。群乘法沿用教材先走左边路径的约定。 [原题](../../../books/algebraic-topology/02_fundamental_group_and_van_kampen.md#练习) [配对题解](../../../books/algebraic-topology/SOLUTIONS.md#第二章) [稳定锚稿](../../source-anchors/book-algebraic-topology/09-torus-fundamental-group.md)

`circle_fundamental_group` 用实直线到复数单位圆的覆叠 `Circle.exp` 计算单个坐标。基点为 $1$ 的环路从 $0$ 提升，终点是 $-2\pi$ 的整数倍。实直线的单连通性保证终点唯一确定环路类，提升的平移公式给出拼接时整数相加。角度从 $0$ 到 $-2\pi$ 的生成环路先经过下半圆，再经上半圆返回，对应整数 $1$。 [圆周生成元的原文](../../../books/algebraic-topology/02_fundamental_group_and_van_kampen.md#25-圆和-θ-图)

`torus_fundamental_group` 将积同构与两个绕数同构复合。`torus_fundamental_group_apply` 给出先投影后取绕数的坐标公式，`torus_fundamental_group_symm_zpow` 将整数对送到两个圆周生成环路的相应整数次幂所代表的积路径类。

```sh
cd formalization
env -u MATHLIB_CACHE_USE_CLOUDFLARE MATHLIB_CACHE_GET_URL=https://cache.mathlib.org/mathlib4 \
  lake exe cache --skip-proofwidgets get \
  Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps \
  Mathlib.Analysis.Convex.Contractible Mathlib.Analysis.Convex.PathConnected \
  Mathlib.Analysis.SpecialFunctions.Complex.Circle \
  Mathlib.Topology.Homotopy.Lifting Mathlib.Topology.Homotopy.Product
lake --no-cache build +MathLibrary.AlgebraicTopology.TorusFundamentalGroup:olean
```

## 第三章命题 3.2、3.3 与练习 3.1

命题 3.2 对应 Mathlib 的 `IsCoveringMap.liftPath`、投影和起点公式，以及 `eq_liftPath_iff'` 的唯一性。命题 3.3 用 `liftHomotopy` 延拓底边，用 `eq_liftHomotopy_iff'` 判定唯一性。把固定集取为区间的两个端点，`liftHomotopyRel` 固定两侧，并给出两条从同一点起升的路径之间的相对同伦与终点等式。 [原文](../../../books/algebraic-topology/03_covering_spaces.md#31-局部平凡与路径提升) [稳定锚稿](../../source-anchors/book-algebraic-topology/10-covering-lifts-circle-power.md)

`circle_power_fibre_equiv` 把 `ZMod m` 识别为幂覆叠单位元上方的纤维。整数代表 $j$ 对应 $\exp(2\pi i j/m)$。本章取逆时针为正，`circle_counterclockwise_degree` 因此取第二章的顺时针绕数的相反数。`circle_power_lift_standard` 逐点给出标准环路的提升 $t\mapsto\exp(2\pi i(j+kt)/m)$。`circle_power_monodromy` 在路径同伦商上核验，同次数的任意环路的提升终点都标记为 $j+k\pmod m$。 [原题](../../../books/algebraic-topology/03_covering_spaces.md#练习) [配对题解](../../../books/algebraic-topology/SOLUTIONS.md#第三章)

```sh
cd formalization
lake --no-cache build +MathLibrary.AlgebraicTopology.CirclePowerCovering:olean
```

## 第三章覆盖的基本群像与练习 3.2

`covering_fundamental_group_injective` 将 Mathlib 路径同伦商上的单射应用到基本群。`covering_fundamental_group_range_iff` 刻画同态的像。投影环路的提升回到起点，反过来，闭提升可直接作为覆盖空间里的基点环路，且它投影到原环路。 [正文](../../../books/algebraic-topology/03_covering_spaces.md#31-局部平凡与路径提升) [稳定锚稿](../../source-anchors/book-algebraic-topology/11-covering-fundamental-group-torus.md)

`torus_diagonal_cover` 给出 $P(z,w)=(z^2,zw)$。将平方覆盖的局部平凡化与圆周恒等取积，再用同胚 $(z,w)\mapsto(z,zw)$ 拉回，得到 $P$ 的局部片。沿一张平方根片取逆时，第二坐标为 $v/z$。`torus_diagonal_fibre_card` 核验每个纤维恰有两点。 [原题](../../../books/algebraic-topology/03_covering_spaces.md#练习) [配对题解](../../../books/algebraic-topology/SOLUTIONS.md#第三章)

`torus_diagonal_induced_standard` 对标准积环路核验实际投影。按本章逆时针为正的次数约定，`torus_diagonal_integer_map_apply` 给出 $(a,b)\mapsto(2a,a+b)$。像子群由 $(2,1)$ 和 $(0,1)$ 生成，等于 $2\mathbb Z\times\mathbb Z$。

```sh
cd formalization
lake --no-cache build +MathLibrary.AlgebraicTopology.TorusDiagonalCovering:olean
```

## 第三章覆盖提升判据与可用邻域

`covering_lift_subgroup_le` 将一条基点环路送入给定提升，再投影回原环路，得到基本群像包含。`covering_lift_criterion` 复用 Mathlib 的 `IsCoveringMap.existsUnique_continuousMap_lifts_of_range_le` 证明充分性及唯一性。两处都保留了原文指定的基点。 [提升判据](../../../books/algebraic-topology/03_covering_spaces.md#31-局部平凡与路径提升) [稳定锚稿](../../source-anchors/book-algebraic-topology/12-covering-lifts-admissible-opens.md)

`SemilocallySimplyConnected` 要求每一点有开邻域，使其中以该点为基点的环路在全空间可缩。`loops_nullhomotopic_of_basepoint` 利用邻域内部的路径把这一条件传到任意基点。`admissible_covering_open_basis` 对任一给定开邻域，取它与半局部单连通邻域交集中含指定点的道路连通分支，得到所需的可用开集。 [可用邻域](../../../books/algebraic-topology/03_covering_spaces.md#32-从子群构造覆盖)

```sh
cd formalization
lake --no-cache build +MathLibrary.AlgebraicTopology.CoveringPrerequisites:olean
```

## 第三章定义 3.1 与圆周覆盖的开片

`CoveringSheets` 将教材的局部开片表示为一族两两不交的开集。它们的并是均匀覆盖邻域的逆像，每张片的同胚都由原投影给出。`isCoveringBySheets_iff` 证明这一全局定义等价于 Mathlib 的 `IsCoveringMap` 加上满射条件。`CoveringSheets.existsUnique_point` 核验每张片在给定纤维中恰有一点，`IsCoveringBySheets.discrete_fibre` 给出离散子空间拓扑。 [原文](../../../books/algebraic-topology/03_covering_spaces.md#31-局部平凡与路径提升) [稳定锚稿](../../source-anchors/book-algebraic-topology/13-covering-sheets-circle-arcs.md)

`short_circle_arc_chart` 用长度小于一周的开区间给出角坐标。`normalized_circle_sheets` 把 $t\mapsto\exp(2\pi i t)$ 在相应弧上的开片逐一识别为该开区间的整数平移。`circle_power_arc_sheets` 先用角坐标除以 $m$ 选取连续根，再乘以单位元上方的各个纤维点，得到 $m$ 张开片。`circle_power_arc_sheet_inverse` 的逆角坐标为 $(t+j)/m$，其中 $j\in\operatorname{Fin}(m)$。 [圆周覆盖原例](../../../books/algebraic-topology/03_covering_spaces.md#31-局部平凡与路径提升)

```sh
cd formalization
lake --no-cache build +MathLibrary.AlgebraicTopology.CircleCoveringSheets:olean
```

## 第三章覆盖变换与命题 3.5

`DeckTransformations` 是与投影交换的自同胚群，乘法为复合。`deck_eval_injective` 以覆盖提升的唯一性证明，覆盖空间道路连通时，同一个点的像唯一确定覆盖变换。 [原文](../../../books/algebraic-topology/03_covering_spaces.md#33-覆盖变换) [稳定锚稿](../../source-anchors/book-algebraic-topology/14-deck-transformations-normalizer.md)

`covering_subgroup` 取实际覆盖诱导同态的像。按教材先走左边路径的约定，`covering_subgroup_at_monodromy_mem_iff` 证明沿环路 $g$ 到达的新点处的子群为 $g^{-1}Hg$。两个纤维点的子群相同时，提升判据给出两个互逆的覆盖变换。`normalizer_deckHom_monodromy` 核验该变换在提升终点上的路径拼接公式。`normalizer_deckHom_ker` 计算核为 $H$，`normalizerQuotientDeckEquiv` 由满射和核得到群同构 $N(H)/H$。 [命题与证明](../../../books/algebraic-topology/03_covering_spaces.md#33-覆盖变换)

```sh
cd formalization
lake --no-cache build +MathLibrary.AlgebraicTopology.CoveringDeckGroup:olean
```

## 第三章路径类的提升终点与右陪集

`subgroupPathSetoid` 用教材的条件 $[\alpha*\bar\beta]\in H$ 构造同终点路径的等价关系。取实际覆盖诱导的像子群为 $H$ 时，`covering_path_endpoint_eq_iff` 将这个条件识别为两条路径从指定点起升后终点相同。`covering_path_space_equiv` 将各终点的路径商合在一起，得到与覆盖空间点集的双射，并核验投影为路径终点。 [提升终点双射原文](../../../books/algebraic-topology/03_covering_spaces.md#32-从子群构造覆盖) [稳定锚稿](../../source-anchors/book-algebraic-topology/15-covering-path-endpoints-cosets.md)

当路径的终点是基点时，`subgroup_path_quotient_right_coset_equiv` 将路径商识别为右陪集的集合。`covering_fibre_right_coset_monodromy` 证明纤维点 $Hg$ 沿环路类 $\ell$ 提升后标记为 $Hg\ell$，使用教材先走左边路径的乘法。 [右陪集作用原文](../../../books/algebraic-topology/03_covering_spaces.md#34-圆与环面的覆盖)

```sh
cd formalization
lake --no-cache build +MathLibrary.AlgebraicTopology.CoveringPathQuotient:olean
```

## 第四章引理 4.2 与练习 4.1

`DiskCylinderRetraction.lowerBoundary` 是欧氏闭单位圆盘乘区间的底面与球面侧面的并。`rayScale` 用 $1/\max((2-t)/2,\|x\|)$ 表示教材的伸长倍率。分母至少为 $1/2$，因此该公式在中心射线上也连续。`rayScale_eq_min` 和 `rayScale_near_center` 核验了它与原公式的一致性。`retraction_comp_inclusion` 给出回缩等式，`deformation` 还核验整个同伦固定底面与侧面。 [引理与证明](../../../books/algebraic-topology/04_cw_complexes_and_cofibrations.md#42-圆盘上的同伦延拓) [稳定锚稿](../../source-anchors/book-algebraic-topology/16-disk-cylinder-retraction.md)

在一维，闭单位圆盘识别为 $[-1,1]$。两个指定点的倍率分别为 $2$ 和 $4/3$，像分别为 $(0,0)$ 和 $(1,2/3)$。`real_retraction_contacts` 核验接触底面与侧面的两个阈值，`real_retraction_hits_corner_iff` 核验等号意味着同时接触。 [原题](../../../books/algebraic-topology/04_cw_complexes_and_cofibrations.md#练习) [配对题解](../../../books/algebraic-topology/SOLUTIONS.md#第四章)

```sh
cd formalization
lake --no-cache build +MathLibrary.AlgebraicTopology.DiskCylinderRetraction:olean
```

## 第四章圆盘附着与练习 4.2

`DiskCellAttachment.Attachment` 取底空间与一族闭单位圆盘的不交并，再对边界点及其附着像生成的等价关系取商。特征映射满足边界识别条件。旧空间的包含是闭嵌入，每个特征映射限制在圆盘内部给出到开放胞腔的同胚。零维圆盘为单点，边界为空。 [圆盘附着原文](../../../books/algebraic-topology/04_cw_complexes_and_cofibrations.md#41-逐层附着圆盘) [稳定锚稿](../../source-anchors/book-algebraic-topology/17-disk-attachments-boundary-quotient.md)

`DiskBoundarySphere.radialHomeomorph` 核验配答中 $u=x/(1-\|x\|)$ 及其逆，也证明半径趋于 $1$ 时 $\|u\|$ 趋于无穷。设 $r=\|x\|$、$s=1-r$，清除立体投影中的分母得到整个闭圆盘上的公式 $(2sx,r^2-s^2)/(r^2+s^2)$。它连续，且在所有边界点取北极。`diskBoundarySphere` 对 $n\ge1$ 给出实际边界商到 $\mathbb R^{n+1}$ 单位球面的同胚，证明使用连续双射、商空间的紧性和球面的 Hausdorff 性。 [原题](../../../books/algebraic-topology/04_cw_complexes_and_cofibrations.md#练习) [配对题解](../../../books/algebraic-topology/SOLUTIONS.md#第四章)

```sh
cd formalization
lake --no-cache build +MathLibrary.AlgebraicTopology.DiskBoundarySphere:olean
```

## 第四章命题 4.3 与同伦延拓性质

`HasHomotopyExtension` 对任意拓扑目标量化，要求延拓在时间零处等于给定映射，并在整个子空间柱体上等于给定同伦。`extend_cell` 保留零维胞腔上的常值同伦。对其余胞腔，先粘贴底面与侧面的相容数据，再复合引理 4.2 的回缩。 [定义与命题](../../../books/algebraic-topology/04_cw_complexes_and_cofibrations.md#42-圆盘上的同伦延拓) [稳定锚稿](../../source-anchors/book-algebraic-topology/18-cw-homotopy-extension.md)

`extend_cw_subcomplex` 逐层在 $A\cup X^n$ 上延拓。弱拓扑给出特征圆盘不交并到复形的商映射，乘 $I$ 后仍为商映射，因此各圆盘上的连续性给出全空间上的连续性。`subcomplex_hasHomotopyExtension` 和 `skeleton_hasHomotopyExtension` 分别给出子复形包含和骨架包含的结论。特征映射采用 Mathlib 的 CW 结构，其有限维特征圆盘使用最大范数的单位闭球。 [原文证明](../../../books/algebraic-topology/04_cw_complexes_and_cofibrations.md#42-圆盘上的同伦延拓)

```sh
cd formalization
lake --no-cache build +MathLibrary.AlgebraicTopology.CWHomotopyExtension:olean
```

## 第四章胞腔并与紧子集

`subcomplexOfCellUnion` 将包含每个所选闭胞腔的开胞腔并构造成子复形。`cellUnion_isClosed_iff` 证明可以只在所选特征圆盘上检查闭性，`union_subcomplexes` 证明任意族子复形的并仍为子复形。 [原文第 4.1 节](../../../books/algebraic-topology/04_cw_complexes_and_cofibrations.md#41-逐层附着圆盘) [稳定锚稿](../../source-anchors/book-algebraic-topology/19-finite-cw-subcomplex.md)

`finite_cellsMeeting_of_isCompact` 从紧子集遇到的每个开胞腔中各选一点，证明这些点构成紧的离散子空间。`finite_closed_cell_family` 按维数递降补足边界。`compact_subset_finite_subcomplex` 将这些有限胞腔族合并，得到包含原紧子集的有限 CW 子复形。 [原文第 4.1 节](../../../books/algebraic-topology/04_cw_complexes_and_cofibrations.md#41-逐层附着圆盘)

```sh
cd formalization
lake --no-cache build +MathLibrary.AlgebraicTopology.FiniteCWSubcomplex:olean
```

## 第四章定理 4.4 与相对胞腔逼近

`IsCellular` 要求连续映射把每个骨架送入同维骨架。`cellular_approximation` 假设原映射在子复形 $A$ 上满足该条件，构造全程固定 $A$ 的同伦，其末端映射在整个 $X$ 上胞腔。 [原文第 4.3 节](../../../books/algebraic-topology/04_cw_complexes_and_cofibrations.md#43-胞腔映射与逼近) [稳定锚稿](../../source-anchors/book-algebraic-topology/20-cellular-approximation-radial-push.md)

`avoid_point_in_open_cell` 用 Tietze 延拓、光滑逼近和低维光滑像的稠密补集选择避开的内点，并沿用教材半径 $1/4$ 与 $1/2$ 之间的截断同伦。`PuncturedDiskDeformation.radialRoot` 验证射线正根公式，`push_off_open_cell` 通过限制后的商映射把径向同伦下降到复形。`removeHighestCell` 将余下的胞腔组成子复形，并保留所有较低骨架。`compact_source_into_skeleton` 把紧像纳入实际有限子复形，再按其胞腔总数严格下降作归纳。 [避点、径向推出和有限降维](../../source-anchors/book-algebraic-topology/20-cellular-approximation-radial-push.md)

`extend_stage_cell_homotopies` 粘贴各个新胞腔的相对同伦，并用命题 4.3 延拓到 $X$。`glue_on_skeleta` 核验每个二进时间区间上的重参数化公式。任一特征圆盘上的限制在相应层结束后恒定，乘区间的商表示给出时间 $1$ 处的连续性。 [逐层逼近及拼接](../../source-anchors/book-algebraic-topology/20-cellular-approximation-radial-push.md)

```sh
cd formalization
lake --no-cache build +MathLibrary.AlgebraicTopology.CellularApproximationTheorem:olean
```

## 第四章球面的保基点可缩性

`sphereCW` 在实际的欧氏单位球面上构造一个顶点和一个最高维胞腔。特征圆盘沿用练习 4.2 的立体投影公式，整个边界送到北极，内部同胚到去北极的球面。`skeleton_eq_pole` 核验低维骨架只有这个顶点。 [章节原文](../../../books/algebraic-topology/04_cw_complexes_and_cofibrations.md#43-胞腔映射与逼近) [练习 4.2 配答](../../../books/algebraic-topology/SOLUTIONS.md#第四章) [稳定锚稿](../../source-anchors/book-algebraic-topology/21-sphere-cellular-connectivity.md)

`based_nullhomotopic` 对 $1\le n<k$ 使用定理 4.4 保持北极并胞腔化给定映射。末端映射的像落在 $S^k$ 的 $n$ 骨架，因此为常值。`based_nullhomotopic_at` 用欧氏反射搬运此同伦，得到任意指定基点处的保基点零同伦。

```sh
cd formalization
lake --no-cache build +MathLibrary.AlgebraicTopology.SphereCellularConnectivity:olean
```

## 第五章命题 5.1 与命题 5.2

命题 5.1 直接采用 Mathlib 的交错面微分。`AlternatingFaceMapComplex.d_squared` 给出边界平方为零，`HomologicalComplex.Hom.comm` 给出链映射与微分交换，`Functor.map_comp` 给出复合律。奇异单纯形在连续映射下的像由 `TopCat.toSSet` 的后复合给出。 [正文](../../../books/algebraic-topology/05_singular_homology.md#51-单纯形链与边界) [稳定锚稿](../../source-anchors/book-algebraic-topology/24-singular-boundary-zeroth-homology.md)

命题 5.2 中，`pathBoundary` 核验奇异路径的边界是终点减起点。给每个零单纯形标记其道路连通分支后，每条边的端点标签相同，分支系数和便下降到 $H_0$。反向用每个分支内的点类得到逆映射，路径边界保证选择无关。`zeroHomologyEquiv` 得到以分支为指标的有限支撑整数函数，`zeroHomologyEquiv_point` 核验每个点对应其分支的单位向量。 [正文](../../../books/algebraic-topology/05_singular_homology.md#52-零次同调)

```sh
cd formalization
lake --no-cache build +MathLibrary.AlgebraicTopology.SingularZeroHomology:olean
```

## 第五章练习 5.1

`constantSimplex` 将以 $x$ 为值的连续映射放入 Mathlib 的奇异单纯形集。`constantChain` 取对应自由整数链的系数一。常值三角形限制到任一面都给同一常值边，因此 `constantTriangle_boundary` 在实际奇异链复形中验证 $\partial\sigma=c_x-c_x+c_x=c_x$。`constantEdgeClass_eq_zero` 将该闭链送入奇异 $H_1$，由它是边界得出零类。 [原题](../../../books/algebraic-topology/05_singular_homology.md#练习) [配对题解](../../../books/algebraic-topology/SOLUTIONS.md#第五章) [稳定锚稿](../../source-anchors/book-algebraic-topology/22-singular-constant-edge.md)

```sh
cd formalization
lake --no-cache build +MathLibrary.AlgebraicTopology.SingularConstantEdge:olean
```

## 第五章练习 5.2

`TwoIntervals` 是两个闭单位区间的拓扑不交并。`joined_iff_componentLabel` 识别两个道路连通分支，`simplex_componentLabel` 核验每张奇异单纯形的像落在一个分支。分别把两个区间缩到端点后，Mathlib 的同伦不变性和离散空间计算给出 `firstHomology_isZero` 及零次同调的两个整数坐标。 [原题](../../../books/algebraic-topology/05_singular_homology.md#练习) [配对题解](../../../books/algebraic-topology/SOLUTIONS.md#第五章) [稳定锚稿](../../source-anchors/book-algebraic-topology/23-two-intervals-homology.md)

`zeroHomologyEquiv_point` 将每个点类送到所属分支的单位向量。增广是两坐标之和，`reducedZeroHomologyEquiv` 用 $a\mapsto(a,-a)$ 识别其核与 $\mathbb Z$。`reducedZeroHomologyEquiv_one` 核验任意左区间点 $x$ 与右区间点 $y$ 的差 $[x]-[y]$ 对应于 $1$。

```sh
cd formalization
lake --no-cache build +MathLibrary.AlgebraicTopology.TwoIntervalsHomology:olean
```

## 第五章定理 5.3

`prismSimplex` 把教材的仿射棱柱参数化表示为标准单纯形的空间退化映射与时间坐标。`prismSimplex_vertex` 核验第 $i$ 个空间顶点出现两次，时间在这两份之间从 $0$ 切换到 $1$。`prismSummand_eval` 将 Mathlib 的单纯同伦逐点识别为该参数化后复合给定同伦。 [正文](../../../books/algebraic-topology/05_singular_homology.md#53-棱柱把同伦变成链等式) [稳定锚稿](../../source-anchors/book-algebraic-topology/25-singular-prism-identity.md)

`prismOperator_on_simplex` 核验每张单纯形上的带符号棱柱和。`prismIdentity_succ` 和 `prismIdentity_zero` 使用教材的 $g_\#-f_\#$ 符号，零次等式只含 $\partial P_0$。同伦诱导相同奇异同调同态的结论复用 Mathlib 的 `TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor`。

```sh
cd formalization
lake --no-cache build +MathLibrary.AlgebraicTopology.SingularPrism:olean
```

## 第五章单点、可缩空间与穿孔平面

`pointSimplex_unique` 核验每阶奇异单纯形的唯一性。`pointChainIso` 将单点的实际奇异链复形同构到每阶都是 $\mathbb Z$ 的链复形，`pointModel_differential` 计算正偶数阶的微分为恒等、奇数阶的微分为零。`pointZeroHomology` 与 `pointPositiveHomology` 给出同调计算。`homologyIsoOfEquivalence` 使用棱柱同伦不变性传递此计算，得到可缩空间的 $H_0\cong\mathbb Z$ 和 $H_n=0$（$n>0$）。 [章节原文](../../../books/algebraic-topology/05_singular_homology.md#53-棱柱把同伦变成链等式) [稳定锚稿](../../source-anchors/book-algebraic-topology/26-singular-homology-examples.md)

`circleProjection` 使用径向投影 $x\mapsto x/\lVert x\rVert$。`circleDeformation` 对 $t\in[0,1]$ 使用正系数 $1-t+t/\lVert x\rVert$，沿途避开原点并固定单位圆。`planeCircleHomologyIso` 给出两空间每一阶的整数奇异同调同构。

```sh
cd formalization
lake --no-cache build +MathLibrary.AlgebraicTopology.SingularHomologyExamples:olean
```

## 第六章相对奇异链与命题 6.1

`simplex_from_subspace_iff` 核验子空间的奇异单纯形恰好对应像落在子空间内的单纯形。`subspaceChains_mono` 证明包含诱导链复形的单态，`degreeQuotient` 和 `projection_degreeQuotient` 将逐次余核辨认为教材的整数链群商及商映射。`relativeCycle_iff` 在正次核验相对闭链的边界判据，`map` 将保持子空间的连续映射下降为相对链映射。 [正文](../../../books/algebraic-topology/06_relative_homology_and_excision.md#61-相对链与连接同态) [稳定锚稿](../../source-anchors/book-algebraic-topology/27-relative-singular-chains.md)

`pairSequence_shortExact` 验证子空间的链复形、整体链复形及相对链复形构成短正合列。命题 6.1 直接采用 Mathlib 的 `ShortComplex.ShortExact.δ` 和 `δ_apply`。后一条对教材的提升 $b$ 与满足 $i(a)=db$ 的 $a$ 给出 $\delta[z]=[a]$。`homology_exact₁`、`homology_exact₂`、`homology_exact₃` 检查三类相邻位置的正合性，`HomologicalComplex.HomologySequence.δ_naturality` 给出短正合列之间的自然性。

```sh
cd formalization
lake --no-cache build +MathLibrary.AlgebraicTopology.RelativeSingularChains:olean
```

各节的单目标构建完成后，在 `formalization/` 复核本册索引。

```sh
python3 verify_sources.py --index MathLibrary/AlgebraicTopology/SOURCE_INDEX.jsonl
```
