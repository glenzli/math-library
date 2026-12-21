# Math Library 五本数学基础教材写作方案

这五本书各自建立一门学科的主干，也给《范畴论》和《凝聚数学讲义》提供可回查的先修。点集拓扑与抽象代数从本科入门写起。同调代数构造有界导出函子和普通模的无界半自由替代，层论从茎与层化推进到站点比较和空间值下降。代数拓扑从基本群和奇异同调写到稳定同伦的入口。以下章目对应已写的 71 章，深度说明列出各册承担的证明和留给后续教材的理论。

## 数学教材的闭包目标

系列的长期目标是逐本完成当前数学教材的内容闭包。Math Library 的五本基础教材与两本已有教材构成这轮依赖审查的起点。随机鹦鹉的相关书稿提供已定位的证明、例子和专题来源，在对应教材中核对实际使用范围。

各册按自身的学科主线扩写，并写清开读需要的通用基础。正文实际使用的构造、关键证明和算例应在本书内连成可独立追读的论证。相同结果如果在两册各有用处，可以分别证明，并按各自的问题选择记号和例子。跨书链接用于并读和查考，采用深层输入的正文直接给出所用版本、假设与用途。

审读每个核心结论时，沿正文的前提追到本书证明或明确列出的理论输入。本书声明的前置理论可引用其他书中可定位的证明。跨书采用结论时核对对象、系数、方差、大小条件和假设强度，尤其留意短正合、有限覆盖、查验茎与无界复形适用的范围。待用的结论先记录其调用位置。机械检查核对阅读入口、公式、编号和题解链接，内容审读核对证明、例子和适用条件。两者的记录沿用各书的审查文件。 [Math Library 严格性标准](OET_RIGOR_STANDARD.md) · [《范畴论》终稿验收](category-theory/G_final_textbookization_audit.md)

| 教材 | 当前正文与依赖入口 | 接下来要接上的理论 |
| --- | --- | --- |
| [点集拓扑](point-set-topology/README.md) | 度量、积与商、紧 Hausdorff 商映射、profinite 重建、Stone 对偶和 Gleason 投射覆盖均有正文证明 | 逐项核对凝聚站点的大小条件、有限覆盖与测试对象之间的转接 |
| [抽象代数](abstract-algebra/README.md) | 群、环、域、模，覆盖 Galois、Smith 标准形、张量、局部化、完备化与有限群表示 | 将普通模的换底、平坦性和完备化条件接到后续教材相应用法 |
| [同调代数](homological-algebra/README.md) | 从蛇引理、链同伦、分解写到 Ext、Tor、谱序列、导出范畴、导出张量和逆极限 | 核对换到凝聚范畴的投射、平坦与无界替代假设 |
| [层论与层上同调](sheaf-theory/README.md) | 从粘合、茎和层化写到导出推前、Čech 比较、仿射无环性、射影直线、站点与下降 | 区分普通开覆盖、紧测试站点和空间值下降所用的比较定理 |
| [代数拓扑与同伦论](algebraic-topology/README.md) | 从基本群、覆盖与链级同调写到同伦纤维列、单纯模型和谱 | 将空间中的构造与《范畴论》的模型比较及凝聚谱所用的稳定记号对齐 |
| [范畴论](category-theory/README.md) | 普通范畴论提供函子、极限与伴随的语言，已有[外部定理依赖图](category-theory/THEOREM_DEPENDENCIES.md)和终稿验收入口 | 从站点、稳定范畴与导出专题中对照新书，逐项核对所引用的证明版本 |
| [凝聚数学讲义](condensed-mathematics/README.md) | 已有[卷间依赖图](condensed-mathematics/DEPENDENCY_GRAPH.md)与[外部输入定理表](condensed-mathematics/INPUT_THEOREM_REGISTER.md) | 先接卷一的紧空间与普通模分解，再核对后续各卷的分析、复几何和谱假设 |

已经可以逐项追踪以下证明。读到调用端时，先核对表内条件，再采用相应的构造。

| 调用处 | 基础证明 | 需要对齐的条件 |
| --- | --- | --- |
| [代数拓扑的参数商映射](algebraic-topology/01_homotopy_and_deformation_retracts.md#13-商拓扑中的时间参数)和[凝聚数学的有限满覆盖](condensed-mathematics/volume-1/02_compact_hausdorff_and_profinite.md) | [积与商的泛性质](point-set-topology/03_subspaces_products_and_quotients.md) · [紧 Hausdorff 商映射](point-set-topology/06_compactness.md#64-从紧空间到-hausdorff-空间的商) | 参数区间的紧邻域、紧源到 Hausdorff 目标、覆盖族合并后的满射 |
| [凝聚数学的极不连通测试空间](condensed-mathematics/volume-1/06_extremally_disconnected_spaces.md) | [有限商重建](point-set-topology/12_profinite_spaces_and_finite_quotients.md) · [Stone 对偶](point-set-topology/13_boolean_algebras_and_stone_duality.md) · [Gleason 覆盖](point-set-topology/14_extremal_disconnectedness_and_projective_covers.md) | 开闭基、投射提升的环境范畴与测试空间的大小层级 |
| [极不连通测试站点的层比较](sheaf-theory/12_descent_and_comparison.md#123-稠密全子范畴上的比较) | 层论独立构造[足以检查下降的超滤子覆盖](sheaf-theory/12_descent_and_comparison.md#124-极不连通测试对象为什么足够)，点集拓扑另外证明[不可约的 Gleason 覆盖](point-set-topology/14_extremal_disconnectedness_and_projective_covers.md#143-正则开集与-gleason-覆盖) | 两种超滤子空间均取在同一宇宙，层比较使用连续满射，覆盖的唯一性使用不可约性与投射性 |
| [凝聚阿贝尔群的正合性](condensed-mathematics/volume-1/08_exactness_and_first_ext.md) | [局部提升、分割覆盖与极不连通取值的正合性](sheaf-theory/12_descent_and_comparison.md#124-极不连通测试对象为什么足够) | 先算层余核与像，再用有限联合满射及其在极不连通值域上的截面 |
| [凝聚数学的 Ext](condensed-mathematics/volume-1/08_exactness_and_first_ext.md)与[派生张量](condensed-mathematics/volume-1/11_derived_tensor_and_tor.md) | [模的呈示](abstract-algebra/09_modules_and_presentations.md) · [张量–Hom](abstract-algebra/11_hom_and_tensor_products.md) · [导出张量与导出 Hom](homological-algebra/11_derived_tensor_and_derived_hom.md) | 凝聚模的投射或平坦对象、系数环、复形的次数和有界性 |
| [模的无界导出 Hom](homological-algebra/13_unbounded_resolutions_and_derived_inverse_limits.md#131-无界替代所保证的性质) | 按层加入循环、提升元和关系，构造 K-投射且 K-平坦的源替代，再与 K-内射目标比较 | 源端构造用于普通环上的模。换到一般阿贝尔范畴时核对 K-内射存在性的假设 |
| [层论的覆盖比较](sheaf-theory/08_cech_complexes_and_comparison.md)和[凝聚数学的射影直线例题](condensed-mathematics/volume-3/H_p1_line_bundle_cech_calculation.md) | [局部化](abstract-algebra/13_localization_and_base_change.md) · [有限投射模与局部基](abstract-algebra/14_noetherian_rings_and_completion.md#142-nakayama-引理) · [射影直线的两图计算](sheaf-theory/10_affines_and_projective_line.md) | 基本开交叠的无环性、线丛的转移函数约定、代数与解析的比较定理 |
| [Leray 谱序列](sheaf-theory/09_derived_pushforward_and_leray.md#92-两种过滤的总复形) | [滤过复形的翻页公式与收敛](homological-algebra/08_double_complexes_and_spectral_sequences.md#82-从滤过写出各页) | 把上链次数取负，将下降的列滤过重标为增滤过，再检查第一象限下每个总次数只有有限层 |
| [Whitehead、Hurewicz 与 Postnikov 截断](algebraic-topology/11_whitehead_hurewicz_and_postnikov.md) | [胞腔逼近](algebraic-topology/04_cw_complexes_and_cofibrations.md#43-胞腔映射与逼近) | 用相对逼近保持两端与基点线，比较同伦的定义域维数与第一个新胞腔的维数 |
| [范畴论的拟范畴](category-theory/17_simplicial_sets_and_quasicategories.md)与[谱](category-theory/20_stable_infinity_categories_and_spectra.md) | [单纯集与实现](algebraic-topology/13_simplicial_sets_and_realization.md) · [悬挂与谱](algebraic-topology/15_suspension_and_spectra.md) | 普通 nerve、空间模型和拟范畴各自的等价关系，稳定化所用的连接度与系数 |
| [高阶 topos](category-theory/21_higher_topos_theory.md)与[超完备凝聚谱](condensed-mathematics/volume-4/08_catalogue_and_open_problems.md) | [Čech 下降、逐级匹配与有限超覆盖算例](sheaf-theory/13_geometric_morphisms_and_space_valued_descent.md#134-空间值截面的下降条件) | 每一级的局部填充、离散取值的等化子、空间与谱取值的余单纯极限 |

## 读者起点与书间依赖

| 教材 | 开始前应当会做什么 | 学完后进入哪里 |
| --- | --- | --- |
| 点集拓扑 | 用集合与函数写证明，会操作实数中的区间和极限。集合、关系、选择原则需要用到的部分在书内交代 | 凝聚数学卷一的紧测试空间，层论与代数拓扑的空间构造 |
| 抽象代数 | 操作整数、多项式和有限维向量空间，会证明一个映射良定义 | 模、张量、正合列与分解，同调代数、群表示和几何中的局部化 |
| 同调代数 | 操作模、模同态、核、余核与张量积，会读交换图。《范畴论》第 1–4 章可作为范畴语言的入口 | 凝聚数学卷一的 Ext 与 Tor、卷二的导出张量，层论的导出全局截面 |
| 层论与层上同调 | 写出子空间和商拓扑，操作阿贝尔群与模。进入上同调部分时会使用分解、长正合列和导出函子 | 《范畴论》的站点、高阶 topos 与下降，《凝聚数学讲义》的层条件和几何章节 |
| 代数拓扑与同伦论 | 操作积和商空间、群和阿贝尔群。进入计算部分时会使用链复形和基本同调代数 | 《范畴论》第 17–20 章与稳定专题，《凝聚数学讲义》卷四的凝聚谱 |

点集拓扑和抽象代数可同时起稿。同调代数接在模论之后。层论前半可在点集拓扑之后起稿，等导出函子的约定确定再写上同调。代数拓扑从群与拓扑空间起步，导出计算随同调代数推进。最后用普通拓扑空间上的同伦、单纯集和谱模型对接《范畴论》的抽象语言，读者可以先从具体例子进入。两本现有书的目标章节用来核对先修需求。 [《范畴论》课程读法](category-theory/README.md#课程读法) · [《凝聚数学讲义》先修与课程顺序](condensed-mathematics/README.md#先修与课程顺序)

集合与函数、等价关系与商、积与偏序、量词、归纳和存在唯一性证明，可用随机鹦鹉的集合与逻辑附录复习。首次用到集合大小时沿用《范畴论》的宇宙约定。左模、右模和交换环的口径在张量公式附近声明。链复形的微分降次数，上链复形的微分升次数。 [《范畴论》附录 A](category-theory/A_universes_and_size.md) · [随机鹦鹉《计算理论、类型论与程序语义》附录 A](https://github.com/glenzli/stochastic-parrot-lectures/blob/5db855746aa930cc445d0af84906a403d64dccff/books/computation-types-semantics/A_set_logic_and_order_prerequisites.md)

正文由具体构造进入定义，核心定理给完整证明。每章安排能实际使用定义的例题，习题包含计算、证明与反例，题解给出关键推导。定理索引记录证明位置。引用深层结果时，逐项写清使用的版本、假设、来源和后续用途。 [Math Library 严格性标准](OET_RIGOR_STANDARD.md) · [教材叙事标准](TEXTBOOK_NARRATIVE_STANDARD.md) · [随机鹦鹉《如何写一本可收口的严格教材》第 2 章](https://github.com/glenzli/stochastic-parrot-lectures/blob/5db855746aa930cc445d0af84906a403d64dccff/books/textbook-writing-methodology/02_reader_model_and_prerequisite_contract.md)

## 一　点集拓扑

**深度**　写成一门完整的本科点集拓扑课，再用最后三章建立紧 Hausdorff 空间、profinite 空间与极不连通空间之间的关系。收敛列空间、Cantor 空间和圆在全书反复出现。读者先计算开集和连续映射，再由这些例子走到商、逆极限与投射性。

| 章 | 内容 |
| --- | --- |
| 1. 度量与收敛 | 开球、闭包、连续与一致连续。用区间和收敛列检验定义 |
| 2. 拓扑空间 | 基、子基、开闭集、邻域、连续映射和同胚。比较离散拓扑、积坐标上的拓扑与度量拓扑 |
| 3. 子空间、积与商 | 子空间、任意积、余积、商和粘合。用区间端点粘合得到圆，用纤维积比较映射 |
| 4. 网、滤子与选择 | 用网刻画闭包与连续。由网与滤子比较收敛，交代超滤子延拓所用的选择原则 |
| 5. 分离性与可数性 | Hausdorff、正则、正规空间，第一和第二可数，以及 Lindelöf 性。用具体反例辨别这些条件 |
| 6. 紧致性 | 证明开覆盖、有限交性质与超滤子收敛的判据。考察紧集的像和闭子空间，证明紧 Hausdorff 空间的分离性质和紧空间到 Hausdorff 空间的连续满射的商映射性质 |
| 7. 乘积与 Tychonoff 定理 | 给出一个完整的超滤子证明。比较积拓扑与盒拓扑，证明适当假设下逆极限非空 |
| 8. 连通、道路连通与局部性质 | 连通分支、道路分支和局部连通性。安排闭包、积、商上的正面定理及反例 |
| 9. 局部紧与紧化 | 局部紧 Hausdorff 空间、单点紧化、真映射。比较不同紧化怎样改变边界 |
| 10. 连续实值函数 | 完整证明正规 $T_1$ 空间的 Urysohn 引理与 Tietze 延拓，以及第二可数正则 $T_1$ 空间的度量化定理 |
| 11. 完备性与函数空间 | 完备化、全有界性、Baire 定理和紧开拓扑。证明紧度量空间上的 Arzelà–Ascoli 定理和局部紧 Hausdorff 参数情形的指数律 |
| 12. Profinite 空间与有限商 | 从有限离散空间的逆极限推到开闭集基，再由有限开闭分割重建空间。计算 Cantor 空间与整数余数系统的逆极限 |
| 13. Boolean 代数与 Stone 对偶 | 从开闭集代数与超滤子构造对偶，写全态射的方差、自然性和两侧重建。由离散集出发研究其 Stone–Čech 紧化 |
| 14. 极不连通与投射覆盖 | 由正则开集代数建立完全性与提升的联系。证明紧 Hausdorff 范畴中的投射性刻画，以及投射覆盖的存在性与唯一性 |

**结课算例**　从有限开闭分割重建 Cantor 空间，再把它映到闭区间。证明这张连续满射给出商拓扑，并写出在纤维积上检查连续函数能否下降的条件。用可数收敛列练习序列连续性，再算不可数个二点空间的积中，有限支撑点集的闭包和序列极限各是什么。这些例子接《凝聚数学讲义》卷一的覆盖与测试对象。

**取材**　随机鹦鹉《数学物理基础》附录 A 的第二可数与 Lindelöf 论证适合作为短例。Math Library 已有紧 Hausdorff 商映射、Stone 对偶、Gleason 覆盖的构造与提升证明，可以直接为相应章节提供证明来源。写作重心放在从开集定义到这些结果之间的推导和例题。 [随机鹦鹉《数学物理基础》附录 A](https://github.com/glenzli/stochastic-parrot-lectures/blob/5db855746aa930cc445d0af84906a403d64dccff/books/mathematical-physics-foundations/A_linear_algebra_topology_and_measure.md#拓扑和上同调) · [紧 Hausdorff 与 Profinite](condensed-mathematics/volume-1/02_compact_hausdorff_and_profinite.md) · [Stone 对偶](condensed-mathematics/volume-1/N_stone_duality_full_proof.md) · [Gleason 覆盖构造](condensed-mathematics/volume-1/J_regular_open_and_gleason_cover_details.md) · [Gleason 投射性](condensed-mathematics/volume-1/O_gleason_projectivity_modules.md)

## 二　抽象代数

**深度**　覆盖本科群、环、域与模的主干，模论写到足以做分解、换底与张量。由循环群、置换群和整数说明商结构，由矩阵说明有限表示。有限 Galois 理论是书内一条完整的路线。交换代数写到局部化、Noether 性与完备化的基本使用条件，为后续层论和几何准备例子。

| 章 | 内容 |
| --- | --- |
| 1. 群与群同态 | 整数、置换与对称，子群、生成和循环群 |
| 2. 陪集、正规子群与商 | Lagrange 定理、商群的良定义性、同构定理和直积 |
| 3. 群作用与有限群 | 轨道与稳定子、共轭、类方程和 Sylow 定理，算若干小阶群 |
| 4. 自由群与呈示 | 约化字、自由泛性质、生成元与关系、阿贝尔化和短正合列 |
| 5. 环、理想与商环 | 单位元约定、双边理想与商环。对交换环定义素理想和极大理想，证明中国剩余定理 |
| 6. 多项式与因子分解 | 欧几里得整环、主理想整环、唯一分解整环、Gauss 引理和不可约性判据 |
| 7. 域扩张与有限域 | 最小多项式、代数与超越扩张、次数塔、分裂域、有限域与 Frobenius |
| 8. 有限 Galois 理论 | 正规与可分、嵌入计数、固定域和基本对应，算两个具体扩张的 Galois 群与中间域 |
| 9. 模、子模与商模 | 左右模、同态、核与余核、积与直和，自由模、有限生成与有限表示 |
| 10. PID 上的模 | 初等行列变换、Smith 标准形、有限生成模结构定理与有限生成阿贝尔群 |
| 11. Hom 与张量积 | 从双线性映射和生成关系构造张量，证明泛性质、结合约束、张量–Hom 伴随和右正合性 |
| 12. 投射、内射与平坦 | 提升、延拓、直和项判据，比较有限自由模、投射模与平坦模。给出一个张量破坏单射的计算 |
| 13. 局部化与换底 | 分式与环/模的局部化、正合性、扩张与限制标量、素谱及其基本开集 |
| 14. Noether 环与局部代数 | 用 Nakayama 引理证明有限投射、有限呈示平坦与有限秩局部自由之间的等价。证明 Hilbert 基定理、Artin–Rees 引理与 Noether 环上有限模的理想进完备化正合性 |
| 15. 群代数与表示 | 表示作为模、张量表示、群不变量与余不变量。证明 Maschke 定理并算特征整除群阶时的例子 |

**必证与结课**　群作用的计数、Sylow、有限 Galois 对应、PID 模结构、张量的构造、局部化与有限模完备化的正合性都在书内完成。结课从一个整数矩阵给出的有限呈示算出模、Hom 与张量，再说明哪些运算保持短正合列。概形的构造在第四本按层论需要接续。

**取材**　随机鹦鹉《Operad Theory》第 6 章的模值对称序列、张量换位与余不变量适合用作群代数章的应用。群论、Galois 理论和一般模论沿基本构造写全。 [随机鹦鹉《Operad Theory》第 6 章](https://github.com/glenzli/stochastic-parrot-lectures/blob/5db855746aa930cc445d0af84906a403d64dccff/books/operad-theory/06_linear_operads_schur_functors_and_classical_examples.md)

## 三　同调代数

**深度**　写到研究生入门的完整主干。先在模范畴逐项算，再推广到具备相应假设的阿贝尔范畴。读者应能从短正合列构造连接态射，选择合适的分解来算导出函子，并在导出范畴里操作映射锥、标准截断、导出 Hom 和张量。

| 章 | 内容 |
| --- | --- |
| 1. 阿贝尔范畴与正合列 | 从模的核、余核、像和余像抽象出公理，证明蛇引理与短五引理 |
| 2. 链复形与链同伦 | 链映射、同调、同伦等价和拟同构，计算一个正合但不可缩的复形 |
| 3. 移位、映射锥与长正合列 | 把符号写进公式，构造连接态射并追踪其自然性 |
| 4. 投射与内射分解 | 模的分解存在性、比较定理、同伦唯一性与 Horseshoe 引理 |
| 5. 导出函子 | 左右导出、长正合列和消去性。说明正合函子和非正合函子的计算各从哪里开始 |
| 6. Ext 与扩张 | 用 Hom 作用在分解上计算，以维数平移处理高次 Ext。建立 Ext¹ 与短正合扩张类的对应，展示拼接如何产生 Yoneda 积 |
| 7. Tor 与平坦分解 | 从两份分解张成的双复形入手，用有限对角线的链级比较证明平衡性。用整数模与多项式商环算张量失去单射性的修正项 |
| 8. 双复形与谱序列 | 总复形和 Koszul 符号，证明有界滤过的收敛版本，再做第一象限双复形的一个完整算例 |
| 9. 同伦范畴与导出范畴 | 通过局部化构造导出范畴，在有界上方投射分解和有界下方内射分解的情形证明具体计算模型 |
| 10. 三角、截断与上同调 | 映射锥三角、标准截断与标准 t-结构，用短正合列重看长正合列 |
| 11. 导出张量与导出 Hom | 在明确的有界性和系数假设下建立构造、伴随和计算公式，算一次导出换底与一个完美复形的例子 |
| 12. 两类贯穿计算 | 在群环上用周期分解算循环群的上同调，用正则序列的 Koszul 复形算一例 Tor。写出微分并检验分解的正合性 |
| 13. 无界理论与逆极限 | 构造模复形的半自由替代并计算无界导出 Hom 与张量。讨论可数逆系统的导出逆极限和 Mittag–Leffler 条件，给出 Grothendieck 阿贝尔范畴上 K-内射替代的引用版本 |

**必证与结课**　分解的比较与独立性、连接态射、Ext 的扩张解释、Tor 的平衡性和有界导出计算都给出证明。谱序列写到读者能从滤过写出首几页和边缘映射，能说明所用收敛条件。结课先用整数乘法的两项分解计算循环模的 Ext 和 Tor，再用双数环的周期自由分解计算双向无界复形的导出 Hom。一般 Grothendieck 阿贝尔范畴上的 K-内射存在性有单列的外部输入定理。

**取材**　随机鹦鹉《Homological Mirror Symmetry》第 2 章可参考完美复形与导出范畴的接口，《Operad Theory》第 9 章可参考分次符号和 bar 构造。Math Library 已给出分解比较、Horseshoe 引理和凝聚 Ext、Tor 的工作例题。新书把所需的普通模计算写成可独立完成的一条主线。 [随机鹦鹉《Homological Mirror Symmetry》第 2 章](https://github.com/glenzli/stochastic-parrot-lectures/blob/5db855746aa930cc445d0af84906a403d64dccff/books/homological-mirror-symmetry/02_derived_categories_and_b_side_enhancements.md) · [随机鹦鹉《Operad Theory》第 9 章](https://github.com/glenzli/stochastic-parrot-lectures/blob/5db855746aa930cc445d0af84906a403d64dccff/books/operad-theory/09_bar_cobar_constructions_and_twisting_morphisms.md) · [分解比较与导出函子](condensed-mathematics/volume-1/I_horseshoe_and_derived_functor_formalism.md) · [凝聚 Ext 与 Tor 的例题](condensed-mathematics/volume-1/M_worked_ext_tor_examples.md)

## 四　层论与层上同调

**深度**　由空间上的函数、局部常值数据和线丛出发，写到能在有限无环覆盖下实际计算层上同调，再推广到一般站点与下降。普通空间上的茎和开覆盖先给读者可核对的模型，到紧 Hausdorff 站点再改用联合满射覆盖。两种覆盖的匹配条件都用具体例子计算。

| 章 | 内容 |
| --- | --- |
| 1. 预层、层与粘合 | 用连续函数和局部常值函数解释限制与唯一粘合，找出常值预层失效的具体开覆盖 |
| 2. 茎、芽与层空间 | 用邻域的滤过余极限构造茎，证明空间上用茎检测层同构，比较层和 étalé 空间 |
| 3. 层化与阿贝尔群层 | 构造层化并证明泛性质。用茎解释阿贝尔群层的核、余核和正合性 |
| 4. 推前、逆像与开嵌入 | 写出 $f_*$、$f^{-1}$ 的伴随和逆像的茎公式，比较开嵌入上的限制、直接像与零延拓 |
| 5. 环层、模层和线丛 | 模层的张量与内部 Hom，环化空间上的拉回，局部自由模与转移函数 |
| 6. 全局截面与导出全局截面 | 构造空间上阿贝尔群层的内射分解，证明全局截面长正合列，解释茎上正合与全局截面不正合的关系 |
| 7. 无环分解 | 证明松弛层为全局截面无环，给出 Godement 分解的空间版本。细层用于满足相应单位分解条件的例子 |
| 8. Čech 复形与比较 | 完成有限覆盖且有限非空交上系数层无环时的比较证明，计算一个覆盖例子并检查无环假设 |
| 9. 导出推前与 Leray | 写出适用条件、谱序列的两层导出与边缘映射，用局部为有限份平凡覆盖的映射检验谱序列退化条件 |
| 10. 仿射上的模层 | 建立为计算所需的仿射概形、结构层和拟相干模，证明仿射无环性的所需版本，计算射影直线上的线丛 |
| 11. Grothendieck 站点 | 构造筛、覆盖与层化，比较拓扑空间的开集站点、仿射几何站点和紧 Hausdorff 站点 |
| 12. 层的下降与站点比较 | 从 Čech 神经解释匹配与下降，证明稠密基的比较定理。用 Cantor 与圆周覆盖区分局部提升与取值满射，证明极不连通取值检验正合性 |
| 13. 从层到 topos | 由具体站点解释几何态射与基变换。从线丛粘合进入空间值 Čech 下降，逐级写出有限超覆盖的匹配对象 |

**必证与结课**　层化的泛性质、空间上的茎判据、正合性、内射与无环分解，以及选定版本的 Čech 比较要让读者能够复查完整证明。结课用两个标准仿射开集和转移函数，算出 $\mathbb P^1_k$ 上 $\mathcal O(m)$ 的 $H^0$ 与 $H^1$，再回到紧 Hausdorff 站点逐项写出一个覆盖的匹配条件。高阶 topos 的一般定理接《范畴论》第 21 章。Dolbeault、Serre 对偶与 GAGA 是应用入口，由《凝聚数学讲义》卷三继续。

**取材**　随机鹦鹉《Prismatic / p-adic Hodge Theory》的站点、导出全局截面和 Čech 条件可以用来检查接口。《Motivic Homotopy and Six Functors》的 Nisnevich 方块适合做后段站点例题。紧 Hausdorff 覆盖、普通站点层化与射影直线的算例可沿用 Math Library 已有证明和计算。 [随机鹦鹉《Prismatic / p-adic Hodge Theory》附录 G](https://github.com/glenzli/stochastic-parrot-lectures/blob/5db855746aa930cc445d0af84906a403d64dccff/books/prismatic-p-adic-hodge-theory/G_formal_schemes_sites_and_derived_global_sections.md) · [随机鹦鹉《Motivic Homotopy and Six Functors》附录 B](https://github.com/glenzli/stochastic-parrot-lectures/blob/5db855746aa930cc445d0af84906a403d64dccff/books/motivic-homotopy-six-functors/B_grothendieck_topologies_nisnevich_squares_and_cd_structures.md) · [《范畴论》第 14 章](category-theory/14_sites_sheaves_and_topoi.md) · [凝聚数学中的射影直线算例](condensed-mathematics/volume-3/H_p1_line_bundle_cech_calculation.md)

## 五　代数拓扑与同伦论

**深度**　经典代数拓扑写到能独立计算基本群、同调、上同调环并使用对偶。进阶部分从高阶同伦群和纤维列写到单纯集、稳定化与基本谱。圆、球面、环面、射影空间和 Hopf 纤维化反复用于具体计算。

| 章 | 内容 |
| --- | --- |
| 1. 同伦与变形收缩 | 同伦等价、映射柱和映射锥，从区间、圆和粘合空间操作定义 |
| 2. 基本群与 van Kampen 定理 | 路径同伦、基点、拼接和自由积。用基本群胚处理圆的两段弧覆盖，继续计算有限图的基本群 |
| 3. 覆盖空间 | 路径与同伦提升、甲板变换。对道路连通、局部道路连通且半局部单连通的空间给出覆盖分类，算圆与环面的具体覆盖 |
| 4. CW 复形与余纤维化 | 附着胞腔、骨架与同伦延拓，证明相对胞腔逼近并用于低维球面映射 |
| 5. 奇异同调 | 定义边界并证边界平方为零，构造棱柱算子，证明同伦不变性 |
| 6. 相对同调与切除 | 相对长正合列、重心细分、切除与 Mayer–Vietoris 序列，给出自然性与连接映射 |
| 7. 胞腔同调 | 从骨架过滤得到胞腔复形，计算球面、环面和实射影空间的边界 |
| 8. 上同调、系数与乘积 | 整系数泛系数短正合列与主理想整环上的 Künneth 定理，构造杯积并证明分次交换性和自然性，算环面的整系数上同调环 |
| 9. 流形定向与对偶 | 基本类、帽积与 Poincaré 对偶。证明有限三角剖分的闭定向 PL 流形版本，给出一般流形版本的使用入口 |
| 10. 高阶同伦群与纤维列 | 相对同伦群、纤维化与长正合列，以 Hopf 纤维化求一个高阶同伦群 |
| 11. Whitehead、Hurewicz 与 Postnikov 塔 | 证明 CW 版本的 Whitehead 定理和单连通首个非零次数的 Hurewicz 定理，以简单空间解释 Postnikov 分解 |
| 12. 纤维化的同调计算 | Serre 谱序列选一个易核对的版本，讲清基空间与纤维、局部系数和收敛，做一个完整计算 |
| 13. 单纯集与几何实现 | 单纯对象、几何实现与奇异复形、普通范畴的 nerve、Kan 填角和同伦类型 |
| 14. 同伦极限和余极限 | 用路径空间计算同伦拉回，用映射柱计算同伦推出，说明模型范畴与 ∞-范畴如何组织这些替换 |
| 15. 悬挂、稳定化与谱 | 用 Freudenthal 的精确版本解释稳定区间，引入悬挂谱和 Ω-谱，计算球谱、整数 Eilenberg–Mac Lane 谱与 Moore 谱的基本例子 |
| 16. 广义同调的第一轮计算 | 从有限胞腔过滤得到 Atiyah–Hirzebruch 谱序列。计算复射影平面的非零 $d_2$、实射影平面的 Moore 系数非分裂扩张 |

**必证与结课**　覆盖的提升、van Kampen、奇异同调的同伦不变性、切除、胞腔同调、纤维列的长正合列以及第 11 章选定的两个定理版本安排完整证明。Serre 谱序列的一般构造、Kan–Quillen 模型结构定理、Freudenthal 可使用精确引用，正文承担适用条件与具体演算。结课从基本群和杯积算出环面的不同信息，从 Hopf 纤维化计算同伦群，再由整数倍球谱映射的余纤维计算 Moore 谱的零次同伦群与整系数同调。色层、动机和高阶 operad 通过后续阅读接入。

**取材**　随机鹦鹉《同伦类型论与单值基础》里圆的计算采用类型论的 encode–decode，适合与本书的经典覆盖空间证明并读。《Motivic Homotopy and Six Functors》的带点稳定化和《Chromatic Homotopy Theory》的稳定谱章节提供后段衔接。经典拓扑证明从空间和链级构造展开。 [随机鹦鹉《同伦类型论与单值基础》第 11 章](https://github.com/glenzli/stochastic-parrot-lectures/blob/5db855746aa930cc445d0af84906a403d64dccff/books/homotopy-type-theory/11_fundamental_group_and_coverings.md) · [随机鹦鹉《Motivic Homotopy and Six Functors》附录 C](https://github.com/glenzli/stochastic-parrot-lectures/blob/5db855746aa930cc445d0af84906a403d64dccff/books/motivic-homotopy-six-functors/C_pointed_stabilization_and_symmetric_monoidal_spectra.md) · [随机鹦鹉《Chromatic Homotopy Theory》第 1 章](https://github.com/glenzli/stochastic-parrot-lectures/blob/5db855746aa930cc445d0af84906a403d64dccff/books/chromatic-homotopy-theory/01_stable_spectra_localization_and_bousfield_classes.md) · [《范畴论》第 20 章](category-theory/20_stable_infinity_categories_and_spectra.md)

## 跨书算例

| 算例 | 可以沿正文逐步核对的内容 |
| --- | --- |
| Cantor 空间覆盖闭区间 | [两条二进展开何时同像](point-set-topology/12_profinite_spaces_and_finite_quotients.md#123-cantor-空间的两种读法) · [等化子如何识别可下降的函数](sheaf-theory/12_descent_and_comparison.md#122-紧-hausdorff-满覆盖上的连续映射) · [profinite 满射的截面反例及极不连通条件](point-set-topology/14_extremal_disconnectedness_and_projective_covers.md#142-极不连通与投射性) |
| 同一个整数矩阵的普通与凝聚计算 | [保存 Smith 换基和余核生成元](abstract-algebra/10_pid_modules_and_smith_normal_form.md#103-结构定理和计算) · [算 Tor、Ext 与连接态射并转入离散凝聚群](homological-algebra/07_tor_and_flat_resolutions.md#75-同一份整数呈示的-tor-与-ext) · [离散源的比较假设](condensed-mathematics/volume-1/08_exactness_and_first_ext.md#85-与普通阿贝尔群的差异) |
| 射影直线的线丛 | [用基本开交叠证明无环覆盖](sheaf-theory/10_affines_and_projective_line.md#104-仿射无环性) · [用 Laurent 系数计算上同调和配对](sheaf-theory/10_affines_and_projective_line.md#105-用两张仿射图计算线丛) · [凝聚数学中的对偶算例](condensed-mathematics/volume-3/H_p1_line_bundle_cech_calculation.md) |
| 悬挂、球面度数与谱 | [用 Mayer–Vietoris 证明悬挂保持度数](algebraic-topology/06_relative_homology_and_excision.md#64-悬挂同构与映射的度数) · [结合 Freudenthal 辨认球面自映射](algebraic-topology/11_whitehead_hurewicz_and_postnikov.md#112-第一非零次数的-hurewicz-同态) · [用整数倍映射的余纤维计算 Moore 谱](algebraic-topology/15_suspension_and_spectra.md#153-余纤维和-moore-谱) |
| 高斯整数在 $5$ 上的两个处 | [中国剩余定理](abstract-algebra/05_rings_ideals_and_quotients.md#54-中国剩余定理) · [独立计算两个素理想、逐级提升余数与迹整除](arithmetic-tensor-geometry/08_places_heights_trace.md#83-一个同时满足局部条件的乘数) · [有限处提升使用的同余条件](arithmetic-tensor-geometry/09_transfer.md#93-有限处提升与逐叶插值) |

## 章内专题

| 教材 | 正文中的证明或计算 |
| --- | --- |
| 点集拓扑 | [用序数区间](point-set-topology/06_compactness.md#65-第一个不可数序数处的收敛)和[任意积](point-set-topology/07_products_and_tychonoff.md#71-超滤子在积中的收敛)区分紧致与序列紧致。[函数空间](point-set-topology/11_completeness_and_function_spaces.md)一章证明度量值的 Arzelà–Ascoli 定理，并比较紧开和一致拓扑。 |
| 抽象代数 | [用 Artin–Rees 和理想判据检验完备环的平坦性与忠实性](abstract-algebra/14_noetherian_rings_and_completion.md#145-完备环的平坦性与忠实平坦性)。[本原元定理](abstract-algebra/08_finite_galois_theory.md#85-本原元与中间域的有限性)给出有限可分扩张为何能用单个元素呈示，也处理不可分边界。 |
| 同调代数 | [在主理想整环上由链构造 Künneth 与泛系数列](homological-algebra/07_tor_and_flat_resolutions.md)，追踪 Tor、Ext 与分裂的自然性。[循环群算例](homological-algebra/12_cyclic_groups_and_koszul_complexes.md#124-符号系数与杯积)用对角链映射计算带符号系数的杯平方。 |
| 层论与层上同调 | [算出穿孔圆盘开嵌入的导出推前茎](sheaf-theory/09_derived_pushforward_and_leray.md#94-开嵌入的边界茎与实际纤维)。[投影公式](sheaf-theory/09_derived_pushforward_and_leray.md#95-有限局部自由系数的投影公式)说明有限局部自由系数如何移入推前，借无限离散纤维核对秩的限制。 |
| 代数拓扑与同伦论 | [从平凡化推导 Serre 谱序列的第一项及局部系数微分](algebraic-topology/12_serre_spectral_sequence.md#局部平凡束的第一条微分)。[实射影平面](algebraic-topology/08_cohomology_and_products.md#86-bockstein-与实射影平面的模二杯积)的杯平方由模四提升障碍计算。一般 Serre 纤维化的相对比较按第 12.2 节注明的版本引用。 |

《算术张量几何》可另用一个固定的多项式证书代入有限处传递，把素理想幂条件、系数分母和取迹后的整除估计放进同一实例。

泛函分析、测度理论、完整代数几何与复解析几何仍是各自的后续专题。这五本书提供其中反复使用的拓扑、代数、同调、层和同伦工具，并在已有两本书需要这些专题时给出可定位的入口。
