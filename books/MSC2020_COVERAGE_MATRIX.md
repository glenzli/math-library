# 现代数学一级覆盖矩阵

核对 MSC2020 的全部 63 个一级分类。分类是写作审计坐标，教材依数学先修关系组织。2026-12-20 开始盘点，随正文验收更新。当前实际章数与审校情况见 [写作进度](MATHEMATICS_EXPANSION_PROGRESS.md)。

来源为 [MSC2020 官方入口](https://msc2020.org/) 与 [官方分类数据](https://msc2020.org/MSC_2020.csv)。以 [ICM 2026 学科分区](https://www.mathunion.org/icm/icm-2026) 辅助寻找现代方向。二级代码、首轮具体落点与接续任务见 [二级覆盖矩阵](MSC2020_LEVEL2_COVERAGE.md)。

## 既有教材清点

| 实际书根 | 已注册编号正文 | 审计起点 |
| --- | ---: | --- |
| [抽象代数](abstract-algebra/README.md) | 15 | 群、环、域、模、局部化及表示 |
| [点集拓扑](point-set-topology/README.md) | 14 | 度量、一般拓扑、紧性、Stone 对偶 |
| [代数拓扑与同伦论](algebraic-topology/README.md) | 16 | 基本群、同调、同伦、谱序列与谱 |
| [同调代数](homological-algebra/README.md) | 13 | 复形、导出函子、Ext、Tor |
| [层论与层上同调](sheaf-theory/README.md) | 13 | 层、环化空间、上同调与站点 |
| [范畴论](category-theory/README.md) | 56 | 普通、高阶、幺半与其他范畴结构 |
| [凝聚数学讲义](condensed-mathematics/README.md) | 39 | 四卷，凝聚对象、范畴分析与复几何 |
| [算术张量几何](arithmetic-tensor-geometry/README.md) | 13 | 专门的算术张量与几何比较理论 |
| 既有总计 | 179 | 计数依据为 book.json 中实际存在的非零编号正文章，含子卷 |

新章证据采用已落盘章的实际文件。旧书的标记表示目录与相关章节证据存在，整册正确性和全部子领域尚需逐章复核。新稿的验收状态以进度表为准。

## 一级分类、证据与下一项正文

批次 A 是阻塞后续的经典核心，B 是紧接核心的成熟理论，C 是依赖进阶工具的专业分册，D 是跨卷专题及历史、教育。A–D 是优先次序而非质量等级，可在先修满足的独立线并行施工。空缺表示尚无本项目中可核对的专门正文；入口表示已有局部教材证据。

| MSC | 方向 | 本轮前既有入口 | 本轮新章入口 | 下一项实质章节及先修 | 批次 |
| --- | --- | --- | --- | --- | --- |
| 00 | 数学通论与文献 | 多卷目录 | — | 写作中的定义、反例和证明阅读，基于各基础卷 | D |
| 01 | 数学史 | 待专门核查 | — | 极限与严格分析的历史演化，须核验史料 | D |
| 03 | 逻辑与基础 | 范畴论中的 [语法与逻辑范畴](category-theory/44_syntactic_categories_classifying_toposes_and_tripos.md) | [集合与关系](logic-and-set-theory/01_sets_relations_and_functions.md)、[命题真值语义](logic-and-set-theory/03_propositional_semantics.md)、[纸笔证明到 Lean](formal-mathematics/01_paper_proof_to_lean.md)、[等号与传输](formal-mathematics/06_equality_substitution_and_transport.md) | 自然演绎、模型与证明系统的可靠性；一阶语义 | A |
| 05 | 组合 | 待核查 | [计数与容斥](combinatorics-and-graph-theory/01_counting_and_inclusion_exclusion.md)、[图与树](combinatorics-and-graph-theory/02_graphs_and_trees.md)、[Hall 定理](combinatorics-and-graph-theory/05_matchings_and_hall_theorem.md)、[Mantel 与 Turán 定理](combinatorics-and-graph-theory/07_extremal_graphs_and_turan.md) | 极值组合的稳定性、反链与有限设计；计数、图论 | A |
| 06 | 序、格与序代数 | [Boolean 代数与 Stone 对偶](point-set-topology/13_boolean_algebras_and_stone_duality.md) | [偏序、链与上下界](ordered-sets-and-lattices/01_partial_orders_and_bounds.md)、[格与分配性](ordered-sets-and-lattices/02_lattices_and_distributivity.md)、[完备格与 Tarski](ordered-sets-and-lattices/03_complete_lattices_and_monotone_maps.md) | Galois 连接、闭包与连续格；格与集合 | A |
| 08 | 通用代数 | 范畴论中的[单子](category-theory/07_monads_and_algebras.md) | [运算签名和同态](universal-algebra/01_signatures_and_homomorphisms.md) | 同余与商、项代数；抽象代数 | B |
| 11 | 数论 | 算术张量几何专题 | [整除与素数](classical-number-theory/01_divisibility_and_primes.md)、[算术函数平均](classical-number-theory/03_harmonic_sums_and_arithmetic_means.md)、[互反与特征标](langlands-program/01_reciprocity_and_characters.md) | 初等经典数论的其他基本问题及代数数论先修；代数与分析 | A |
| 12 | 域与多项式 | [域扩张](abstract-algebra/07_field_extensions_and_finite_fields.md)、[有限 Galois 理论](abstract-algebra/08_finite_galois_theory.md) | [形式 Laurent 级数与赋值](langlands-program/06_valuations_and_formal_local_fields.md) | 赋值拓扑与度量完备性的证明；域扩张、实分析 | B |
| 13 | 交换代数 | [局部化](abstract-algebra/13_localization_and_base_change.md)、[Noether 环](abstract-algebra/14_noetherian_rings_and_completion.md) | [素谱](commutative-algebra-and-algebraic-geometry/02_prime_spectrum_and_basic_opens.md)、[局部化与局部环](commutative-algebra-and-algebraic-geometry/03_local_rings_and_localization.md) | 局部函数与结构层；素谱 | A |
| 14 | 代数几何 | 层论[仿射与射影直线](sheaf-theory/10_affines_and_projective_line.md)、算术张量几何 | [仿射概形态射](commutative-algebra-and-algebraic-geometry/05_morphisms_of_affine_schemes.md)、[概形粘合和射影直线](commutative-algebra-and-algebraic-geometry/06_gluing_schemes_and_projective_line.md)、[闭子概形](commutative-algebra-and-algebraic-geometry/07_closed_subschemes_and_nilpotent_structure.md) | 有限型概形、射影概形与除子；仿射概形、结构层 | B |
| 15 | 线性与矩阵 | 抽象代数模论接口 | [消元](linear-algebra/01_linear_systems_and_elimination.md)、[基与维数](linear-algebra/02_vector_spaces_and_dimension.md)、[特征值](linear-algebra/06_eigenvalues_and_invariant_subspaces.md) | 对称谱定理、奇异值分解；内积与特征空间 | A |
| 16 | 结合代数 | [模](abstract-algebra/09_modules_and_presentations.md)、[群代数](abstract-algebra/15_group_algebras_and_representations.md) | — | 有限维代数、理想结构；环和线性代数 | B |
| 17 | 非结合代数 | 待专门核查 | [李括号与矩阵李代数](lie-groups-and-algebras/01_lie_brackets_and_matrix_algebras.md) | 李代数同态和商、一般非结合代数；线性代数 | B |
| 18 | 范畴与同调 | 范畴论、同调代数、层论、凝聚数学 | — | 按二级分类审核已有证明与交叉索引，补缺题材 | B |
| 19 | K 理论 | 代数拓扑[广义同调](algebraic-topology/16_generalized_homology_and_ahss.md)为先修接口 | [交换幺半群与 Grothendieck 群](k-theory/01_commutative_monoids_and_grothendieck_groups.md) | 向量丛、射影模、拓扑 K 理论；模与拓扑 | B |
| 20 | 群 | [群与同态](abstract-algebra/01_groups_and_homomorphisms.md) 至[表示](abstract-algebra/15_group_algebras_and_representations.md) | [不变子空间](langlands-program/03_finite_representations_and_invariant_subspaces.md)、[Schur 引理及特征标](langlands-program/04_schur_lemma_and_characters.md) | 有限阿贝尔群角色和无限群实例；群作用与线代 | B |
| 22 | 拓扑群与李群 | 点集拓扑[profinite 空间](point-set-topology/12_profinite_spaces_and_finite_quotients.md)为接口 | [矩阵李群与切向量](lie-groups-and-algebras/02_matrix_lie_groups_and_tangent.md)、[矩阵指数与单参数群](lie-groups-and-algebras/03_exponential_and_one_parameter_groups.md) | 左不变向量场与伴随表示；流形、群 | B |
| 26 | 实函数 | 度量空间章节为先修 | [微积分基本定理](mathematical-analysis/06_fundamental_theorem_of_calculus.md)、[Taylor 公式](mathematical-analysis/07_taylor_formula_and_remainders.md)、[数项级数](mathematical-analysis/08_series_and_absolute_convergence.md) | 一致收敛、多元微分与逆函数定理；微积分、线代 | A |
| 28 | 测度与积分 | 凝聚数学卷四测度例子 | [非负 Lebesgue 积分](measure-and-integration/04_nonnegative_lebesgue_integrals.md)、[单调收敛](measure-and-integration/05_monotone_convergence_and_additivity.md) | Fatou、支配收敛、积测度；非负积分 | A |
| 30 | 单复变 | 待专门核查 | [全纯幂级数](complex-analysis/04_holomorphic_power_series_and_liouville.md)、[零点与恒等定理](complex-analysis/05_zeros_and_identity_theorem.md) | Laurent 级数、留数与共形映射；解析性 | A |
| 31 | 位势 | 空缺 | — | Laplace 方程与调和函数的平均值；多元微分与 PDE | B |
| 32 | 多复变与解析空间 | 凝聚数学[第三卷](condensed-mathematics/volume-3/README.md) 有专题 | [圆盘积与局部幂级数](several-complex-variables/01_polydiscs_and_holomorphic_expansions.md)；[非阿基米德闭圆盘与闭环域](msc-32-tate-algebras-and-closed-annuli/README.md) | 多重导数、全纯映射与 Hartogs 现象；一元及多复变幂级数；Tate 代数及局部非阿基米德解析模型 | B |
| 33 | 特殊函数 | 待专门核查 | [Gamma 函数的积分定义](special-functions/01_gamma_function_and_factorials.md) | Beta 积分、正交与 Bessel 函数；反常积分与 ODE | B |
| 34 | 常微分方程 | 空缺 | [初值与 Picard](differential-equations-and-computation/02_local_existence_and_uniqueness.md)、[线性系统](differential-equations-and-computation/03_linear_ode_systems.md)、[Euler 误差](differential-equations-and-computation/05_forward_euler_error.md)、[显式中点法](differential-equations-and-computation/07_midpoint_time_stepping_and_error.md) | 刚性、隐式方法及稳定性；微分方程与线代 | A |
| 35 | 偏微分方程 | 空缺 | [热方程与初边值](partial-differential-equations/01_heat_equation_and_boundaries.md)、[最大值原理](partial-differential-equations/02_heat_maximum_principle.md)、[波方程及能量](partial-differential-equations/03_wave_equation_and_energy.md) | Laplace、Poisson 方程与弱解；多元微分、ODE | A |
| 37 | 动力系统与遍历 | 待核查 | [迭代与固定点](dynamical-systems/01_iteration_and_fixed_point_stability.md)、[自治方程与连续流](dynamical-systems/03_continuous_flows_from_ode.md) | 不变集、稳定性和遍历理论；ODE 与迭代 | A |
| 39 | 差分与泛函方程 | 空缺 | [一阶线性递推](difference-and-functional-equations/01_linear_recurrences_and_initial_data.md) | 二阶线性差分及泛函方程；数列、线代 | B |
| 40 | 级数与求和 | — | 数列收敛入口、[数项级数的收敛](mathematical-analysis/08_series_and_absolute_convergence.md) | 一致级数、幂级数和求和方法；实数完备性 | A |
| 41 | 逼近 | 空缺 | [Bernstein 多项式与一致逼近](approximation-theory/01_bernstein_polynomials_and_uniform_approximation.md)、[再生核空间的 Bernstein 逼近导读](approximation-theory/FRONTIER.md) | 最佳逼近、Chebyshev 与样条；多项式和连续性 | B |
| 42 | 欧氏调和分析 | 空缺 | [三角正交](fourier-and-harmonic-analysis/01_trigonometric_orthogonality_and_coefficients.md)、[Fejér 核](fourier-and-harmonic-analysis/02_dirichlet_and_fejer_kernels.md)、[局部一致收敛研究导读](fourier-and-harmonic-analysis/FRONTIER.md) | Parseval、Fourier 变换和极大函数；积分、线代 | B |
| 43 | 抽象调和分析 | 空缺 | — | 紧群上的不变积分与有限群角色；群、测度 | C |
| 44 | 积分变换 | 待核查 | [Laplace 变换与初值方程](integral-transforms-and-equations/01_laplace_transforms_of_functions.md) | 卷积、反演与进一步的积分变换；反常积分 | B |
| 45 | 积分方程 | 空缺 | ODE 的特殊 Volterra 形式 | 线性积分算子及二类 Volterra 方程；积分、泛函分析 | B |
| 46 | 泛函分析 | [完备性与函数空间](point-set-topology/11_completeness_and_function_spaces.md)、凝聚数学分析专题 | [赋范与 Banach 空间](functional-analysis/01_norms_and_banach_spaces.md)、[对偶空间](functional-analysis/03_linear_functionals_and_dual_spaces.md) | Hahn–Banach、Hilbert 空间与基本算子定理；范数 | A |
| 47 | 算子理论 | 凝聚数学有关分析接口，待逐章核查 | [有界线性算子](functional-analysis/02_bounded_linear_operators.md) | 紧算子及谱；赋范空间与对偶 | B |
| 49 | 变分、最优控制与优化 | 空缺 | [凸性](optimization-and-variational-methods/01_convexity_and_minimization.md)、[梯度下降](optimization-and-variational-methods/05_gradient_descent_for_smooth_convex_functions.md)、[一阶变分](optimization-and-variational-methods/06_euler_lagrange_first_variation.md)、[凸次梯度及最优性](optimization-and-variational-methods/07_convex_subgradients_and_optimality.md) | 凸约束的最优性与对偶、二阶变分；分析、线代 | A |
| 51 | 几何 | 点集拓扑[度量空间](point-set-topology/01_metric_spaces_and_convergence.md)为先修 | [仿射子空间与重心坐标](affine-and-projective-geometry/01_affine_lines_and_barycentric_coordinates.md) | 实射影平面、入射几何、变换；仿射与线代 | B |
| 52 | 凸与离散几何 | 待核查 | [凸包与支撑](convex-and-discrete-geometry/01_convex_hulls_and_support.md)、[最近点与分离](convex-and-discrete-geometry/02_nearest_points_and_separation.md)、[Bourgain 切片问题导读](convex-and-discrete-geometry/FRONTIER.md) | 多面体、体积、离散几何；凸性与线代 | B |
| 53 | 微分几何 | 空缺 | [流形](differential-geometry/02_charts_and_smooth_manifolds.md)、[外微分](differential-geometry/05_exterior_forms_and_exterior_derivative.md)、[矩形 Stokes](differential-geometry/06_stokes_on_rectangles.md)、[黎曼度量与长度](differential-geometry/07_riemannian_metrics.md) | 联络、测地线及曲率；黎曼度量、流形 | A |
| 54 | 一般拓扑 | 点集拓扑 14 章 | — | 逐子类审计并补可分性、特殊空间等 | B |
| 55 | 代数拓扑 | 代数拓扑与同伦论 16 章 | — | 纤维丛的具体构造及向量丛；流形、同伦 | B |
| 57 | 流形与胞腔 | 代数拓扑 [CW 复形](algebraic-topology/04_cw_complexes_and_cofibrations.md) | [流形坐标](differential-geometry/02_charts_and_smooth_manifolds.md) | 曲面拼接与分类的入口；拓扑与同调 | B |
| 58 | 整体分析 | 空缺 | [外微分](differential-geometry/05_exterior_forms_and_exterior_derivative.md)、[矩形 Stokes](differential-geometry/06_stokes_on_rectangles.md) | 流形上的积分、分割统一及整体算子；微分几何 | B |
| 60 | 概率与随机过程 | 空缺 | [连续密度](probability-and-statistics/06_continuous_probability_densities.md)、[弱大数定律](probability-and-statistics/07_weak_law_of_large_numbers.md) | 中心极限定理、条件期望、随机过程；非负积分与概率 | A |
| 62 | 统计 | 空缺 | [抽样与估计量](probability-and-statistics/05_sampling_and_estimators.md) | 连续模型、估计原理、区间与检验；概率 | A |
| 65 | 数值分析 | 空缺 | [误差与条件性](numerical-analysis/01_errors_and_conditioning.md)、[插值](numerical-analysis/03_interpolation_and_error.md)、[数值求积](numerical-analysis/04_quadrature_and_trapezoidal_error.md)、[三角分解和残差](numerical-analysis/05_linear_systems_factorization_and_residuals.md) | 迭代线性系统、误差与稳定性；线代、分析 | A |
| 68 | 数学计算 | 待核查 | 计数、树与线代接口、[有限字与确定自动机](mathematical-computer-science/01_finite_words_and_automata.md) | 正规语言的积构造及有限图遍历；集合、归纳 | B |
| 70 | 粒子与系统力学 | 空缺 | [一维运动](classical-mechanics/01_motion_and_energy.md)、[Lagrange 方程](classical-mechanics/03_generalized_coordinates_and_lagrange_equations.md) | Hamilton 方程、理想约束及守恒；力学与变分 | A |
| 74 | 连续固体力学 | 空缺 | [形变与小应变](mathematical-elasticity/01_deformation_and_infinitesimal_strain.md) | 弹性能量及正定条件；矩阵、应变 | C |
| 76 | 流体力学 | 空缺 | [速度场与连续性方程](mathematical-fluid-dynamics/01_velocity_fields_and_mass_conservation.md) | 物质导数、流线与理想流的动量方程；向量微积分、PDE | B |
| 78 | 光学与电磁数学 | [Curio《摄影成像科学》](https://github.com/glenzli/curio/tree/main/books/photographic-imaging-science)为邻接应用卷 | [光程与平面折射](mathematical-optics/01_optical_paths_and_refraction.md) | 平面波、波前与衍射模型；PDE、复数 | B |
| 80 | 热力学与传热 | 空缺 | — | 热流、守恒与热方程；微积分、PDE | B |
| 81 | 量子理论 | 空缺 | [复向量状态及正交测量](mathematics-of-quantum-theory/01_complex_states_and_orthogonal_measurements.md) | 自伴矩阵的谱、演化和 Hilbert 空间；复线代 | B |
| 82 | 统计力学 | 空缺 | [有限 Gibbs 分布与配分函数](mathematical-statistical-mechanics/01_finite_gibbs_distributions_and_partition_functions.md) | 熵、自由能与热力学极限的模型；概率、分析 | B |
| 83 | 相对论与引力 | 空缺 | — | Minkowski 时空、Lorentz 变换；线代、微分几何 | B |
| 85 | 天文与天体物理 | 空缺 | — | 中心力轨道与二体问题；经典力学、ODE | C |
| 86 | 地球物理 | 空缺 | — | 物质输运与扩散；PDE、流体 | C |
| 90 | 运筹与规划 | 空缺 | 凸优化入口 | 线性规划的可行域与对偶例子；线代、凸性 | B |
| 91 | 博弈、经济及社会数学 | 空缺 | [有限零和博弈和 minimax](mathematical-game-theory/01_finite_zero_sum_games.md) | 均衡集合、一般博弈、合作博弈；概率与凸性 | B |
| 92 | 生命数学及其他应用 | 空缺 | — | 生态种群的平衡与参数敏感性；ODE、概率 | B |
| 93 | 系统与控制 | 空缺 | [离散线性状态与可达性](mathematical-control/01_linear_state_models_and_reachability.md) | 可观测性、连续模型、Lyapunov 稳定；线代、ODE | B |
| 94 | 信息、通信与网络 | 空缺 | [有限熵](information-theory/01_entropy_and_conditioning.md)、[互信息](information-theory/02_mutual_information.md)、[有限熵的链式法则](information-theory/03_chain_rules_and_finite_markov_relations.md) | 有限信道、源编码的普通课堂模型；概率、对数 | A |
| 97 | 数学教育 | 现有教材作例子，研究内容空缺 | — | 概念学习、典型误解及评估；须核验教育学资料 | D |

信息论、数论、计算等混合分类中的密码相关研究方向排除于施工范围。范围内的一级分类全部有登记，任何一行的当前入口都只是一个或若干子问题的证据。

## 批次切换原则

先把正在生成的正式教材与研究导读验收，再并行补足 A 类正文。已有卷先接续本卷最阻塞的章节，空缺卷先写其具体对象和第一项可复算结果。在共同依赖已经交代后推进 B 类。每一个新增章节均要求独立题解、严格性检查、代表性数学复核和构建，近年结果额外核对一手来源。更新应落到对应二级类与实际章节文件。
