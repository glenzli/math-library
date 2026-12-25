# 同调代数

整数模的商、模同态的核和复形的同调各自记录什么信息？从乘二映射出发，可以用同一张正合图追踪这些数据。进入复形后，链同伦给出一种直接比较两条链映射的办法。正合性与链同伦都会用于构造映射锥和同调长正合列。

## 阅读入口

读者需熟悉模、子模、商模和交换图。模的定义与呈示、Hom 和张量积可分别参照《抽象代数》第九、十一章；函子与自然变换可参照《范畴论》第一章。第一章先用模解释核、余核与正合性，再建立一般阿贝尔范畴中的证明。书中的 $R$ 是含幺环，除明确标明的右模外，$R$-模指单位元作用为恒等的左模。链复形用下标记录降次数的微分，上链复形用上指标记录升次数的微分。[模与呈示](https://github.com/glenzli/math-library/blob/3d168f1f9c5c91646fef8acdae71728fced63090/books/abstract-algebra/09_modules_and_presentations.md) · [Hom 与张量积](https://github.com/glenzli/math-library/blob/3d168f1f9c5c91646fef8acdae71728fced63090/books/abstract-algebra/11_hom_and_tensor_products.md) · [范畴、函子与自然变换](https://github.com/glenzli/math-library/blob/3d168f1f9c5c91646fef8acdae71728fced63090/books/category-theory/01_categories_functors_natural_transformations.md)

- [第一章　阿贝尔范畴与正合列](01_abelian_categories_and_exact_sequences.md)
- [第二章　链复形与链同伦](02_chain_complexes_and_chain_homotopy.md)
- [第三章　移位、映射锥与长正合列](03_shifts_mapping_cones_and_long_exact_sequences.md)
- [第四章　投射与内射分解](04_projective_and_injective_resolutions.md)
- [第五章　导出函子](05_derived_functors.md)
- [第六章　Ext 与扩张](06_ext_and_extensions.md)
- [第七章　Tor 与平坦分解](07_tor_and_flat_resolutions.md)
- [第八章　双复形与谱序列](08_double_complexes_and_spectral_sequences.md)
- [第九章　同伦范畴与导出范畴](09_homotopy_and_derived_categories.md)
- [第十章　三角、截断与上同调](10_triangles_truncations_and_cohomology.md)
- [第十一章　导出张量与导出 Hom](11_derived_tensor_and_derived_hom.md)
- [第十二章　循环群的周期分解与 Koszul 复形](12_cyclic_groups_and_koszul_complexes.md)
- [第十三章　无界分解与导出逆极限](13_unbounded_resolutions_and_derived_inverse_limits.md)
- [第十四章　同伦直极限与紧性](14_homotopy_colimits_and_compactness.md)
- [第十五章　群上同调的 Bar 分解与 Shapiro 引理](15_bar_resolution_and_shapiro.md)
- [第十六章　群扩张的因子集与二阶上同调](16_group_extensions_and_second_cohomology.md)
- [第十七章　群上同调的转移与双陪集公式](17_cohomology_transfer_and_double_cosets.md)
- [第十八章　把一个超曲面方程分成两张矩阵](18_hypersurface_matrix_factorizations_and_periodicity.md)
- [第十九章　矩阵分解的同伦忘掉哪些模映射](19_factorization_homotopy_and_stable_module_maps.md)
- [第二十章　截断多项式模：从幂零链到正次 Ext 与 Tor](20_truncated_polynomial_module_blocks_and_positive_ext_tor.md)
- [第二十一章　两条扩张接起来：截断多项式模的 Yoneda 乘积](21_yoneda_products_for_truncated_polynomial_modules.md)
- [第二十二章　Hochschild 上同调：双模分解与杯积](22_hochschild_bar_resolution_and_yoneda_cup.md)
- [第二十三章　多项式环的 Hochschild 上同调：沿对角线求解](23_polynomial_hochschild_cohomology_via_koszul.md)
- [第二十四章　从 Hochschild 降边界到 Connes 升边界](24_hochschild_homology_and_connes_operator.md)
- [第二十五章　允许多少个 u：负循环、周期循环与 de Rham 形式](25_negative_periodic_cyclic_and_de_rham.md)
- [第二十六章　自由结合代数的 Hochschild 同调：一条循环单词留下什么](26_tensor_algebra_hochschild_and_cyclic_words.md)
- [第二十七章　循环范数何时消失：词的重复次数与域的特征](27_cyclic_norm_and_word_periodicity.md)
- [第二十八章　自由分解里的那一项李括号从哪里来](28_chevalley_eilenberg_resolution_and_pbw_filtration.md)
- [第二十九章　李括号如何改变上同调的乘积和系数](29_lie_algebra_cohomology_products_and_coefficients.md)
- [第三十章　两次右导出，怎样成为同一个双复形](30_cartan_eilenberg_resolutions_and_composite_derived_functors.md)
- [第三十一章　群扩张里的一次类，为什么会被二次微分挡住](31_group_extension_spectral_sequence_and_five_term_transgression.md)
- [第三十二章　Hochschild 边界怎样消掉一个高阶乘法](32_hochschild_insertions_and_minimal_a_infinity_coordinates.md)
- [第三十三章　闭的三元乘法为何还不一定能延拓](33_a_infinity_arity_extensions_and_hochschild_obstructions.md)
- [第三十四章　把每条微分放进二项块：主理想整环上的链复形标准形](34_pid_chain_smith_blocks_and_homotopy_classification.md)
- [第三十五章　同调不见的映射，还能被下一层看见](35_pid_homotopy_mapping_blocks_and_square_zero_ghosts.md)
- [第三十六章　微分改了一点，怎样继续消去可缩链块](36_finite_filtered_homological_perturbation_lemma.md)
- [第三十七章　每次只降一层，为什么微分要等许多页才出现](37_perturbation_zigzags_and_late_spectral_differentials.md)
- [第三十八章　两个乘积都为零时，三重 Massey 乘积还记得什么](38_triple_massey_cosets_and_formality.md)
- [第三十九章　固定求原像的规则，三重乘积怎样变成三元运算](39_ternary_homotopy_transfer_and_hochschild_cocycle.md)
- [第四十章　先消去单位元：局部环的最小自由分解](40_local_minimal_free_resolutions_and_betti_numbers.md)
- [第四十一章　给 Koszul 关系接上偶次生成元](41_complete_intersection_tate_resolution_and_betti_series.md)
- [第四十二章　Tate 分解上的收缩算子怎样给出完全交环的 Yoneda 代数](42_tate_chain_operators_and_complete_intersection_yoneda_algebra.md)
- [第四十三章　一次类的平方留下了方程中哪些二次型](43_yoneda_squares_and_intrinsic_quadratic_pencils.md)
- [习题解答](SOLUTIONS.md)

前七章从正合列写到 Ext 与 Tor 的两变量计算，再用高次消失判定投射、内射与平坦分解的长度。第 8–11 章用滤过和导出范畴组织这些构造，第 12–13 章用周期分解、Koszul 复形和逆系统检验算法。第 14–15 章讨论同伦直极限、紧性与一般群的上同调。第十五章把 bar 分解换成正规化模型，给第十六章的二阶群扩张准备因子集的坐标；第十七章具体计算有限指数转移和双陪集公式。局部化、三角结构与无界替代所用的外部输入可在对应章节查到精确版本。

第十八、十九章回到超曲面模：由矩阵分解给出周期自由分解，再用二周期同伦解释稳定映射。

第二十章用可分裂幂零链分解算尽截断多项式环的有限模与正次 Ext、Tor；第二十一章保留扩张乘积，算出一次类平方与二周期类的确切关系。

第二十二章把自扩张改在双模中计算，以 bar 分解读出导子及杯积；第二十三章用对角线的 Koszul 分解把多项式环的杯代数化为可直接计算的外代数。

第二十四章转到 Hochschild 同调的正规化链，逐符号验证 Connes 算子，再用混合 HKR 比较联系微分形式；第二十五章显式处理完成后的拟同构，计算多项式与 Laurent 代数的负循环、周期循环和留数。

第二十六章用单词切口求自由结合代数的两项双模分解与 Hochschild 同调；第二十七章把 Connes 算子读成循环范数，按重复次数和域特征计算三种循环同调。

第二十八章把包络代数中的括号修正写进 Chevalley–Eilenberg 自由分解，并用 PBW 过滤证明正合性；第二十九章计算其上同调乘积、Heisenberg 例子和扭系数。

第三十章用注入马蹄引理构造 Cartan–Eilenberg 双分解，证明复合右导出函子的 Grothendieck 谱序列；第三十一章把它应用于群扩张，从五项正合列算出分裂与不分裂扩张的次级微分。

第三十二章把 Hochschild 微分写成与二元乘法的插入括号，辨认最小高阶乘法换坐标的不变量；第三十三章逐元数算延拓障碍，给出满足首个闭合条件却不能延拓的有限维例子。

接在 PID 的链块之后，第三十六章证明有限过滤下的基本同调扰动引理；第三十七章用可逐项核对的折线路径算出任意迟的谱序列微分及彼此抵消的例子。

第三十八章用三重 Massey 乘积区分具有同一上同调环的微分分次代数；第三十九章从一个收缩算出三元同伦转移，并直接验证它满足 Hochschild 闭合条件。

第四十二章使用外收缩与除幂降算子构造 Tate 分解上一次、二次扩张的显式提升，证明完全交 Yoneda 代数的完整乘法呈示；第四十三章提取内在平方映射，给出二次方程组可恢复内容的精确代数同构判据。
