# 同调代数

整数模的商、模同态的核和复形的同调各自记录什么信息？从乘二映射出发，可以用同一张正合图追踪这些数据。进入复形后，链同伦给出一种直接比较两条链映射的办法。正合性与链同伦都会用于构造映射锥和同调长正合列。

## 阅读入口

读者需熟悉模、子模、商模和交换图。第一章先用模解释核、余核与正合性，再建立一般阿贝尔范畴中的证明。书中的 $R$ 是含幺环，除 Tor 中明确标明的右模外，$R$-模指单位元作用为恒等的左模。前半部用下标记录降次数的复形，第九章起用上指标记录升次数的复形。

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
- [习题解答](SOLUTIONS.md)

前七章从正合列写到 Ext 与 Tor 的两变量计算。第 8–11 章用滤过和导出范畴组织这些构造，第 12–13 章用周期分解、Koszul 复形和逆系统检验算法。第 14–15 章再讨论同伦直极限、紧性与一般群的上同调。第 16–17 章具体计算二阶群扩张、有限指数转移和双陪集公式。局部化、三角结构与无界替代所用的外部输入可在对应章节查到精确版本。

第十八、十九章回到超曲面模：由矩阵分解给出周期自由分解，再用二周期同伦解释稳定映射。

第二十章用可分裂幂零链分解算尽截断多项式环的有限模与正次 Ext、Tor；第二十一章保留扩张乘积，算出一次类平方与二周期类的确切关系。

第二十二章把自扩张改在双模中计算，以 bar 分解读出导子及杯积；第二十三章用对角线的 Koszul 分解把多项式环的杯代数化为可直接计算的外代数。

第二十四章转到 Hochschild 同调的正规化链，逐符号验证 Connes 算子，再用混合 HKR 比较联系微分形式；第二十五章显式处理完成后的拟同构，计算多项式与 Laurent 代数的负循环、周期循环和留数。

第二十六章用单词切口求自由结合代数的两项双模分解与 Hochschild 同调；第二十七章把 Connes 算子读成循环范数，按重复次数和域特征计算三种循环同调。

第二十八章把包络代数中的括号修正写进 Chevalley–Eilenberg 自由分解，并用 PBW 过滤证明正合性；第二十九章计算其上同调乘积、Heisenberg 例子和扭系数。
