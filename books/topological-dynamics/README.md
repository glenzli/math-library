# 拓扑动力系统

先处理一个可完全计算的例子，再建立拓扑动力系统的定义、直观和核心工具。

当前版本为扩写中的阶段稿。

## 正文

1. [移位空间与拓扑传递性](01_topological_dynamics_foundations.md)
2. [从字块计数读出子移位的拓扑熵](02_word_complexity_and_shift_entropy.md)
3. [禁词系统怎样用有限矩阵计数](03_finite_type_transition_growth.md)
4. [怎样从禁词的转移图看出混合](04_primitive_transition_shifts.md)
5. [换一种读法以后，混合现象还在吗](05_sliding_block_factor_onto_mixing.md)
6. [高阶块表示与共轭](06_higher_block_conjugacy.md)

7. [极小性、有界回返与 Sturmian 编码](07_minimality_and_sturmian_coding.md)
8. [一致时间平均与唯一遍历](08_unique_ergodicity_and_uniform_averages.md)
9. [符号熵与变分原理](09_symbolic_entropy_and_variational_principle.md)
10. [Parry 测度与最大熵的唯一性](10_parry_measure_and_unique_maximum_entropy.md)

11. [圆周同胚的旋转数与周期轨道](11_circle_rotation_number_and_periodic_orbits.md)
12. [无理旋转的半共轭与 Denjoy 构造](12_irrational_circle_semiconjugacy_and_denjoy_blowup.md)
13. [扩张性、影随与有限型子移位](13_expansivity_shadowing_and_finite_type.md)
14. [小扰动下的轨道对应与周期影随](14_topological_stability_and_periodic_shadowing.md)
15. [从闭路的迹数出真正不同的周期轨道](15_periodic_orbit_counts_and_dynamical_zeta.md)
16. [每一步走不同久，离散移位能否变成混合流](16_suspensions_and_roof_arithmetic.md)
17. [一路累加不漂走，能不能把增量消掉](17_bounded_cocycles_and_continuous_transfer.md)
18. [旋转的同调方程，为什么会碰见小除数](18_rotation_coboundaries_and_small_divisors.md)
19. [反复替换字母，为什么旧片段总能再见](19_primitive_substitutions_and_linear_recurrence.md)
20. [从任意位置截一段，词频为什么还是同一个数](20_uniform_substitution_word_frequencies.md)
21. [从双侧字块恢复旋转相位](21_sturmian_rotation_factor_and_split_fibers.md)
22. [旋转参数怎样约束移位上的全部自映射](22_sturmian_eigenvalues_conjugacy_and_endomorphisms.md)
23. [环面上每一步都加上当前位置，为什么仍能均匀遍历](23_skew_shift_and_uniform_quadratic_equidistribution.md)
24. [同一个斜移，底圆有特征值而纤维像双边移位](24_skew_shift_fourier_spectrum_and_distality.md)
25. [转移不再等价时，最大熵变成最大压力](25_weighted_shift_pressure_and_markov_equilibria.md)
26. [压力的曲率是把边界波动除掉后的方差](26_pressure_curvature_and_martingale_variance.md)
27. [把所有迭代的极限收在一起，还剩哪一侧连续](27_ellis_enveloping_semigroups_and_minimal_idempotents.md)
28. [什么时候每个包络元素都可逆，什么时候能选到一致回返点](28_distality_and_auslander_ellis_recurrence.md)
29. [永远还能进一位的计数器，怎样在每一级都均匀巡回](29_inverse_limit_odometers_and_cylinder_spectrum.md)
30. [每一格都有周期，却找不到整条序列的共同周期](30_dyadic_toeplitz_skeleton_and_split_odometer_fibers.md)
31. [一维元胞自动机的有限窗口与重叠字图](31_cellular_automata_sliding_blocks_and_de_bruijn_images.md)
32. [一维伊甸园定理与有限块平衡](32_one_dimensional_garden_of_eden_and_block_balance.md)
33. [翻转每一个奇数位，怎样写出 Thue–Morse 的谱](33_thue_morse_autocorrelations_and_riesz_products.md)
34. [相关不趋零的谱，怎样既没有原子又没有密度](34_thue_morse_singular_continuity_by_dyadic_averages.md)
35. [只找原点两侧的邻点，就能算出无理旋转的全部间隔](35_rotation_three_gap_theorem_from_neighbors.md)
36. [Sturmian 词的频率为什么最多只有三个值](36_sturmian_factor_frequencies_from_circle_gaps.md)
37. [双曲环面自同构怎样混合，固定点却为何能精确计数](37_hyperbolic_toral_characters_mixing_and_periodic_points.md)
38. [轨道前若干步都走得很近，Bowen 球会被压缩到多小](38_toral_bowen_ball_volume_and_entropy.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

与 Math Library 的对应基础数学卷并读；先修结论在正文中明确指出。

第七、八章从无理旋转构造 Sturmian 子移位，先找有界回返，再精确读出各字块的频率。[第八章](08_unique_ergodicity_and_uniform_averages.md)还证明紧度量系统的因子不变概率都可以提升。[第九章](09_symbolic_entropy_and_variational_principle.md)证明有限字母子移位的变分原理，练习 9.3 算出最大熵测度有多种选择的例子。一般紧度量系统的变分原理可由第九章接续阅读。第十章用 Parry 测度刻画原始一步移位的最大熵。

第十一、十二章转向圆周同胚，证明旋转数的周期判据以及无理情形的半共轭、唯一遍历，并构造带游荡区间的例子。

第十三、十四章用扩张性分辨轨道、用影随性修补误差，证明双侧子移位的有限型判据、近恒等交织映射与链回归的周期刻画。

第十七章从极小斜积构造连续余边界；第十八章在圆周旋转上用 Fourier 系数区分统一的有界累加、零均值与小除数障碍。

第十九章用本原替换的块结构证明线性回返、极小性和零熵；第二十章控制替换接缝的计数误差，从不同起点的一致词频推到唯一遍历。

第二十一章反向从 Sturmian 字块恢复旋转相位和精确双点纤维；第二十二章据此分类连续特征值、斜率共轭以及全部连续移位自同态。

第二十三章从斜移的显式迭代推出统一二次等分布和严格遍历；第二十四章把 Fourier 频率分解成底圆特征向量与纤维双边移位，区分纤维相关衰减和整体混合。

第二十七章把轨道幂的逐点闭包组织为紧的单侧连续半群，从极小左理想提取幂等；第二十八章用它判别远端性与一致回返，并在斜移上区分代数群和拓扑群。

第二十九章从有限循环读出加法机的均匀柱概率和纯点谱；第三十章由一洞 Toeplitz 骨架恢复加法机地址，辨认分裂纤维、唯一遍历和零熵。

第三十一章由紧性推出元胞自动机的有限窗口，并用重叠字图描述输出语言；第三十二章双向计数证明一维伊甸园定理和满射规则的有限块平衡。

第三十三章从二进相关递推构造 Thue–Morse 符号谱的 Riesz 乘积；第三十四章分别用 Fourier 平方平均和倍增轨道均值证明这一谱无原子且与长度测度奇异。

第三十五章用原点两侧的最小间隔确定每个旋转落点的后继；第三十六章把三间隔定理用在 Sturmian 相位切分上，得到字块的精确频率。
