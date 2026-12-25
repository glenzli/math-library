# 插值空间理论

本书从同一对象在两个范数下的拆分代价出发，建立实插值和复插值，随后用这两种方法计算 Lorentz 和 Schatten 范数，并考察端点控制怎样传递到紧性、有限秩逼近与覆盖数。

## 先修与阅读路线

阅读第一至第五章需要 Banach 空间、Lebesgue 积分与 Hölder 不等式。可先读[《泛函分析》的赋范空间与 Banach 空间](https://github.com/glenzli/math-library/blob/main/books/functional-analysis/01_norms_and_banach_spaces.md)及[《测度与积分》的非负积分](https://github.com/glenzli/math-library/blob/main/books/measure-and-integration/04_nonnegative_lebesgue_integrals.md)。第七章和第十二章用到[复线积分与 Cauchy 定理](https://github.com/glenzli/math-library/blob/main/books/complex-analysis/02_complex_line_integrals_and_cauchy.md)、[Cauchy 积分公式](https://github.com/glenzli/math-library/blob/main/books/complex-analysis/03_primitives_and_cauchy_formula.md)和[Hahn–Banach 定理](https://github.com/glenzli/math-library/blob/main/books/functional-analysis/04_hahn_banach_real_extension.md)。

- 实插值从第二、四、五章的算子界、完备性和头尾计算开始。第十一章处理重插值，第二十、二十一章补充 J 方法和对偶。
- 复插值先在第七章掌握三线引理，再读第十二、十三章的条带构造和加权空间。比较第五、十三章可看清为何同一对端点产生相同的中间主指数，却允许不同的范数。
- 第十四至十九章把两种方法移到奇异值、Schatten 类和迹配对。第二十二至二十七章阅读紧性、逼近数与熵数。

## 正文

1. [混合两个范数时怎样做最佳拆分](01_introduction_to_interpolation_space_theory.md)
2. [两个端点都有界如何控制中间空间](02_interpolation_operator_bound.md)
3. [端点的积分大小如何夹住中间指数](03_log_convex_weighted_lp.md)
4. [实插值的完备性、二进刻度与逼近](04_real_interpolation_completeness_and_dyadic_sampling.md)
5. [递减重排与 Lorentz 空间](05_rearrangements_and_lorentz_spaces.md)
6. [两个弱型估计怎样推出一个强范数](06_weak_type_and_marcinkiewicz_interpolation.md)
7. [沿着复条带插出一个强型估计](07_three_lines_and_riesz_thorin_interpolation.md)
8. [加权 Hilbert 空间：把中间刻度算出来](08_weighted_hilbert_k_functional_and_reiteration.md)
9. [把频率分箱：实插值的 q 指标与热平滑](09_dyadic_fourier_blocks_and_heat_smoothing.md)
10. [输入和输出的指数不同，截断高度还该怎么选](10_off_diagonal_weak_type_interpolation.md)
11. [先取两个中间空间，再插一次会到哪里](11_general_real_reiteration_and_dyadic_splittings.md)
12. [用一条解析路径装下两个端点：Calderón 复插值](12_calderon_strip_interpolation_spaces.md)
13. [幂指数取倒数，权重取几何平均：加权序列的复插值](13_complex_interpolation_of_weighted_sequences.md)
14. [矩阵插值：为什么走的是奇异值而不是各元素](14_complex_interpolation_of_matrix_schatten_norms.md)
15. [用有限压缩看清无限维算子的紧性](15_schatten_operators_and_finite_compression.md)
16. [实插值的最低费用就是头部奇异值之和](16_ky_fan_k_functional_and_weak_schatten_density.md)
17. [不同端点指数怎样把奇异值分成头尾](17_holmstedt_real_interpolation_of_schatten_classes.md)
18. [Schatten 乘法与外幂不等式](18_schatten_products_and_exterior_power_inequalities.md)
19. [无限维迹对偶与两个端点](19_infinite_schatten_trace_duality_and_endpoints.md)
20. [二进 J 小块、K 方法与精确有限表示](20_dyadic_j_method_and_k_equivalence.md)
21. [实插值对偶、倒数价格与弱端障碍](21_real_interpolation_duality_and_endpoints.md)
22. [共同源端或靶端时的紧性插值](22_compact_interpolation_with_one_common_endpoint.md)
23. [有限秩逼近的紧性插值与对角尾误差](23_finite_rank_interpolation_and_diagonal_compactness.md)
24. [有限秩预算怎样随插值改变](24_diagonal_approximation_numbers_and_interpolation_rank_budgets.md)
25. [用多少个球盖住一个椭球](25_ellipsoid_entropy_numbers_and_sharp_decay_scales.md)

26. [有限个球的覆盖预算，如何经过算子加法与复合](26_entropy_number_budget_calculus_and_finite_rank_covers.md)
27. [不增加对数损失：从线性秩误差推到熵数幂律](27_carl_polynomial_entropy_bounds_from_approximation_numbers.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

各章从所需先修与可检验的例子出发。

第八章在共同坐标的 Hilbert 刻度上算清二次实插值和重插值。第九章给出周期频箱范数、不同累加指标的严格区别及热流的阶数。第十章用随输出阈值变化的输入拆分证明非对角弱型插值，第十一章用二进差值证明一般 Banach 对的实重插值。

第五章用价格对应的测度阈值推导一般 Lebesgue 对的 Lorentz 范数。第十二章用高斯卷积证明交空间在复插值范数中稠密，第十三章把加权序列的计算推广到带权 Lebesgue 空间，并用双无穷端点的例子说明闭包条件怎样进入结论。

第十八章从外幂的部分乘积推出 Schatten 乘法界；第十九章用一致有限压缩建立无限维迹对偶并区分紧、有界两个端点。

第二十章从相邻 K 拆分构造等价的二进 J 表示，取得有限精确替代；第二十一章用单块的 Hahn–Banach 延拓反转价格，并区分有限累加指数与弱端对偶。

第二十二章分别从共同靶空间的有限覆盖与共同源空间的乘积估计推出紧性；第二十三章用同一族有限秩近似将端点误差插值，并精确计算对角例的尾误差。

第二十六章用一般 Banach 空间有限球覆盖推导熵数加乘预算、紧性及有限秩指数界。

第二十七章分配逐级秩近似差块的覆盖精度，证明 Carl 型无对数损失的有限尺度逼近数控制并给出锐幂律模型。
