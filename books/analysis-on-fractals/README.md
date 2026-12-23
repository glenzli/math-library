# 分形分析

本书从具体例子进入分形分析，逐步建立定义与基本结论。

当前版本为扩写中的阶段稿。

## 正文

1. [三角垫片一次细分为什么改变能量尺度](01_introduction_to_analysis_on_fractals.md)
2. [递归延拓为什么能给出整张图的调和值](02_fractal_discrete_harmonic_extension.md)
3. [均匀外力怎样改变分形网格的调和值](03_fractal_poisson_solver.md)
4. [消去内部节点后边界电流还看到什么](04_fractal_kron_reduction_levels.md)
5. [谢尔宾斯基垫片的能量重标](05_sierpinski_energy_renormalization.md)
6. [有限能量空间与电阻距离](06_resistance_metric_and_energy_space.md)
7. [垫片上的弱 Dirichlet 问题与 Green 核](07_weak_dirichlet_problems_and_green_kernel.md)
8. [紧 Green 算子与 Dirichlet 谱](08_compact_green_operator_and_dirichlet_spectrum.md)
9. [垫片上的热流、谱计数与热迹](09_fractal_heat_and_spectral_counting.md)
10. [拼接胞元时，角点的通量到哪里去了](10_gauss_green_and_cell_flux_matching.md)
11. [放开三个角，会多出多少低频](11_neumann_spectrum_and_boundary_interlacing.md)
12. [消去细网格顶点，特征值也要换算](12_graph_spectral_decimation_schur_complement.md)
13. [消元的三个例外，怎样从完整行列式补回来](13_exceptional_eigenvalues_and_exact_finite_multiplicities.md)
14. [谱计数的幂次相同，为何前面的系数仍会跳](14_gasket_spectral_counting_and_log_periodicity.md)
15. [热迹会把跳跃磨平，却不会把周期抹掉](15_fractal_heat_trace_and_smoothed_spectral_period.md)
16. [只看每块的平均值，能量能找回多少细节](16_cell_averages_and_sharp_nash_scaling.md)
17. [垫片上的一小团热，在原地会保留多久](17_neumann_heat_kernel_pointwise_and_near_diagonal.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

各章从所需先修与可检验的例子出发。

第八章用紧 Green 算子构造 Dirichlet 谱和变分公式，第九章从谱读出热流，再用胞元夹逼得到计数和热迹指数。第十章从有限层图恢复角点通量，并给出胞元拼接条件；第十一章为零通量问题构造 Neumann 谱，比较两种边界下的计数和热迹。后续可学习谱抽取与局部热核。

第十六章将胞元平均误差与能量拼成锐阶 Nash 不等式；第十七章以同一尺度证明 Neumann 热核的连续性、逐点对角双边界和电阻近对角下界。
