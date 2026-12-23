# 量纲分析

本书从具体例子进入量纲分析，逐步建立定义与基本结论。

当前版本为扩写中的阶段稿。

## 正文

1. [量纲矩阵为什么能读出无量纲组合](01_introduction_to_dimensional_analysis.md)
2. [缩尺模型为什么不总能同时匹配两种力](02_dynamic_similarity.md)
3. [尺度对称怎样把扩散方程压缩成常微分方程](03_self_similar_unit_profile.md)
4. [非线性扩散为何会有真正的前沿](04_nonlinear_diffusion_finite_front.md)
5. [扩散趋弱时，为什么梯度反而变大](05_advection_diffusion_boundary_layer.md)
6. [流速不均匀时，哪个速度决定出口层](06_variable_drift_outflow_and_uniform_layers.md)
7. [出口减速到零，薄层会变多厚](07_degenerate_drift_and_turning_point_layers.md)

8. [两端各有一个边界层，怎样把它们拼成一个近似](08_two_boundary_layers_and_uniform_composites.md)
9. [把多一点网格放在薄层里，能多看清什么](09_layer_adapted_meshes_and_interpolation.md)
10. [振幅只变一点，为什么过几圈后就对不上相位](10_secular_phase_and_poincare_lindstedt.md)
11. [快振动留着不管，能不能先算慢变化](11_slow_time_and_first_order_averaging.md)
12. [一阶平均为零，长时间里为什么仍会漂移](12_zero_mean_and_second_order_averaging.md)
13. [两倍频率调弹簧，什么时候振幅会长大](13_parametric_resonance_and_floquet_multipliers.md)
14. [近共振直接受迫、相位滞后与长期响应](14_direct_forcing_near_resonance_and_phase_lag.md)
15. [弱 Duffing 非线性的振幅曲线、稳定支与周期折叠](15_duffing_amplitude_curve_and_periodic_folds.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

各章从所需先修与可检验的例子出发。

第三、四章可以连读：从线性扩散的高斯剖面过渡到非线性扩散的有限前沿；第五章从稳态输运与出口条件得到另一个长度尺度。第六章处理局部速度控制的非退化出口层，第七章比较退化出口和内部转向处的 Gaussian 或高阶尾积分。后续可结合复合近似与数值网格分辨率讨论更复杂的边界。

第八章以最大值原理控制双边界层复合误差；第九章把指数尾部阈值转化为分层网格转接点，并分清插值误差和离散求解误差。
