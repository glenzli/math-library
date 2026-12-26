# 一维孔弹性与固结的数学

含流体的弹性骨架受压后，孔隙压力会参与平衡。如果边界允许排水，压力的变化会继续改变应变；如果边界封闭，流体储量守恒又给平均压力与位移加上一条约束。

本册在一维准静态线性模型内推导这一组方程。第一章建立储量、应力和能量恒等式，第二章用正弦模态计算排水固结，第三章讨论封闭端和指定平均应变时的零模态。先修为单变量微积分、分部积分和初步 Fourier 级数。

1. [应力、孔隙压力和流体储量怎样耦合](01_equations_storage_and_energy.md)
2. [排水如何逐渐改变压缩量](02_drained_load_and_consolidation_modes.md)
3. [封闭排水端时的平均约束](03_sealed_ends_and_mean_constraints.md)

[习题解答](SOLUTIONS.md)

## 延伸阅读

本册是 MSC2020 74F10 中孔隙介质流固耦合的一个一维数学入口。 [MSC2020 分类表，第 184 页](https://msc2020.org/MSC_2020.pdf#page=184)

准静态三维固结的经典线性理论可参见 Biot 的论文。 [General Theory of Three-Dimensional Consolidation](https://doi.org/10.1063/1.1712886)
