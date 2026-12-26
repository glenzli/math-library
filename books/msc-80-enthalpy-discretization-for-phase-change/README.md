# 相变传热的焓离散

材料到达熔点后还可以继续吸热，而温度读数保持不变。若在计算网格上只记录温度，就会丢掉这部分状态。本册改用焓记录每格的热量，再由焓确定温度和格间的通量。对显式和隐式两个更新，分别证明守恒、比较和相变区间内的处理方式。

本册考虑一维传导、等密度、无内部热源的理想模型。先修为微积分、线性代数、有限体积法或凸函数的入门知识。Math Library 的热力学卷已给出 Stefan 问题的精确相似解，本册以固定网格上的保守算法和它的离散估计为重点。

1. [温度不变时，进入的热量去了哪里](01_enthalpy_and_phase_fronts.md)
2. [逐格传热怎样保持全区间的焓](02_explicit_conservative_update.md)
3. [隐式步怎样在熔点反求出焓](03_implicit_monotone_update.md)

[习题解答](SOLUTIONS.md)

## 延伸阅读

本册对应 MSC2020 80M12，传热中的有限体积方法。 [MSC2020 分类表，第 196 页](https://msc2020.org/MSC_2020.pdf#page=196)

固定网格处理相变的进一步模型可参见 Voller 与 Prakash 的论文。 [A fixed grid numerical modelling methodology for convection-diffusion mushy region phase-change problems](https://doi.org/10.1016/0017-9310(87)90317-6)
