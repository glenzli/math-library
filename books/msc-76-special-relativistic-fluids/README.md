# 狭义相对论流体的数学

流体元的能量密度可在随它一起运动的惯性系中测量。换到另一惯性系，这个测量与动量、通量成为同一个应力张量的不同分量。本书从这个张量推导完美流体的能量式和加速度式，求均匀背景中的线性声波速度，再研究一维守恒数据何时确定唯一的流体状态。

读者需要偏导数、矩阵特征值和一维 Lorentz 变换。全书使用平直 Minkowski 度量，取 $c=1$，在光滑流体模型中工作。第一章先用三维空间写协变方程，第二、三章选择一维的具体状态方程和合成数值。

## 正文

1. [相对论流体的守恒式怎样分出能量和加速度](01_four_velocity_and_perfect_fluid_projection.md)。定义四速度和正交投影，推导完美流体的分量方程，并求出支撑一族加速流线的压强剖面。
2. [静止流体的声速到了另一惯性系会变成什么](02_acoustic_characteristics_and_lorentz_velocity_addition.md)。线性化方程给出由 $p'(e_0)$ 决定的声速，再用 Lorentz 变换计算实验室特征；零声速重根也可以直接求解。
3. [怎样从守恒的能量和动量恢复流体状态](03_conservation_energy_conditions_and_primitive_recovery.md)。推导实验室守恒量，刻画主能量条件，为 $p=\kappa e$ 求显式逆，并算出失去唯一性的两组原始状态。

[习题解答](SOLUTIONS.md)

## 延伸阅读

- 完美流体的守恒张量及一维特征速度，见 §2 与 §9.2。[Martí 与 Müller，Numerical Hydrodynamics in Special Relativity](https://pmc.ncbi.nlm.nih.gov/articles/PMC5256088/)
- 本书对应 76Y05 中平直时空的相对论流体主题。[MSC2020，第 193 页](https://msc2020.org/MSC_2020.pdf#page=193)

书稿采用 [CC BY-NC-ND 4.0](https://creativecommons.org/licenses/by-nc-nd/4.0/) 许可。
