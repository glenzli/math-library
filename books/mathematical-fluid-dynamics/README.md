# 流体力学的数学基础

以二维光滑流为模型，先从无黏流动出发，再进入周期重建与黏性耗散；先修偏导数、线性代数、微分方程和初等积分。

当前版本为扩写中的阶段稿。

## 正文

1. [速度场与质量连续性方程](01_velocity_fields_and_mass_conservation.md)
2. [二维散度、流函数与涡量](02_stream_functions_and_vorticity.md)
3. [平面不可压 Euler 流的涡量输运](03_vorticity_transport_incompressible_euler.md)
4. [在周期平面上，由涡量找回速度和压力](04_periodic_velocity_and_pressure_reconstruction.md)
5. [黏性怎样改变速度和涡量的能量账](05_viscous_energy_and_enstrophy_decay.md)
6. [想推动一小块流体，力是从哪里传进去的](06_newtonian_stress_and_momentum_balance.md)
7. [壁面不漏水，为什么还没有说完边界条件](07_wall_conditions_and_viscous_power.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

与偏微分方程、向量场和外微分、经典力学的守恒及泛函分析接续。

第六章从随流区域的力与动量平衡推导牛顿流体方程；第七章比较无滑移、自由滑移与有摩擦的滑移，并把壁面功率算进能量账。弱解、存在性与正则性是后续主题，本册目前所推导的能量等式针对光滑解。
