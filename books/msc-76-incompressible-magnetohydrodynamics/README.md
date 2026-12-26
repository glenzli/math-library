# 不可压缩磁流体力学的数学

无散速度可以搬运和拉伸磁场，磁张力又能改变速度。将两条方程放在周期域上，既能逐项核对动能与磁能的交换，也能通过换元读出沿均匀背景场传播的两支波。转到流映射以后，还可以直接计算磁场穿过移动曲面的通量。

本册使用周期域上的无量纲不可压缩磁流体模型，算例使用合成场。读者需掌握多变量微积分、向量分析、Fourier 级数和常微分方程。《流体力学的数学基础》第四、五章供查阅周期压力和黏性能量，《数学电磁学》第七、八章供查阅独立电磁场的能量。这里从耦合的感应方程和动量方程出发，讨论 MSC2020 的 76W05 中的磁流体力学。 [分类原表](https://msc2020.org/MSC_2020.pdf#page=193)

## 正文

1. [无散感应、磁应力与能量收支](01_induction_stress_and_energy_exchange.md)
2. [Elsässer 变量与 Alfvén 模](02_elsasser_variables_and_alfven_modes.md)
3. [非线性单向波与冻结磁通](03_unidirectional_waves_and_frozen_flux.md)

[习题解答](SOLUTIONS.md)

## 来源

- Walter M. Elsasser，*The Hydromagnetic Equations*，*Physical Review* 79，1950，183 页。对应磁流体方程的变量变换。 [原论文](https://doi.org/10.1103/PhysRev.79.183)
- Hannes Alfvén，*Existence of Electromagnetic-Hydrodynamic Waves*，*Nature* 150，1942，405–406 页。对应均匀背景场上的横向传播。正文以周期不可压缩模型推导频率和偏振。 [原论文](https://doi.org/10.1038/150405d0)
- Gerald Teschl，*Ordinary Differential Equations and Dynamical Systems*，AMS，2012。§2.4 定理 2.10 的初值可微性及变分方程用于第三章的光滑流映射。磁场传输和磁通守恒由正文证明。 [作者公开稿](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=57)

## 许可

本册采用 [CC BY-NC-ND 4.0](https://creativecommons.org/licenses/by-nc-nd/4.0/)。
