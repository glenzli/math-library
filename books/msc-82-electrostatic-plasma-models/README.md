# 静电等离子体的数学

在有固定正背景的介质中，可运动的负电荷能够重排并屏蔽外电荷。若密度和速度随时间变化，电场与粒子运动又会交换能量。把粒子的速度分布也纳入状态以后，自洽场通过 Poisson 方程继续约束相空间中的演化。

本册采用一个移动组分的无量纲模型。读者需熟悉多变量微积分、Fourier 级数和常微分方程。第一章区分周期零模与全空间屏蔽核，第二章研究线性冷流体振荡，第三章研究 Vlasov–Poisson 特征流与场能交换。自由输运的相混可与《气体动理学》第二十八章并读。本册对应 MSC2020 的 82D10 与 76X05。 [82D10](https://msc2020.org/MSC_2020.pdf#page=202) · [76X05](https://msc2020.org/MSC_2020.pdf#page=193)

## 正文

1. [Poisson 约束、场能与 Debye 屏蔽](01_poisson_constraint_and_debye_screening.md)
2. [冷流体振荡与线性能量](02_cold_fluid_oscillations_and_linear_energy.md)
3. [Vlasov 特征流与自洽场能](03_vlasov_characteristics_and_self_consistent_energy.md)

[习题解答](SOLUTIONS.md)

## 来源

- Richard Fitzpatrick 的得克萨斯大学奥斯汀分校等离子体物理讲义，对应第一章的热响应与 Debye 屏蔽模型。 [Debye Shielding](https://farside.ph.utexas.edu/teaching/plasma/Plasma/node6.html)
- Allan N. Kaufman 与 Bruce I. Cohen，*Theoretical Plasma Physics*，*Journal of Plasma Physics* 85(6)，2019，205850601。第 2 节对应本册的静电 Vlasov–Poisson 模型及其矩方程与线性化。正文在所声明的无量纲条件下推导频率和守恒式。 [原讲义](https://doi.org/10.1017/S0022377819000667)
- Gerald Teschl，*Ordinary Differential Equations and Dynamical Systems*，AMS，2012。§2.3 的有界时间区间解存在性与 §2.4 定理 2.10 的初值可微性用于第三章已知经典场下的特征方程。 [作者公开稿](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=57)

## 许可

本册采用 [CC BY-NC-ND 4.0](https://creativecommons.org/licenses/by-nc-nd/4.0/)。
