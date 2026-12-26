# 随机振动的数学

给一个有阻尼的弹簧振子持续施加零均值的随机力。多次重复实验的平均位移可以很小，但每一次记录的振幅与频谱会有清楚的结构。本册先算单次脉冲在后续时间留下的响应，再用同一个脉冲核求出随机激励下的平稳协方差和谱峰。

先修为常系数微分方程、矩阵指数、正态分布与 Itô 积分的入门知识。模型只含一个机械自由度、线性回复力、线性阻尼和加性布朗激励。公式中的噪声强度和频率使用明确定义的符号，不依赖某个试样或测量装置。

1. [每一记随机力怎样进入位移](01_transient_langevin_oscillator.md)
2. [随机力不停，振子的能量为何能平衡](02_stationary_covariance_and_energy.md)
3. [随机振动的谱峰在哪里](03_correlation_and_power_spectrum.md)

[习题解答](SOLUTIONS.md)

## 延伸阅读

本册对应 MSC2020 70L05，粒子及系统力学中的随机振动。 [MSC2020 分类表，第 182 页](https://msc2020.org/MSC_2020.pdf#page=182)

Chandrasekhar 的综述讨论了含势能与阻尼的随机动力学模型。 [Stochastic Problems in Physics and Astronomy](https://doi.org/10.1103/RevModPhys.15.1)
