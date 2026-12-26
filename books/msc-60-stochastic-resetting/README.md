# 随机重置与扩散

一个粒子按布朗运动在直线上扩散。独立的时钟响起时，粒子立刻回到固定位置，再从那里开始扩散。最新一次重置离现在有多久，决定了粒子此时的位置分布。如果在远处设一个目标，重置既可能中断快要成功的一次尝试，也可能结束一次走得太远的尝试。本册分别计算这两个问题的概率律。

先修为布朗运动的独立增量、Poisson 过程、条件期望和连续 Itô 过程。已有的[随机截止与重启平均代价](https://github.com/glenzli/math-library/blob/e69a9ade6e2e063fe84e0c6da1f3728bf6aed549/books/renewal-theory/41_random_and_adaptive_restart_deadlines_and_small_rate_effects.md)可与本册的空间过程和完整首达变换并读。主题对应 [MSC2020 60K40](https://journals.imist.ma/images/mjpaa/MSC2020.pdf#page=163)。

## 正文

1. [最近一次重置决定粒子的位置](01_poisson_ages_and_stationary_diffusion.md)。构造重置扩散的转移核，证明稳态唯一及收敛速度，计算 Laplace 型稳态密度。
2. [途中重置会怎样改变首达时间](02_brownian_first_passage_under_resetting.md)。推导首达时间的更新变换，计算布朗目标的平均时间与最优常数重置率。

[习题解答](SOLUTIONS.md)

## 阅读路线

在定点和常数速率基础上，可以继续比较随机重置位置、随状态变化的重置率和并非指数分布的等待时间。这样的推广会改变最近重置时刻的分布，有时还要将距上次重置的时间纳入状态。关于一维模型的经典出发点可读 [Evans 与 Majumdar，2011](https://journals.aps.org/prl/abstract/10.1103/PhysRevLett.106.160601)。
