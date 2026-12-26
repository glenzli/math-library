# 时间尺度上的微积分

有的时间段可以连续观察，有的读数之间隔着一段没有观测的时间。若保留这些时间的实际长度，可以在同一个闭时间集合上定义导数和积分，使连续段上的变化率和跨空档的差商服从同一条微积分基本定理。接着求解一个一阶方程，便能看到一个连续增长率如何在跳跃时变成乘子。

## 正文

1. [读数有空档时怎样定义导数与积分](01_delta_differentiation_and_integration.md)。从紧时间尺度的前跳构造 $\Delta$ 导数与积分，证明积分恢复变化率和原函数唯一性。
2. [一阶方程怎样跨过连续段与跳跃](02_regressive_exponentials_and_first_order_equations.md)。用对数换算跳跃乘子，证明标量正回归方程的解及常数变易公式。

[习题解答](SOLUTIONS.md)涵盖连续段、孤立点、积聚点和有限跳跃的算例。

## 先修与出处

需要实数完备性、相对拓扑、实导数和有界 Borel 函数的 Lebesgue 积分。本册用非降的投影函数构造积分，调用 Lebesgue 积分的线性、单调性和有界函数在有限区间上的可积性。可从《测度与积分》第三、四章接入。

时间尺度微积分源于 Stefan Hilger, *Analysis on Measure Chains — A Unified Approach to Continuous and Discrete Calculus*, *Results in Mathematics* 18 (1990), 18–56。本册取 MSC2020 26E70 的实变量主线，在紧时间尺度上推导所用结果。[Hilger 原文](https://doi.org/10.1007/BF03323153) · [Bohner 与 Peterson 专著](https://link.springer.com/book/10.1007/978-1-4612-0201-1)

本书按 [CC BY-NC-ND 4.0](https://creativecommons.org/licenses/by-nc-nd/4.0/) 授权。
