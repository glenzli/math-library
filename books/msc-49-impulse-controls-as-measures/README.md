# 脉冲控制的测度模型与时间网格

给一个库存量安排补充或调拨时，改变库存可以发生在单个时刻。若只允许连续速率，就可能只能无限逼近最优时机；若手头只有固定的时间网格，新的问题则是怎样挪动这些时刻而不动最终库存。本册研究有界时段上的标量累积模型，调拨费用与绝对数量成正比，可以正向也可以反向。它不涉及固定启动费、一般状态相依动力学或带上界的速率。

1. [允许瞬时调拨后，为什么最小值可取到](01_measure_controls_cumulative_paths_and_existence.md)：用有符号测度记录正负脉冲，证明累积轨迹的 $L^1$ 连续性，再用全变差下半连续性取得最优解。
2. [把脉冲挪到网格，终点不变而代价怎样变](02_endpoint_preserving_grid_and_sharp_value_error.md)：推导端点保持的时间离散化、最优值误差，以及不能普遍优于一阶的跟踪例子。

[习题解答](SOLUTIONS.md)

预备知识：Lebesgue 积分、有符号测度的全变差，以及 [Riesz–Markov 表示](https://github.com/glenzli/math-library/blob/d6a6ffaca01b40de390cdb77c45badd0a67a81fa/books/measure-and-integration/13_radon_measures_and_riesz_markov.md)。已有[确定性最优控制的 Euler–Bellman 网格](https://github.com/glenzli/math-library/blob/d6a6ffaca01b40de390cdb77c45badd0a67a81fa/books/msc-49-deterministic-optimal-control/05_time_discretization_and_euler_bellman.md)离散化的是普通控制和 ODE 演化；这里不离散 ODE，而是移动任意有限测度的质量。对应 [MSC 2020](https://msc2020.org/MSC_2020.pdf#page=132) 的 49N25（脉冲最优控制）与 49M25（最优控制的离散逼近）。

书稿采用 [CC BY-NC-ND 4.0](https://creativecommons.org/licenses/by-nc-nd/4.0/) 许可。
