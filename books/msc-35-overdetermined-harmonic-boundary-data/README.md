# 调和圆环的外圈 Cauchy 问题

如果在圆环的外圈同时给出函数值和法向导数，每个 Fourier 模态都由这两个读数确定。向内继续时，有些模态会迅速放大。本书用精确的模态公式判定这两份数据何时能产生光滑解，再说明有内圈先验时，怎样控制恢复误差。

先修为极坐标微积分、线性常微分方程、Fourier 系数与 Hölder 不等式。书中明确给出 Parseval 恒等式的使用范围。

## 正文

1. [外圈的两份数据何时相容](01_outer_cauchy_data_and_exact_compatibility.md)推导每一频率的内向增长和衰减系数，给出闭圆环上的光滑可解条件。
2. [内圈先验、条件稳定与频率截断](02_conditional_stability_and_spectral_cutoff.md)证明内层的最优 Hölder 指数，定量估计截断时的数据误差与尾项误差。

[习题解答](SOLUTIONS.md)

分类入口为 35N25 的过定边值问题。[MSC 2020 分类](https://msc2020.de/MSC_2020.pdf#page=97)
