# 稳健参数设计

同一个控制设定，在不同噪声条件下会给出不同响应。若两个设定的平均表现一样，噪声引起的摆动仍可能相差很多。稳健参数设计先区分可选择的设定与运行中的噪声，再用这一区分决定实验要估哪些效应、什么设定能降低对目标的平方偏差。

本书对应 MSC2020 的 62K25。前两章使用有限概率、线性代数和基本试验设计。二次响应面的局部优化和实验信息分别见《试验设计》的[第十四章](https://github.com/glenzli/math-library/blob/30e67305af06bad276e334e89dfead9a3ecbdbea/books/design-of-experiments/14_quadratic_response_surfaces_and_local_optimization.md)与[第十八章](https://github.com/glenzli/math-library/blob/30e67305af06bad276e334e89dfead9a3ecbdbea/books/design-of-experiments/18_information_and_d_g_equivalence.md)。

## 正文

1. [第一章　把控制设置和噪声水平交叉起来](01_crossed_control_noise_designs.md)
2. [第二章　噪声的协方差怎样改变最优设置](02_moment_risk_and_robust_settings.md)

[习题解答](SOLUTIONS.md)与两章各五道习题配对。

## 后续阅读路线

3. 交叉设计的缩减。检查分部设计在噪声交互上的别名及可估性。
4. 用少量重复估计离散程度。区分试验误差、运行噪声与控制设定相关的方差。
5. 均值与离散的响应面。用同一个目标损失合成两类模型，并追踪估计误差。
6. 多个噪声情景。比较给定的噪声分布、有限情景和分布误设下的目标。
7. 选择后的检验。把用于选定设置的试验与用于验证风险下降的试验区分开来。

交叉的内外阵列可见 NIST 手册的参数设计部分。本书用明示的运行噪声模型推导均值、方差和目标损失。[NIST/SEMATECH Engineering Statistics Handbook, §5.5.6](https://www.itl.nist.gov/div898/handbook/pri/section5/pri56.htm)
