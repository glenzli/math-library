# 随机 Volterra 方程

一次噪声在进入系统之后，可以在很长一段时间里继续影响读数。用间隔核描述这种影响，既能算出旧噪声和新读数的相关性，也能把状态反馈写进积分方程。本册从确定性核的布朗卷积开始，逐步得到状态相关方程的均方适定性和核近似误差。

## 正文

1. [过去的噪声怎样继续影响现在](01_stochastic_convolution_and_memory.md)。由 Itô 等距算出协方差，证明幂次核的均方增量阶及 Hölder 连续版本。
2. [当过去的状态也改变噪声权重](02_mean_square_wellposedness.md)。构造可预测代表，用指数权重证明有限时域的存在与唯一性，并核算核近似导致的解误差。

两章各五道配对习题，见[习题解答](SOLUTIONS.md)。

## 先修与出处

读者需要 $L^p$ 空间、布朗运动、过滤与 Itô 积分。第一章列出所用的 Itô 等距及其适用条件，后续推导只用等距、可预测积分的零均值和适应性。[MIT 随机积分讲义](https://ocw.mit.edu/courses/18-642-topics-in-mathematics-with-applications-in-finance-fall-2024/mit18_642_f24_lec19_1.pdf#page=49)

主题属于 MSC2020 的随机积分方程 45R05。第二章的核稳定性估计也给出了积分方程解的理论近似入口。[MSC2020 分类表](https://msc2020.org/MSC_2020.pdf#page=118)

本书按 [CC BY-NC-ND 4.0](https://creativecommons.org/licenses/by-nc-nd/4.0/) 授权。
