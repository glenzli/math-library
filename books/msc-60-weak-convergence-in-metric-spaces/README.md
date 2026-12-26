# 度量空间中的弱收敛

分布函数擅长回答实轴上的门槛问题。随机向量、整条连续轨迹和无限维随机元也有概率律，但这些空间通常没有可用的全序。弱收敛改用连续观测来比较概率律。接着要问的是，哪些事件的概率也能取极限，以及在没有候选极限时，什么能保证抽出一列收敛的概率律。

本书对应 MSC2020 的 60B10。前两章使用基本测度积分和度量空间知识，其中包括单调性、控制收敛、Tonelli 定理和有限测度的生成族唯一性。实轴上的分布函数可对照《概率论与数理统计》的[第八章](https://github.com/glenzli/math-library/blob/58f990651c769781763c33bc0cd4f902097c3df8/books/probability-and-statistics/08_distribution_functions_and_weak_convergence.md)。当空间有 Hilbert 投影结构时，还可用《无限维概率》的[第七章](https://github.com/glenzli/math-library/blob/58f990651c769781763c33bc0cd4f902097c3df8/books/infinite-dimensional-probability/07_projection_tightness_and_weak_convergence.md)把紧性写成坐标尾部的条件。

## 正文

1. [第一章　连续观测怎样控制事件概率](01_portmanteau_and_continuity_sets.md)
2. [第二章　共同的紧集怎样给出收敛子列](02_tightness_and_sequential_prokhorov.md)

[习题解答](SOLUTIONS.md)与两章各五道习题配对。

## 后续阅读路线

3. 概率律之间的距离。比较有界 Lipschitz 距离与 Prokhorov 距离，核对它们诱导的拓扑。
4. 测定类与有限维边缘。给出从少量观测识别候选律的条件，并分析有限维收敛何时不足。
5. 连续路径空间上的紧性。从一致有界和模连续性出发，把核对写成概率估计。
6. 耦合与弱收敛。比较同一空间上的几乎处处收敛、依概率收敛和只比较概率律的收敛。
7. 弱收敛与矩收敛。明确一致可积性如何补足无界观测所需的尾部控制。
8. 路径极限定理的一个实例。逐项连接有限维极限、紧性和极限律唯一性。

## 参考阅读

Billingsley 的第 1 章第 2 节讨论 Portmanteau 定理，第 5 节讨论 Prokhorov 定理。本书给出这些结论的序列形式，并用可数分割和区间编码证明可分完备度量空间上的弱收敛抽列结论。[Patrick Billingsley, Convergence of Probability Measures，第 2 版，1999，第 1 章](https://doi.org/10.1002/9780470316962.ch1)
