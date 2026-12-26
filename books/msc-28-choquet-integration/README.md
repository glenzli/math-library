# 单调容量与 Choquet 积分

给每个事件一个权重，规定大事件的权重至少等于其中的小事件，并把全集归一化为一。这样的赋值允许两个不交事件合在一起时出现额外的增益或折减。Choquet 积分通过各个阈值的层集给函数计分。在有限空间中可直接排序计算，在一般可测空间中则要区分一致逼近、单调序列与有向族的行为。

## 正文

1. [只知道各层阈值的权重，怎样给整个函数计分](01_finite_capacities_and_comonotone_representation.md)。从有限容量出发构造有号函数的层集积分，证明共单调可加性及其表征。
2. [容量对集合的连续性怎样变成积分的收敛](02_choquet_convergence_on_measurable_spaces.md)。通过简单函数过渡到一般可测空间，证明可数单调收敛与容量连续性的对应关系。

[习题解答](SOLUTIONS.md)包含有限算例、共轭容量、概率畸变及收敛反例。

## 先修与出处

需要可测函数、简单函数及实直线上的 Lebesgue 积分。第二章使用单调收敛、控制收敛和非负积测度上的 Tonelli 定理，见《测度与积分》第五至第七章。

单调容量的原始来源见 Gustave Choquet, *Theory of capacities*, *Annales de l’Institut Fourier* 5 (1954), 131–295。共单调积分表征见 David Schmeidler, *Integral representation without additivity*, *Proceedings of the American Mathematical Society* 97 (1986), 255–261。本册取 MSC2020 28E10 的归一化非加性测度入门范围。[Choquet 原文](https://www.numdam.org/articles/10.5802/aif.53/) · [Schmeidler 原文](https://doi.org/10.1090/S0002-9939-1986-0835875-8)

本书按 [CC BY-NC-ND 4.0](https://creativecommons.org/licenses/by-nc-nd/4.0/) 授权。
