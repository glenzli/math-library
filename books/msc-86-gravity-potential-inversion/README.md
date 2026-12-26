# 薄层重力势与反演

埋藏薄层中的短波密度起伏，在上方数据里会比长波衰减得更快。即便精确知道同侧的全部外部场，源深度也可能无法唯一确定。本书从 Poisson 方程的薄层跳跃出发，求外场的 Fourier 系数，构造等效源，再为定深模型的有噪反演证明匹配的对数误差阶。

本书使用水平周期、竖直平直的无量纲模型，所有例子都是合成的零平均密度异常。读者需要 Fourier 级数、常微分方程和 $L^2$ 范数，第一章在计算中引入薄层的 Dirac 源。球面上按球谐次数分解的相邻模型可见《球壳地磁势的数学》。

## 正文

1. [埋藏薄层怎样把密度图变成上方的重力数据](01_periodic_mass_sheet_and_upward_continuation.md)。用导数跳跃求薄层位势，解释角波数怎样控制高度延拓的衰减。
2. [什么条件下能唯一找回薄层，什么条件下会有等效源](02_exact_single_sheet_and_equivalent_sources.md)。刻画定深反算的像空间，构造不同深度、不同层数组合在同侧给出相同场的例子。
3. [截断反算误差为什么只按对数下降](03_truncated_inversion_and_logarithmic_rate.md)。分别估计噪声放大与先验尾项，给出 Sobolev 先验下的可达误差以及任意反算规则的最坏情形下界。

[习题解答](SOLUTIONS.md)

## 延伸阅读

- 分层源的 Fourier 域建模。[Richard J. Blakely，Fourier-Domain Modeling](https://www.cambridge.org/core/books/abs/potential-theory-in-gravity-and-magnetic-applications/fourierdomain-modeling/20531FA1E71170D86F0452118FB28C9B)
- 重力势场与高度延拓的谱方程。[UC San Diego，重力势场讲义，第 3 页](https://topex.ucsd.edu/geodynamics/15gravity2_1.pdf#page=3)
- 势场与地球物理反问题的主题编号为 86A20 和 86A22。[MSC2020，第 206 页](https://msc2020.org/MSC_2020.pdf#page=206)

书稿采用 [CC BY-NC-ND 4.0](https://creativecommons.org/licenses/by-nc-nd/4.0/) 许可。
