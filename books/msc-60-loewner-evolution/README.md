# 弦 Loewner 演化

从上半平面的实轴出发，向上切出一段竖直裂缝。裂缝外的区域可以由一个归一化的共形映射送回上半平面。随时间改变裂缝对应的实轴位置，就得到由实函数驱动的共形流。本册先建立连续驱动的弦 Loewner 方程，再用布朗驱动研究流的缩放和一个固定边界点的首次碰撞。

## 正文

1. [第一章　在上半平面解由实函数驱动的方程](01_chordal_loewner_ode.md)。构造最大解域，证明共形映射把该域送满上半平面，并计算无穷远归一化与竖直裂缝。
2. [第二章　布朗驱动怎样改变边界点的命运](02_brownian_driving_and_boundary_collision.md)。证明缩放和确定时刻的重心移动，用局部随机微分方程建立固定实标记的碰撞阈值。

[习题解答](SOLUTIONS.md)

## 先修与接续

第一章使用常微分方程的积分形式和复导数，局部存在性直接由逐次逼近证明。复导数可先读《复分析》的[复平面与全纯导数](https://github.com/glenzli/math-library/blob/be7a4444c4a6a83aed3e98e295687dd8ae78b1ad/books/complex-analysis/01_complex_plane_and_holomorphic_derivative.md)。第二章使用布朗独立增量与连续 Itô 过程的停止计算，分别可从《随机微积分》的[简单被积过程与 Itô 等距](https://github.com/glenzli/math-library/blob/be7a4444c4a6a83aed3e98e295687dd8ae78b1ad/books/stochastic-calculus/01_introduction_to_stochastic_calculus.md)及[连续 Itô 过程的伊藤公式](https://github.com/glenzli/math-library/blob/be7a4444c4a6a83aed3e98e295687dd8ae78b1ad/books/stochastic-calculus/07_ito_formula_for_continuous_ito_processes.md)进入。

本册是 MSC 60J67 随机 Loewner 演化的弦流入口。后续研究可以从解域如何由连续轨迹生成，接到轨迹几何和二维离散模型的共形缩放极限。[MSC2020 分类表](https://zbmath.org/static/msc2020.pdf#page=162) · [Schramm，Scaling Limits of Loop-Erased Random Walks and Uniform Spanning Trees](https://arxiv.org/abs/math/9904022)
