# 化学反应网络的数学

一个有向反应图同时记录介质组分的净变化和反应复合物之间的通量。哪些线性组合会沿轨迹守恒，某个坐标何时会从零开始增加，给定一类初始状态后又能有几个正平衡？本册以有限质量作用网络回答这些问题，算例使用抽象物种和无量纲浓度。

读者需掌握初等线性代数、多变量微积分和常微分方程初值问题。第一章用计量矩阵组织非负动力学，第二章把单分子网络的矩阵指数读成有向路径，第三章从节点收支推导熵耗散及相容类中的正平衡。对应 MSC2020 的 92E20。 [分类原表](https://msc2020.org/MSC_2020.pdf#page=214)

## 正文

1. [从反应图到非负动力学](01_reaction_graph_and_invariant_states.md)
2. [有向路径、矩阵正性与单分子平衡](02_monomolecular_graphs_and_positive_equilibria.md)
3. [复合平衡与熵耗散](03_complex_balance_and_entropy.md)

[习题解答](SOLUTIONS.md)

## 来源

- 第一章调用多项式向量场的局部初值存在唯一性，使用 Picard–Lindelöf 定理的有限维形式。参见 Gerald Teschl，*Ordinary Differential Equations and Dynamical Systems*，AMS，2012，§2.2，定理 2.2。非负性与有界轨迹的延拓在本册中证明。 [作者公开稿](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=49)
- 第三章的质量作用模型、复合平衡和熵型函数的经典来源是 Fritz Horn 与 Roy Jackson，*General Mass Action Kinetics*，*Archive for Rational Mechanics and Analysis* 47，1972，81–116 页。正文对所用耗散恒等式和平衡唯一性给出独立推导。 [原论文](https://doi.org/10.1007/BF00251225)

## 许可

本册采用 [CC BY-NC-ND 4.0](https://creativecommons.org/licenses/by-nc-nd/4.0/)。
