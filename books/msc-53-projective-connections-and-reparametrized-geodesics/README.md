# 射影联络与测地线换参

沿一条画在纸上的曲线行走，换一种计时方式，走过的点可以相同，速率却会改变。对仿射联络而言，这种改变会缩放原加速度，并添上一项沿速度方向的分量。因此，若两个联络给出的加速度之差总沿速度方向，就有希望让它们沿同样的曲线行进。本书把这个条件写成一个一形式，并用它计算不同联络的计时关系。

本书对应 [MSC 2020 的 53B10 射影联络](https://msc2020.org/MSC_2020.pdf#page=140)。先修为线性代数、流形切空间、联络与常微分方程的局部初值定理。《射影平面曲线》考察单条曲线的规范提升，《Finsler 几何》第九章构造 Klein 度量和交比距离，本书考察给定开集上整个联络的局部测地线族。

## 正文

1. [同样的轨迹允许不同的时钟](01_projective_equivalence_of_torsion_free_connections.md)。证明无挠联络差的代数判据，用迹恢复一形式，解出保持方向的局部重参数。
2. [从欧氏参数换到 Klein 弧参数](02_constant_one_forms_and_the_klein_connection.md)。计算常一形式所给的换参，再由双曲面切向投影推导 Klein 联络，沿弦积分得到单位速度参数。

两章各有五道练习及[详细解答](SOLUTIONS.md)。

## 参考与后续单元

- Eastwood 与 Matveev 在 §1 式 (1.1) 陈述射影等价联络的一形式公式。本书给出从逐方向的二次条件到该公式的代数证明，以及完整的正向换参计算。[Michael Eastwood and Vladimir Matveev, *Metric Connections in Projective Differential Geometry*, arXiv:0806.3998, §1](https://arxiv.org/pdf/0806.3998#page=2)
- Loustau 的命题 8.32 给出同一归一化双曲面坐标下的 Beltrami–Klein 内积。本书以切向投影计算联络差，并把所求的一形式代入重参数方程。[Brice Loustau, *Hyperbolic Geometry*, 命题 8.32](https://brice.loustau.eu/ressources/book.pdf#page=165)

后续可用差张量研究射影曲率及联络是否来自某个度量的判据。

许可协议采用 [CC BY-NC-ND 4.0](https://creativecommons.org/licenses/by-nc-nd/4.0/)。
