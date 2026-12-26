# 正定矩阵的黎曼对称空间

把正定矩阵看成椭球的坐标数据，改换同一把坐标尺，矩阵和它的变化量就同时受到合同变换。借助逆矩阵，可以为这些变化量定义一种保持合同变换的内积。反演随后给出每个基点处的等距点对称，而矩阵指数把这些对称点之间的运动写成可直接计算的曲线。

本书选取 [MSC 2020 的 53C35 对称空间的微分几何](https://msc2020.org/MSC_2020.pdf#page=141)。先修为实对称矩阵谱定理、矩阵微分、逆函数定理和黎曼度量。《齐性空间的黎曼度量》介绍群作用与不变内积。《Finsler 几何》第三十六、三十七章用最大谱伸缩定义 Thompson 距离，本书在同一个矩阵锥上使用迹内积，考察它的黎曼联络和点对称。

## 正文

1. [在每个正定矩阵处作点对称](01_congruences_and_point_symmetries.md)。构造合同不变的迹度量，识别光滑商 $GL(n,\mathbb R)/O(n)$，并求反演及任意基点的点对称。
2. [用矩阵指数写出测地线](02_levi_civita_connection_and_geodesics.md)。由保度量与无挠条件得到联络及加速度方程，解初值与端点问题，再用二维矩阵算速度、弧长和反向运动。

两章各有五道练习及[详细解答](SOLUTIONS.md)。

## 参考与后续单元

- Moakher 的 §2.3、式 (2.6)–(2.7) 与随后的公式给出合同不变内积、弧长和矩阵指数的测地线。本书从两个联络条件直接推导微分方程，并计算所得轨道的弧长。[Maher Moakher, *A Differential Geometric Approach to the Geometric Mean of Symmetric Positive-Definite Matrices*, SIAM J. Matrix Anal. Appl., 2005, §2.3](https://sma.epfl.ch/lcvmwww/publications/data/articles/73/A_Differential_Geometric_Approach.pdf#page=5)

后续可研究截面曲率及全局距离，证明为何所得测地线段在全部分段光滑路径中最短。

许可协议采用 [CC BY-NC-ND 4.0](https://creativecommons.org/licenses/by-nc-nd/4.0/)。
