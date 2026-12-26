# 平面运动几何

在一块薄板上标出两点，想把它们送到桌面上的两个指定位置。先将一处标记对齐，薄板还能绕它转动。再指定第二处标记，原来的自由度可能恰好消失，也可能出现两个要求无法同时满足的情况。本书将一个平面保向等距变换表示成实射影空间中的一个点，使这些点位要求成为可直接求交的直线。

本书处理 [MSC 2020 的 51J15](https://msc2020.org/MSC_2020.pdf#page=135) 中的平面运动空间。读者需要熟悉复数、欧氏内积和实线性子空间。射影点及其关联的基础约定可对照《仿射与射影几何》第二章。这里的一个运动是固定的保向等距变换，轨迹和速度需要额外指定时间参数。

## 正文

1. [平面保向等距变换的复数坐标](01_direct_isometries_of_the_plane.md)。由距离恢复线性部分，计算运动的复合、逆和旋转中心。
2. [把点对应写成运动空间中的直线](02_blaschke_grunwald_kinematic_mapping.md)。建立 Blaschke–Grünwald 映射，分类点对应直线与固定旋转因子的运动线。

每章五道练习均可跳转到[详细解答](SOLUTIONS.md)。

## 坐标来源与后续单元

第二章给出实线性坐标变换，将本书的 $(u,v)$ 写法与 Havlicek 讲义第 5 至 7 张幻灯片的旋转、平移和删线模型对齐。运动映射的双射及其直线关联均在书内证明。[Hans Havlicek，*Parallelisms and Algebras: A Tribute to Silvia Pianta*，Brescia，2022 年 4 月 8 日](https://www.geometrie.tuwien.ac.at/havlicek/slides/bresciapianta2022.pdf#page=5)

后续可从两个刚体位置之间的插值与约束族出发，研究连续运动的射影曲线，再引入平面瞬时运动以及空间运动映射。现有章节只需要静态的点对应。

许可协议采用 [CC BY-NC-ND 4.0](https://creativecommons.org/licenses/by-nc-nd/4.0/)。
