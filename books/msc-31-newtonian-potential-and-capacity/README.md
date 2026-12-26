# 牛顿位势与容量

给半径 $R$ 的球均匀充电，从球外读取位势时，所有电荷看起来都集中在球心。从球内读取时，情况取决于电荷分布在球面还是整个球体上。这个差别会导向一个变分问题：允许单位电荷分布在任意紧集上，分布能否达到最低相互作用能量，最低值又给出集合的什么信息？

## 正文

1. [球面平均怎样辨认点源](01_newtonian_kernel_and_spherical_means.md)。用小球通量归一化 $-\Delta$ 的基本解，再用球壳平均计算有限非负源的位势。
2. [单位电荷怎样在紧集上取得最低能量](02_newtonian_energy_and_compact_set_capacity.md)。证明最低能量在正容量紧集上由唯一的平衡测度取得，计算球、球面及零容量集合的例子。

[习题解答](SOLUTIONS.md)随各章提供计算和证明。

## 先修与出处

读者需要多元微积分和有限 Borel 测度。第一章用 Gauss–Green 公式对球及球环上连续可微的向量场积分，并用极坐标分解球体体积积分。两项先修可查 Lawrence C. Evans, *Partial Differential Equations*, 第 2 版（AMS，2010）附录 C.2–C.3。[书目](https://books.google.com/books?id=Ott1EAAAQBAJ)

对两个有限 Borel 测度，非负可测核可以用 Tonelli 定理交换积分，绝对可积核可以用 Fubini 定理交换积分。书系中相应的先修为《测度与积分》第七、八章 `07_product_measures_and_tonelli.md`、`08_fubini_for_integrable_functions.md`，与第五章的单调收敛及第六章的控制收敛相接。这些积分工具用于第一章的源叠加和第二章的能量表示。

本册从欧氏空间 $d\ge 3$ 的经典位势出发，所属主题为 MSC2020 31B05、31B10、31B15。[MSC2020 第 39 页](https://www.impan.pl/wydawnictwa/dla-autorow/msc2020.pdf#page=39)

本书按 [CC BY-NC-ND 4.0](https://creativecommons.org/licenses/by-nc-nd/4.0/) 授权。
