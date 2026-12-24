# 第三十九章　怎样让体积与极体积相乘以后，不再偏爱任何坐标轴

把一只正方形拉成长方形，原体积可以变大，极体积会按倒数比例缩小。两者相乘以后，拉伸就从答案中消失。若原点也交给上一章的极小规则，便可以公平比较不同形状。对单纯形，连原点放偏时增加多少都能算成一条简单的重心坐标公式。

**先修。** [Santaló 点](38_polar_volume_variation_and_santalo_point.md)、单纯形体积与秩一行列式公式。

## 39.1　先选原点，再把互反的伸缩抵消

定义

$$
\mathcal P(K)=\operatorname{vol}_d(K)\,
\operatorname{vol}_d((K-s(K))^\circ).
$$

若 $T(z)=Az+b$ 为可逆仿射变换，上一章给 $s(T(K))=T(s(K))$，且相应极体通过 $A^{-\mathsf T}$ 送过去。第一个因子乘 $|\det A|$，第二个乘其倒数，所以 $\mathcal P(T(K))=\mathcal P(K)$。这使我们可以先在标准坐标系计算再搬回原图；它不意味着所有不同形状的体积积都一样。

## 39.2　单纯形中的任意原点都有一条精确公式

在 $\Delta=\operatorname{conv}(0,e_1,\ldots,e_d)$ 内，写 $x_i=b_i>0$（$i\ge1$）及 $b_0=1-\sum_{i=1}^db_i>0$。$b_0,\ldots,b_d$ 是 $x$ 的重心坐标。极体 $Q_x=(\Delta-x)^\circ$ 有 $d+1$ 个顶点

$$
y_0=\frac{\mathbf 1}{b_0},\qquad
y_j=-\frac{e_j}{b_j}\quad (1\le j\le d).
$$

验算时对每个 $i$ 看原顶点 $v_i$ 对应的不等式 $\langle y,v_i-x\rangle\le1$。$y_0$ 恰取等在所有 $i\ge1$，$y_j$ 恰取等在所有 $i\ne j$，且漏掉的那一条严格成立。这些点确实给全了极体：在任何极点至少需要 $d$ 条独立活跃约束，否则还可沿共同核向两边小幅移动。所有 $d+1$ 条不能同时取等，因为按 $b_i$ 加权的左边是零，右边却为一。对恰好少一条的各组约束，逐个求解便是上面的 $y_j$。

从 $y_0$ 出发的列差组成矩阵

$$
M=-\left(\operatorname{diag}(b_1^{-1},\ldots,b_d^{-1})
+b_0^{-1}\mathbf1\mathbf1^{\mathsf T}\right).
$$

由秩一行列式公式，

$$
|\det M|=\left(\prod_{j=1}^d b_j^{-1}\right)
\left(1+\frac{\sum_{j=1}^db_j}{b_0}\right)=\frac1{b_0b_1\cdots b_d}.
$$

因此不仅最小值可算，任意内点都有

$$
\operatorname{vol}_d Q_x=\frac{1}{d!\,b_0b_1\cdots b_d}. \tag{39.1}
$$

由算术–几何平均，$b_0b_1\cdots b_d$ 以等权 $b_j=1/(d+1)$ 唯一最大。因此标准单纯形的 Santaló 点是顶点重心，仿射协变性把结论带到任意单纯形。再乘上 $\operatorname{vol}_d\Delta=1/d!$：

$$
\boxed{\mathcal P(\text{$d$ 维单纯形})=\frac{(d+1)^{d+1}}{(d!)^2}.} \tag{39.2}
$$

从极体重心也能复核：在等权点，极顶点是 $(d+1)\mathbf1$ 和 $-(d+1)e_j$，它们之和为零，故极单纯形的重心确为零。

## 39.3　平行多面体和椭球给出两种不同的基准

对 $[-1,1]^d$，对称中心零就是 Santaló 点；其极体为 $\sum_{i=1}^d|y_i|\le1$，因为原立方体上的最大配对是 $\sum_i|y_i|$。每个正交象限中是一只体积 $1/d!$ 的单纯形，故极体体积为 $2^d/d!$。原体积为 $2^d$，于是任意平行多面体的积是 $4^d/d!$。

单位球的极仍为单位球，故任意椭球的积为 $\kappa_d^2$。例如平面三角形、平行四边形、椭圆的积分别为 $27/4,8,\pi^2$。这些是仿射族内的精确计算；比较三个模型并不自动得到所有凸体上的极值定理。

## 习题

[查看本章题解](SOLUTIONS.md#第三十九章)

<div data-mb-exercise="ch39-ex01">

**练习 39.1。** 标准三角形的极小极体面积是多少？说明任意三角形的体积积都为同一个数。

</div>

<div data-mb-exercise="ch39-ex02">

**练习 39.2。** 在标准三角形取 $x=(1/2,1/4)$。写出极三角形三个顶点、面积，以及未把原点最优化时的面积积。

</div>

<div data-mb-exercise="ch39-ex03">

**练习 39.3。** 求三维四面体、平行六面体、椭球的体积积。按数值从小到大排列。

</div>

<div data-mb-exercise="ch39-ex04">

**练习 39.4。** 顶点为 $(1,1),(4,2),(-1,3)$ 的三角形，求它的 Santaló 点、在该点取极后的面积和面积积。

</div>

<div data-mb-exercise="ch39-ex05">

**练习 39.5。** 在 $d\ge2$ 的标准单纯形里，让 $b_0=\varepsilon$，其余 $b_j=(1-\varepsilon)/d$。用 (39.1) 给出 $\varepsilon\downarrow0$ 时极体积的首项；再与两个坐标 $b_0=b_1=\varepsilon$、其余坐标等分 $1-2\varepsilon$ 的情形比较。

</div>
