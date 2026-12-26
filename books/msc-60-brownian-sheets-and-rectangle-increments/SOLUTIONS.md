# 习题解答

## 第一章　高斯面积与矩形增量

<div data-mb-solution="sheet-01-01-answer" data-mb-for="sheet-01-01">

**解 1.1。** $A$ 的面积为 $3/8$，$C$ 的面积为 $1/4$。交集是 $(1/2,3/4]\times(1/4,1/2]$，面积为 $1/16$。这三个面积依次是两个方差和协方差。相关系数为 $(1/16)/\sqrt{(3/8)(1/4)}=1/(2\sqrt 6)$。若仅共享一条边，交集面积为零，协方差也为零。两个增量联合高斯，故此时独立。

</div>

<div data-mb-solution="sheet-01-02-answer" data-mb-for="sheet-01-02">

**解 1.2。** 读数之差是条带 $(1/4,3/4]\times(0,1/2]$ 的增量，面积为 $1/4$，所以服从 $N(0,1/4)$。原有读数来自 $(0,1/4]\times(0,1/2]$，方差为 $1/8$。两个矩形的交集面积为零，故这两个联合高斯量独立。

</div>

<div data-mb-solution="sheet-01-03-answer" data-mb-for="sheet-01-03">

**解 1.3。** 由两个布朗运动独立及其零均值，$C$ 的均值为零，且

$$
\operatorname{Cov}(C(s,t),C(u,v))
=\mathbb E[U(s)U(u)]\,\mathbb E[V(t)V(v)]
=(s\wedge u)(t\wedge v).
$$

另一方面，$\mathbb E[C(1/2,1)^4]=3(1/2)^2\cdot3=9/4$。布朗面的对应边际为 $N(0,1/2)$，四阶矩为 $3(1/2)^2=3/4$。两者的协方差函数相同，但该点的分布不同。

</div>

<div data-mb-solution="sheet-01-04-answer" data-mb-for="sheet-01-04">

**解 1.4。** 四个增量独立且方差均为 $1/4$，故 $T=\sum_iZ_i$ 方差为一。令 $E_i=Z_i-T/4$，则 $\operatorname{Cov}(E_i,T)=1/4-1/4=0$。向量 $E$ 与 $T$ 联合高斯，所以 $E$ 独立于 $T$。由 $Z=E+(T/4)\mathbf 1$，给定 $T=b$ 的条件均值为 $(b/4)\mathbf 1$，条件协方差为

$$
\operatorname{Cov}(E)=\tfrac14 I_4-\tfrac1{16}\mathbf 1\mathbf 1^\top.
$$

独立表示给出了对每个 $b$ 都可采用的正则条件分布版本。矩阵在 $\mathbf 1$ 方向为零，与给定总和一致。

</div>

<div data-mb-solution="sheet-01-05-answer" data-mb-for="sheet-01-05">

**解 1.5。** 这条路径上的起点矩形依次嵌套，面积时钟是 $q(r)=r^3$，指定增量的方差为 $q(1)-q(1/2)=7/8$。另外两个起点矩形均有面积 $1/2$，交集面积为 $1/4$。若两个读数都来自同一布朗运动在时刻 $1/2$ 的值，它们的协方差便为 $1/2$。实际协方差为 $1/4$，排除了这种表示。

</div>

## 第二章　二进网格上的连续版本与矩形平方变差

<div data-mb-solution="sheet-02-01-answer" data-mb-for="sheet-02-01">

**解 2.1。** 水平边在每条水平线上有 $2^m$ 条，共有 $2^m+1$ 条这样的线。竖直边同数，因此两类的总数为 $2\cdot 2^m(2^m+1)\le 4\cdot4^m$。每条邻边的方差至多为 $2^{-m}$，故取 $\alpha=1/4$ 时，两侧高斯尾界和并合界给出

$$
\mathbb P\left(\max_{\text{第 }m\text{ 层邻边}}|\Delta B|>2^{-m/4}\right)
\le 8\cdot4^m\exp(-2^{m/2}/2).
$$

由于 $2^{m/2}/m\to\infty$，充分大的 $m$ 满足 $2^{m/2}/2\ge m\log 8$。此时右端至多为 $8\cdot2^{-m}$，所以级数收敛。

</div>

<div data-mb-solution="sheet-02-02-answer" data-mb-for="sheet-02-02">

**解 2.2。** 由粗层进入细层时，向下舍入在每个坐标要么停在原来的点，要么增加一个细层步长。先走水平边再走竖直边，至多走两条细层邻边。对距离 $r>0$ 的两点，选 $h_{m+1}<r\le h_m$。按（2.3），两条舍入路径的细化代价各至多为 $2C_\alpha\sum_{\ell=m+1}^\infty h_\ell^\alpha$，两点粗层读数之差至多为 $2C_\alpha h_m^\alpha$。于是

$$
K_\alpha/C_\alpha\le 2^\alpha\left(2+\frac{4}{2^\alpha-1}\right),
$$

其中用了 $h_m<2r$。若 $C_\alpha=0$，所有网格读数相同，可直接取 $K_\alpha=0$。

</div>

<div data-mb-solution="sheet-02-03-answer" data-mb-for="sheet-02-03">

**解 2.3。** 十二个单元的面积都是 $(1/2)(3/4)/12=1/32$，其增量为独立的 $N(0,1/32)$。平方和服从 $(1/32)\chi^2_{12}$，期望为 $12/32=3/8$，方差为 $24/32^2=3/128$。

</div>

<div data-mb-solution="sheet-02-04-answer" data-mb-for="sheet-02-04">

**解 2.4。** 写 $a_i$ 为单元面积，舍去面积为零的项后，$Q$ 与 $\sum_i a_iG_i^2$ 同分布，其中 $G_i$ 独立标准正态。于是 $\mathbb E Q=\sum_i a_i=1$，且

$$
\operatorname{Var}Q=2\sum_i a_i^2\le 2(\max_i a_i)\sum_i a_i=2\max_i a_i.
$$

对一列网格，若最大单元面积趋零，则 $\mathbb E|Q-1|^2\to0$。若这些最大面积构成可求和的序列，对每个固定正的有理数 $\varepsilon$，Chebyshev 不等式给出 $\sum_m\mathbb P(|Q_m-1|>\varepsilon)<\infty$。第一 Borel–Cantelli 引理和可数交集给出几乎必然收敛。

</div>

<div data-mb-solution="sheet-02-05-answer" data-mb-for="sheet-02-05">

**解 2.5。** 固定切片上一层的 $2^m$ 个相邻增量对应互不重叠的条带，面积均为 $t_0/2^m$。取各层所有网格值与原版相同的可数交集，平方和的期望为 $t_0$，方差为 $2t_0^2/2^m$。Chebyshev 不等式和第一 Borel–Cantelli 引理给出几乎必然极限 $t_0$。在这个概率一事件上，若某个 $\alpha>1/2$ 的全局 Hölder 界以常数 $C<\infty$ 成立，则平方和至多为 $2^m C^2 2^{-2m\alpha}$，随 $m$ 趋零，与 $t_0>0$ 矛盾。这个论证在每条有上述极限的路径上同时排除所有 $\alpha>1/2$。

</div>
