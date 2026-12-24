# 第二十八章　两张小协方差表真够用吗

分开拟合行和列的协方差能大幅省下参数，但一张位置表与一张时刻表的乘积，未必能描述某些位置只在特定时刻加剧的相关。本章问的是：有了多次独立重复观察，怎样量化全协方差比可分模型多拟合出来的程度？把协方差先取对数，原本非线性的乘积约束会变成一个线性空间；剔除行、列两边的变化，留下的那块正是检验所需的自由度。

## 28.1 先白化，再把两因子的变化拆开

设 [第二十七章](27_matrix_normal_flip_flop_and_geodesic_uniqueness.md)的维数 $p,q$ 固定，$N$ 趋于无穷。假设观测为独立中心高斯。原假设 $C_0=B_0\otimes A_0>0$。用 $C_0^{-1/2}=B_0^{-1/2}\otimes A_0^{-1/2}$ 白化数据，仍将可分模型映成可分模型；对两种模型的 $F_S$ 只加同一个行列式常数，所以似然比不改。以下在白化坐标中令 $C_0=I_d$。这是分析原假设的换坐标，不是要求先拿到未知的真实 $C_0$ 才能计算检验。

令 $\mathrm{Sym}_d$ 为实对称矩阵空间，内积 $\langle H,J\rangle=\operatorname{tr}(HJ)$。因为
$$
\log(B\otimes A)=I_q\otimes\log A+\log B\otimes I_p,
$$
可分协方差的对数空间恰为
$$
\mathcal T=\{I_q\otimes U+V\otimes I_p:U\in\mathrm{Sym}_p,\ V\in\mathrm{Sym}_q\}.
$$
反向由两个张量加项相互可交换，取指数就得到乘积。给 $U$ 加常数单位阵、给 $V$ 减同一常数，不改整个元素；这也是唯一的重复方向。因此 $\dim\mathcal T=p(p+1)/2+q(q+1)/2-1$。

## 28.2 多出来的拟合正是噪声沿其余方向的平方

**定理 28.1（固定维可分性似然比）。** 取 $S=N^{-1}\sum_i z_i z_i^\top$，令 $\widehat C_{\rm sep}$ 为可分极大似然估计，$S$ 为不加限制的极大似然估计。在可分原假设下，
$$
N\left[F_S(\widehat C_{\rm sep})-F_S(S)\right]\Rightarrow
\chi^2_{\nu},\qquad
\nu=\frac{d(d+1)}2-\frac{p(p+1)}2-\frac{q(q+1)}2+1.
$$
若 $p$ 或 $q$ 为一，则两模型相同，统计量为零，不需要进行检验。

**证明。** 对数坐标中，令 $G_N=\sqrt N(S-I_d)$，在 $C=e^{H/\sqrt N}$ 的有界 $H$ 上展开。因 $\log\det C=\operatorname{tr}(H)/\sqrt N$，而 $C^{-1}=I_d-H/\sqrt N+H^2/(2N)+O(N^{-3/2})$，所得是
$$
N[F_S(e^{H/\sqrt N})-F_S(I_d)]
   =-\langle G_N,H\rangle+\tfrac12\|H\|_F^2+o_p(1),
$$
余项在任意有界集上一致。两个拟合确实处在这种局部尺度：$S\to_p I_d$，一旦 $S$ 的最小特征值超过 $1/2$，第 27.1 定理中的谱下界给一个统一的紧次水平集。极小值不高于 $F_S(I_d)$，而 $F_{I_d}$ 唯一最优于 $I_d$，故两种拟合都趋于 $I_d$。在对数矩阵 $L$ 的小邻域内，$F_{I_d}(e^L)-F_{I_d}(I_d)\ge c\|L\|_F^2$（逐个特征值对 $l+e^{-l}-1$ 用 Taylor）。扰动项 $\operatorname{tr}[(S-I_d)(e^{-L}-I_d)]$ 绝对值不超过 $C\|S-I_d\|_F\|L\|_F$。拟合目标不增，故 $\|L\|_F=O_p(N^{-1/2})$。

二次式在全空间极小于 $H=G_N$，在 $\mathcal T$ 极小于 $H=P_{\mathcal T}G_N$。这两个候选本身有界于概率意义下，并沿指数映射分别可行。故分别用它们给实际最小值上界，再用二次式的极小值给下界，得到目标差为 $\frac12\|(I-P_{\mathcal T})G_N\|_F^2+o_p(1)$。最后由多元中央极限定理及高斯四阶矩，$\langle G_N,H\rangle,\langle G_N,J\rangle$ 的极限协方差为 $2\operatorname{tr}(HJ)$。在 $\mathcal T^\perp$ 的任一标准正交基中，极限是 $\nu$ 个独立的方差二的高斯量，因此一半平方范数正好是所给卡方。 $\square$

[Mitchell、Genton 与 Gumpertz 的可分性检验论文](https://doi.org/10.1016/j.jmva.2005.07.005)讨论重复阵列中的实际校准。这里的证明依赖固定网格维数、独立高斯重复和足够的样本维数，不能把自由度直接套到只有一张相关网格，或维数和重复数一起长的情况。

## 28.3 不用造出整个基，也能剔除行和列的方向

在按列堆叠的顺序将 $H$ 划为 $q\times q$ 块，每块为 $p\times p$。记 $M=\sum_a H_{aa}$、$L_{ab}=\operatorname{tr}(H_{ab})$，即分别对两边取偏迹。则
$$
P_{\mathcal T}H= I_q\otimes(M/q)+(L/p)\otimes I_p
                   -\frac{\operatorname{tr}H}{pq}I_d.
$$
前两项分别补回两类边际变化，但都包括了整体尺度一次，所以减去一份。严格地说，右侧属于 $\mathcal T$，并与 $H$ 有相同的两张偏迹；差的偏迹为零，与所有 $I_q\otimes U$、$V\otimes I_p$ 正交，故确为投影。

若考察在白化坐标中接近单位阵的替代 $C_N=e^{H_0/\sqrt N}$，它的数据可写为 $C_N^{1/2}$ 乘标准高斯向量。因此 $G_N$ 的极限改成原高斯矩阵加 $H_0$；前面的局部扩展和拟合界仍适用。似然比极限便是自由度 $\nu$、非中心参数 $\|(I-P_{\mathcal T})H_0\|_F^2/2$ 的非中心卡方。沿行表或列表单独变化的那部分，证据首先被可分拟合吸收，而不是被当成可分性的反例。

## 习题

[查看本章题解](SOLUTIONS.md#第二十八章)

<div data-mb-exercise="ch28-ex01">

**练习 28.1。** 求 $p=2,q=3$ 的不受限维数、可分维数及检验自由度。为什么不能只把两个协方差因子的参数数目直接相加？

</div>

<div data-mb-exercise="ch28-ex02">

**练习 28.2。** 令 $p=q=2,H=\operatorname{diag}(1,2,3,5)$。算其投影与残差的平方范数，并给出以此 $H$ 为局部替代方向时的非中心参数。

</div>

<div data-mb-exercise="ch28-ex03">

**练习 28.3。** 令 $p=q=2$，$J=\begin{pmatrix}0&-1\\1&0\end{pmatrix}$。证明 $J\otimes J$ 虽由两个反对称阵得到，却是 $\mathcal T^\perp$ 的一个非零对称方向。若局部方向为 $aJ\otimes J$，求非中心参数。

</div>

<div data-mb-exercise="ch28-ex04">

**练习 28.4。** 给定两个对称矩阵 $U,V$，比较局部协方差 $\exp[(I_q\otimes U+V\otimes I_p)/\sqrt N]$ 与 $I_d+(I_q\otimes U+V\otimes I_p)/\sqrt N$。哪一个保证可分？它们的似然比极限为何相同？

</div>

<div data-mb-exercise="ch28-ex05">

**练习 28.5。** 若高斯阵列向量有未知的共同均值，不再预先知道它是零，说明如何同时拟合均值并计算检验。证明固定维的卡方自由度不变。

</div>
