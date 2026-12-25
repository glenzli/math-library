# 第二十八章　把矩阵旋到随机正交基里，对角线为什么会一起变动

要估算一个很大的对称矩阵的迹，可以选几个单位方向，读出它在这些方向上的二次型，再按维数放大。若这些方向各自独立，只有单个读数的方差需要算；若专门让它们彼此正交，就能减少重复读到同一个方向的可能。下面从随机基的一列开始算出二阶矩，再用“所有对角元的和永远不变”得到不同列的精确负协方差。

## 28.1 单列的平方坐标是归一化的 Gamma 变量

令 $A$ 是给定的 $n\times n$ 实对称或复 Hermitian 矩阵，特征值为 $\lambda_1,\ldots,\lambda_n$，$n\ge2$。取相应正交群或酉群上的 Haar 随机矩阵 $Q$，第 $i$ 列记为 $q_i$，读数
$$
 D_i=q_i^*Aq_i .
$$
对任一列，随机方向在相应单位球面均匀。将 $A$ 对角化后，这个均匀方向的分布不变；且可用独立同型高斯向量归一化产生。实标准正态平方除以 2 服从形状 $1/2$、速率 1 的 Gamma 律；复标准高斯（各实、虚部方差 $1/2$）的平方模服从形状 1、速率 1 的 Gamma 律。因此对单列有
$$
 D_i\ \stackrel{\rm law}=\sum_{j=1}^n\lambda_j W_j,\qquad
 W_j=\frac{G_j}{\sum_k G_k},\quad
 G_j\ \text{独立同服从 }\operatorname{Gamma}(\alpha,1),
 \tag{28.1}
$$
其中实情形 $\alpha=1/2$，复情形 $\alpha=1$。这只是一列的分布表示，不意味着可用独立的 Gamma 样本同时生成实际正交基的每一列。

为求权重矩，设 $S=\sum_jG_j$，以 $G_j=SW_j$ 变元，$\sum_jW_j=1$。雅可比为 $S^{n-1}$，故联合密度分成 $S^{n\alpha-1}e^{-S}$ 与 $\prod_jW_j^{\alpha-1}$ 的乘积。于是 $W$ 服从对称 Dirichlet 律，且与 $S\sim\operatorname{Gamma}(n\alpha,1)$ 独立。由 $G_j=SW_j$ 与 Gamma 二阶矩分解，
$$
 \mathbb EW_j=\frac1n,\qquad
 \mathbb EW_j^2=\frac{\alpha(\alpha+1)}{n\alpha(n\alpha+1)},\qquad
 \mathbb EW_jW_k=\frac{\alpha^2}{n\alpha(n\alpha+1)}\quad(j\ne k).
 \tag{28.2}
$$

## 28.2 单列方差加上迹约束，给出列间协方差

记 $\bar\lambda=(1/n)\sum_j\lambda_j$、$s^2=\sum_j(\lambda_j-\bar\lambda)^2$。

**命题 28.1（Haar 对角元的二阶矩）。** 任一 $i$ 有
$$
 \mathbb ED_i=\bar\lambda,\qquad
 V:=\operatorname{Var}(D_i)=\frac{s^2}{n(n\alpha+1)} .
 \tag{28.3}
$$
若 $i\ne j$，则 $\operatorname{Cov}(D_i,D_j)=-V/(n-1)$。

**证明。** 对（28.1）取均值，用（28.2）得第一式。将每个特征值减去 $\bar\lambda$；设差为 $a_j$，则 $\sum_j a_j=0$，所以 $\sum_{j\ne k}a_ja_k=-\sum_j a_j^2$。平方展开后，对角权重矩和非对角权重矩相减，恰留下 $s^2/[n(n\alpha+1)]$。不同列在共同随机基下可交换，因为 Haar 律在右乘置换矩阵后不变，所以所有不同列的协方差相同。由 $\sum_iD_i=\operatorname{tr}A$ 恒定，展开该总和的方差 $0=nV+n(n-1)\operatorname{Cov}(D_1,D_2)$ 即得结论。

实、复二阶矩不是一个公式里的同一个数。对相同光谱，实向量方向的方差是 $2s^2/[n(n+2)]$，复方向的方差是 $s^2/[n(n+1)]$；应先说明用的是哪类随机方向。

## 28.3 用一组正交探测估计迹

取前 $k$ 列，$1\le k\le n$，用 $\widehat\tau=(n/k)\sum_{i=1}^kD_i$ 估 $\operatorname{tr}A$。它无偏，且
$$
 \operatorname{Var}(\widehat\tau)
  =\frac{n^2}{k}V\frac{n-k}{n-1}.
 \tag{28.4}
$$
因为将命题中的 $k$ 个方差和 $k(k-1)$ 个协方差相加，得到总和的方差为 $kV(n-k)/(n-1)$。若改为 $k$ 个独立均匀方向（不要求正交），估计仍无偏，但方差为 $n^2V/k$，最后一个比例因子不见了。若 $s^2>0$，正交化在 $k>1$ 时严格改善方差；当 $k=n$ 时恢复迹的精确值。

这种对比只说了用同样多的二次型读数能得到的方差，并没有把构造正交方向的计算成本算进去。下一章还要问：当维数增长时，单个读数是否会变成正态？答案不仅依赖这些二阶矩，还取决于光谱能量是否被少数特征值占据。

## 习题

<div data-mb-exercise="ch28-ex01">

**练习 28.1。** 复情形 $A=\operatorname{diag}(1,4,7)$。求一个对角读数的均值、方差以及两不同列读数的协方差。

</div>

<div data-mb-exercise="ch28-ex02">

**练习 28.2。** 实情形 $A=\operatorname{diag}(1,1,0,0)$。给出 $V$ 与列间协方差，并比较如果误用复方向公式会得到什么。

</div>

<div data-mb-exercise="ch28-ex03">

**练习 28.3。** 迹估计用 $n=5$ 中的 $k=2$ 个方向。假定 $s^2>0$，用正交的两列相对独立的两方向，方差比是多少？若改为 $k=5$ 呢？

</div>

<div data-mb-exercise="ch28-ex04">

**练习 28.4。** 证明 $V=0$ 恰在 $A$ 为标量乘单位阵时成立。此时为何将任何一列对角读数乘以维数，都能给出精确的迹？

</div>

<div data-mb-exercise="ch28-ex05">

**练习 28.5。** 若 $A$ 是秩 $r$ 的正交投影，$0<r<n$，利用（28.1）给出 $D_i$ 的 Beta 分布参数，并核对其均值与方差吻合（28.3）。

</div>
