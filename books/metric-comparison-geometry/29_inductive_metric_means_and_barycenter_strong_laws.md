# 第二十九章　递推度量平均与重心强大数律

在直线上，加入第 $n$ 条数据，只要从旧均值朝新数据走 $1/n$，就得到全部数据的新均值。在有分叉的测地空间中可以照样定义这种递推，但它并不总是经验分布的重心，还可能记住数据读入的顺序。令人有用的是：当数据独立同分布时，两种平均最终仍到达同一个点。这个结论可以把平方矩下的定量界与仅一阶矩下的几乎必然收敛分开证明。

## 29.1　先写下普适的路径稳定性

沿用[第二十八章](28_cat_zero_first_moment_barycenters_and_renormalized_variance.md)的完备可分 $\operatorname{CAT}(0)$ 空间 $X$。写 $(1-t)x\oplus t y$ 表示从 $x$ 到 $y$ 的测地段上的比例点。给序列 $(x_i)$，定义
$$
s_1=x_1,\qquad s_n=(1-1/n)s_{n-1}\oplus(1/n)x_n.
\tag{29.1}
$$

**引理 29.1（逐步平均的样本稳定性）。** 若用另一列 $(y_i)$ 形成 $r_n$，则
$$
d(s_n,r_n)\le\frac1n\sum_{i=1}^n d(x_i,y_i).
\tag{29.2}
$$

**证明。** 两条测地线的同参数点之间的距离，至多是两对端点距离的同权平均：插入一条从第一条线的起点到第二条线终点的测地线，先用同起点三角比较，再用同终点三角比较并相加。用到（29.1），即有 $n d(s_n,r_n)\le(n-1)d(s_{n-1},r_{n-1})+d(x_n,y_n)$，从 $n=1$ 迭代可得。特别是把 $(y_i)$ 取为常值 $b$，能控制两个检查点之间离 $b$ 的距离增长。

## 29.2　二阶矩给出均方误差的精确量级

设 $(X_i)$ 独立同分布，公共分布为 $\mu$。记 $S_n$ 为（29.1）的随机递推平均，$\mathcal F_{n-1}$ 为由前 $n-1$ 个样本生成的 $\sigma$-代数。

**定理 29.2（二阶矩下的误差递推）。** 若 $\sigma^2=\int d(x,b_\mu)^2\,\mu(dx)<\infty$，则对 $n\ge2$，
$$
\mathbb E[d(S_n,b_\mu)^2\mid\mathcal F_{n-1}]
\le (1-1/n)^2d(S_{n-1},b_\mu)^2+\sigma^2/n^2.
\tag{29.3}
$$
因此 $\mathbb E d(S_n,b_\mu)^2\le\sigma^2/n$，且 $S_n\to b_\mu$ 几乎必然。

**证明。** 写 $b=b_\mu$。平方距离比较给
$$
d(S_n,b)^2\le
(1-1/n)d(S_{n-1},b)^2+\frac1n d(X_n,b)^2
-\frac1n(1-1/n)d(S_{n-1},X_n)^2 .
$$
各项可积，例如（29.2）以常值列 $b$ 作参照并用平方的凸性，控制 $\mathbb E d(S_n,b)^2$。独立性给 $\mathbb E[d(X_n,b)^2\mid\mathcal F_{n-1}]=\sigma^2$；固定过去时，由方差不等式（28.2）
$$
\mathbb E[d(S_{n-1},X_n)^2\mid\mathcal F_{n-1}]
\ge d(S_{n-1},b)^2+\sigma^2 .
$$
将其代到带负号的项，整理出（29.3）。取期望并乘 $n^2$，得到 $n^2\mathbb E d(S_n,b)^2\le (n-1)^2\mathbb E d(S_{n-1},b)^2+\sigma^2$。初值为 $\sigma^2$，故归纳得 $\sigma^2/n$。

为了几乎必然收敛，先取平方下标 $k^2$。由 Markov 不等式，$d(S_{k^2},b)>\varepsilon$ 的概率至多 $\sigma^2/(k^2\varepsilon^2)$，可求和；用 Borel–Cantelli 并对可数个 $\varepsilon$ 取交，得到 $S_{k^2}\to b$ 几乎必然。若 $k^2\le n<(k+1)^2$，从（29.2）的逐步估计出发，
$$
d(S_n,b)\le d(S_{k^2},b)+
\frac1{k^2}\sum_{i=k^2+1}^{(k+1)^2}d(X_i,b).
$$
由实值强大数律，$A_m/m\to\int d(x,b)\mu(dx)$，其中 $A_m=\sum_{i\le m}d(X_i,b)$。因为 $(k+1)^2/k^2\to1$，块增量 $(A_{(k+1)^2}-A_{k^2})/k^2$ 趋零。所以整个序列而非仅平方列收敛。递推平均的相关概率论背景见 [Sturm 关于非正曲率空间的原文](https://www.iam.uni-bonn.de/fileadmin/WT/Inhalt/people/Karl-Theodor_Sturm/papers/paper41.pdf)。

## 29.3　只有一阶矩，仍可得到两种强大数律

**定理 29.3（只用一阶矩）。** 若 $\mu$ 仅有一阶矩，则递推平均 $S_n$ 与经验重心 $b_{\widehat\mu_n}$（$\widehat\mu_n=n^{-1}\sum_{i\le n}\delta_{X_i}$）均几乎必然收敛于 $b_\mu$。

**证明。** 取含一个固定基点 $o$ 的可数稠密列。令 $Q_j$ 将任一点投到这列的前 $j$ 项中最近的一项，并列时取最前者。它是 Borel 映射，且 $d(x,Q_jx)\to0$ 并被 $d(x,o)$ 支配。因此
$$
\epsilon_j=\mathbb E\,d(X_1,Q_jX_1)\longrightarrow0.
$$
对每个固定 $j$，量化样本 $Q_jX_i$ 独立同分布且有限支撑；其边缘分布记作 $\mu_j$，其经验分布记作 $\widehat\mu_{j,n}$。其递推平均 $S_{j,n}$ 由定理 29.2 几乎必然趋于 $b_{\mu_j}$。由（29.2）和量化成本的实值强大数律，
$$
\limsup_{n\to\infty}d(S_n,S_{j,n})\le\epsilon_j
\quad\text{几乎必然}.
$$
由命题 28.2 的运输收缩，$d(b_{\mu_j},b_\mu)\le W_1(\mu_j,\mu)\le\epsilon_j$，最后一个界由把 $x$ 与 $Q_jx$ 配对给出。所有 $j$ 是可数的，在同一个满测事件上让 $j\to\infty$，便得递推平均的结论。

对于经验重心，同一对样本配对给 $W_1(\widehat\mu_n,\widehat\mu_{j,n})\le n^{-1}\sum_i d(X_i,Q_jX_i)$。在固定有限支撑上，每点的经验质量几乎必然趋于理论质量；将各点共有的质量保留，再把剩余那少量质量在有限集合上移动，运输成本至多该集合直径乘剩余总质量，故 $W_1(\widehat\mu_{j,n},\mu_j)\to0$。再用 $W_1(\mu_j,\mu)\le\epsilon_j$ 与三角不等式，可得 $W_1(\widehat\mu_n,\mu)\to0$ 几乎必然。重心收缩于是把它变成所求的点收敛。这个证明没有把均方界延伸到没有二阶矩的情形。

## 习题

<div data-mb-exercise="ch29-ex01">

在实线上验证递推平均恰是样本算术平均。对有方差 $\sigma^2$ 的独立同分布样本，算出均方误差并检验（29.3）导出的 $1/n$ 是否能改进。

</div>

<div data-mb-exercise="ch29-ex02">

固定 $n$ 个数据，只把其中第 $k$ 个点由 $x$ 改成 $y$。证明递推平均改变不超过 $d(x,y)/n$，并给出实线上的取等例。

</div>

<div data-mb-exercise="ch29-ex03">

在三条长度均为一的三脚树上，依次读入三个不同端点 $a,b,c$。比较顺序 $(a,b,c)$ 与 $(a,c,b)$ 的递推平均，计算两者距离，并与同一份经验分布的重心比较。

</div>

<div data-mb-exercise="ch29-ex04">

若 $\sigma^2=9$，要由均方估计 保证 $d(S_n,b_\mu)>1/2$ 的概率至多 $0.05$，给出足够样本数。再说明为什么这一估计直接对所有 $n$ 求和不能证明强大数律。

</div>

<div data-mb-exercise="ch29-ex05">

设 $\Pr(X_1=2^j)=3\cdot4^{-j}$（$j\ge1$），在实线上取独立同分布样本。求两个平均的几乎必然极限，并证明任何有限 $n$ 的均方误差都是无穷。

</div>
