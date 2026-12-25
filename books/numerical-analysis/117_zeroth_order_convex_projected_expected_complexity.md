# 第一百一十七章 投影正交无导数梯度的凸优化复杂度

第115、116章已经建立随机球面双点估计和正交批次的均值、二阶矩上界，并导出非凸驻点复杂度。本章在凸优化中使用更直接的距离势函数，而不是只证明某个梯度范数小。我们将证明对函数最优值的误差界，同时区分无约束极小点位于可行域内与真正的边界约束极小点两种情况。

## 117.1 投影步与正交批次

设 $f:\mathbb R^d\to\mathbb R$ 凸、连续可微，梯度全局 $L$-Lipschitz，$L>0$。设 $C$ 为非空闭凸集合，直径至多 $R>0$，投影 $\Pi_C$ 可精确计算。每次从当前历史之外独立抽取 $k$ 维随机正交框架 $u_1,\ldots,u_k$，$1\le k\le d$，构造

$$
G_i=\frac dk\sum_{j=1}^k
\frac{\tilde f(x_i+\delta u_j)-\tilde f(x_i-\delta u_j)}{2\delta}\,u_j .
$$

其中函数值误差逐次的绝对值至多 $\nu$，可以依赖于历史和当前框架、不要求无偏。所有查询点可以在 $C$ 外，但 $f$ 及函数值访问必须在这些点也有定义，这个条件对投影算法尤其重要。

采用迭代

$$
x_{i+1}=\Pi_C(x_i-aG_i),\qquad x_0\in C.
$$

由第116章，在给定历史的条件期望下，设 $g_i=\nabla f(x_i)$，$B=L\delta+\sqrt d\nu/\delta$、$e=L\delta/2+\nu/\delta$，则

$$
\|\mathbb E_iG_i-g_i\|\le B,\qquad
\mathbb E_i\|G_i\|^2\le\frac{2d}{k}\|g_i\|^2+\frac{2d^2}{k}e^2.
$$

这些结论仍然适用，因为迭代点固定后新框架的条件分布不变，且噪声上界逐样本成立。

## 117.2 可行域含有全局无约束极小点

假设 $x_*\in C$ 是 $f$ 在整个 $\mathbb R^d$ 上的极小点，记 $f_*=f(x_*)$、$F_i=f(x_i)-f_*\ge0$。由凸性 $\langle g_i,x_i-x_*\rangle\ge F_i$；利用下降引理在点 $x_i-g_i/L$ 处，

$$
f_*\le f(x_i-g_i/L)\le f(x_i)-\frac{\|g_i\|^2}{2L},
$$

得到自控制梯度矩界 $\|g_i\|^2\le2LF_i$。这一步用到了全局极小值，而非任意约束极小值。

**定理（投影凸无导数平均误差）。** 取步长 $a=k/(4Ld)$，则对任意整数 $N\ge1$，平均迭代点 $\bar x_N=N^{-1}\sum_{i=0}^{N-1}x_i$ 满足

$$
\mathbb E[f(\bar x_N)-f_*]
\le\frac{\|x_0-x_*\|^2}{aN}+2BR+\frac{d}{2L}e^2.
$$

**证明。** 投影不增加到可行点 $x_*$ 的距离，

$$
\|x_{i+1}-x_*\|^2\le
\|x_i-x_*\|^2-2a\langle G_i,x_i-x_*\rangle+a^2\|G_i\|^2.
$$

取条件期望，用凸性、直径及估计偏差，得到交叉项不超过 $-2aF_i+2aBR$；二阶矩项不超过 $4a^2LdF_i/k+2a^2d^2e^2/k$。取所给步长，第一项二阶矩系数恰为 $aF_i$，于是

$$
\mathbb E_i\|x_{i+1}-x_*\|^2\le
\|x_i-x_*\|^2-aF_i+2aBR+\frac{2a^2d^2}{k}e^2.
$$

全期望后求和，左端末项非负，可以略去。再利用 $C$ 的凸性与 $f(\bar x_N)\le N^{-1}\sum_i f(x_i)$，得到结论。由于 $x_i$ 全部位于有界集且 $f$ 连续，函数值与距离期望均有定义；估计的二阶矩由给定上界保证可积。

## 117.3 目标精度与查询预算

设目标函数误差为 $0<\varepsilon\le LR^2$。选择

$$
\delta=\frac{\varepsilon}{16LR\sqrt d},\qquad
\nu\le\frac{\delta\varepsilon}{16 R\sqrt d}
=\frac{\varepsilon^2}{256LdR^2}.
$$

于是 $B\le\varepsilon/(8R)$（因为 $L\delta\le\varepsilon/(16R)$），$e\le3\varepsilon/(32R\sqrt d)$。误差项满足

$$
2BR\le\varepsilon/4,\qquad
\frac d{2L}e^2\le\frac{9\varepsilon^2}{2048 LR^2}\le\frac{9\varepsilon}{2048}.
$$

取 $N=\max\{1,\lceil2R^2/(a\varepsilon)\rceil\}$，距离项至多 $\varepsilon/2$，因此期望函数误差小于 $\varepsilon$。总函数值查询次数为 $2kN$，至多

$$
2k+\frac{16LdR^2}{\varepsilon}.
$$

这里维数是主要查询预算因子，而 $k$ 决定顺序迭代次数。固定噪声时不能任意选择精度：以上参数只有在实际噪声满足给定上界时才提供保证。另若 $\varepsilon>LR^2$，无约束极小点条件下，下降引理从 $x_*$ 展开即给 $f(x_0)-f_*\le LR^2/2$，无需新查询。

## 117.4 真正边界约束的情形

若 $x_*$ 仅为 $C$ 上极小点，仍有 $F_i\ge0$ 和凸性内积界，但 $x_i-g_i/L$ 可能离开 $C$，不能再用 $f_*$ 下界它的函数值。设有梯度大小的先验统一上界 $\|g_i\|\le M$，例如由有界 $C$ 及梯度 Lipschitz 性，可证明存在某个有限 $M$。对任意 $a>0$，原投影距离计算直接给

$$
\mathbb E_i\|x_{i+1}-x_*\|^2\le
\|x_i-x_*\|^2-2aF_i+2aBR+2a^2(dM^2/k+d^2e^2/k).
$$

因此对平均输出，

$$
\mathbb E[f(\bar x_N)-f_*]\le
\frac{R^2}{2aN}+BR+\frac{a}{k}(dM^2+d^2e^2).
$$

选 $a=R/\sqrt{2N\mathcal M}$，其中 $\mathcal M=(dM^2+d^2e^2)/k>0$，得到

$$
\mathbb E[f(\bar x_N)-f_*]\le R\sqrt{\frac{2\mathcal M}{N}}+BR.
$$

若 $\mathcal M=0$，$M=e=0$，意味着可行域内真梯度为零，目标在凸可行域上为常数，不需要该步长公式。这里所得 $N^{-1/2}$ 只是一个一般有界梯度、二阶矩的保证，并不宣称边界约束凸问题不能获得更好的专门算法。它说明为什么第2节利用自控制矩得到的 $N^{-1}$ 结论必须注明假设。

## 习题

<div data-mb-exercise="ch117-ex01">

直接从下降引理证明 $\|\nabla f(x)\|^2\le2L(f(x)-f_*)$，并给出仅有约束极小值时该不等式失败的例子。

</div>

<div data-mb-exercise="ch117-ex02">

在第2节的假设下保持步长 $a$ 未指定，推出平均误差界，并给出保证函数差系数至少为 $a$ 的步长范围。

</div>

<div data-mb-exercise="ch117-ex03">

设 $d=8,k=2,L=4,R=1,\varepsilon=1/4$。计算正文给出的步长、差分半径、噪声上界及最大查询预算。

</div>

<div data-mb-exercise="ch117-ex04">

在仅约束极小值的情形，若 $M$ 已知且 $B R\le\varepsilon/2$，求确保期望误差 $\le\varepsilon$ 的 $N$ 和查询次数上界。

</div>

<div data-mb-exercise="ch117-ex05">

给定已证明的期望函数误差 $\mathbb E[f(\bar x_N)-f_*]\le\varepsilon'$，如何用 Markov 不等式实现置信概率 $1-\rho$、误差 $\varepsilon$？写出第3节参数的相应修改。

</div>

[本章习题解答](SOLUTIONS.md#第一百一十七章)
