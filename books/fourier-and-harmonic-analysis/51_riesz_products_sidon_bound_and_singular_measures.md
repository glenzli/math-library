# 第五十一章　Riesz 乘积、Sidon 界与连续奇异测度

上章利用频率之和的唯一性降低了偶次矩的计算复杂度。现在仍用很强的频率间隙，不过把许多三角函数的线性和变成非负因子的乘积。乘积中可以独立设置各主要频率的相位，并保持总积分等于一；因此它既能当作上确界的测试函数，也能用来构造与圆周长度截然不同的极限测度。

## 51.1 有符号频率和的唯一性

仍用 $d\lambda=dt/(2\pi)$。假设正整数频率满足 $n_{j+1}\ge3n_j$。由几何级数，对于每个 $j$，

$$
2\sum_{k<j}n_k<n_j.
$$

因此每一个整数至多有一种有限表示 $\sum_j\epsilon_j n_j$，其中 $\epsilon_j\in\{-1,0,1\}$。若两种表示相同，从最高的不同位置减去，那个位置的系数差模至少一，而所有较小位置的差的模之和至多 $2\sum_{k<j} n_k<n_j$，不可能相消。

给 $|\omega_j|=1$，定义

$$
R_J(t)=\prod_{j=1}^J\bigl(1+\operatorname{Re}(\omega_j e^{in_jt})\bigr).
$$

每个因子非负。把因子写成 $1+(\omega_j/2)e^{in_jt}+(\overline\omega_j/2)e^{-in_jt}$，根据有符号表示的唯一性，常数 Fourier 系数恰是一，所以 $\int R_J\,d\lambda=1$。各非零系数均由唯一的选项乘积给出；特别是

$$
\widehat R_J(n_j)=\omega_j/2,\qquad \widehat R_J(-n_j)=\overline\omega_j/2\quad (1\le j\le J).
$$

这里采用 $\widehat R(k)=\int R(t)e^{-ikt}d\lambda(t)$。

## 51.2 用非负测试函数同时读出所有相位

取 $P(t)=\sum_j a_j e^{in_jt}$，若 $a_j\ne0$ 令 $\omega_j=a_j/|a_j|$，否则任选相位。则

$$
\int P R_J\,d\lambda=\frac12\sum_j a_j\overline\omega_j
=\frac12\sum_j|a_j|.
$$

又 $R_J\ge0$、积分一，所以 $\|P\|_\infty\ge|\int PR_Jd\lambda|$，从而

$$
\sum_j|a_j|\le2\|P\|_\infty.
$$

这就是这类间隙频率的一个 Sidon 界，常数独立于项数。另一方面 $\|P\|_\infty\le\sum|a_j|$ 直接来自三角不等式。与上一章的有限 $p$ 范数不同，上确界在这样的频率集合上控制的是系数一次范数，而不只是二次范数。

## 51.3 将同相乘积取弱极限

专取 $\omega_j=1$，令 $d\mu_J=R_J\,d\lambda$。这些都是概率测度。固定整数 $k$，若其表示中最大出现的位置为 $j$，则

$$
|k|\ge n_j-\sum_{h<j}n_h>n_j/2.
$$

当 $j$ 增大，这个下界趋于无穷，故每个固定 $k$ 的 Fourier 系数终将稳定。由紧圆周上的弱子列紧性与三角多项式的一致稠密性（也可沿用 [Herglotz 表示](42_herglotz_positive_definite_sequences_and_fejer_measures.md) 中的同一论证），整列 $\mu_J$ 弱收敛到概率测度 $\mu$。系数规则为：若 $k$ 有有符号表示并恰含 $d(k)$ 个非零位置，则 $\widehat\mu(k)=2^{-d(k)}$；否则是零。

我们先判断它与圆周长度是不是同一种测度。令 $X_j(t)=\cos(n_jt)$。对 $\lambda$，有 $\int X_j\,d\lambda=0$，不同 $j$ 的交叉矩为零。对 $\mu$，有 $\int X_j\,d\mu=1/2$；当 $j\ne h$ 时，由余弦积化和差及 $\widehat\mu(n_j\pm n_h)=1/4$ 得

$$
\int X_j X_h\,d\mu=\frac14.
$$

所以在两种测度下，减去各自的均值后，这族实函数都是两两不相关且方差不超过一。记 $S_N=N^{-1}\sum_{j\le N}X_j$。它对 $\lambda$ 的均方偏离零至多 $1/N$，对 $\mu$ 的均方偏离 $1/2$ 也至多 $1/N$。令 $N=l^2$，对每个固定正阈值 $\varepsilon$，偏离超过 $\varepsilon$ 的测度之和有界于 $\varepsilon^{-2}\sum_l l^{-2}<\infty$。由 Borel–Cantelli（再取可数个下降到零的阈值）得到

$$
S_{l^2}\to0\quad\lambda\text{ 几乎处处},\qquad
S_{l^2}\to\tfrac12\quad\mu\text{ 几乎处处}.
$$

于是集合 $\{t:S_{l^2}(t)\to1/2\}$ 被 $\mu$ 赋质量一，却被 $\lambda$ 赋质量零，即 $\mu$ 与 $\lambda$ 奇异。这一步不需要声称余弦变量独立；不相关已经够控制所用平均。

## 51.4 它还没有任何原子

奇异不等于纯原子。为了区分，固定 $T$，令 $J(T)$ 为满足 $n_j\le2T$ 的最大下标，若没有则记零。对 $|k|\le T$，可用的表示不会涉及更大的下标。由系数唯一性，

$$
\sum_{|k|\le T}|\widehat\mu(k)|^2
\le\prod_{j\le J(T)}(1+2\cdot\tfrac14)
=(3/2)^{J(T)}.
$$

又 $n_j\ge n_1\,3^{j-1}$，所以 $J(T)=O(\log T)$，更明确地 $(3/2)^{J(T)}=O(T^{\log(3/2)/\log3})$。这个幂次严格小于一，因此平方频率平均趋零。由 [Wiener 原子判据](44_wiener_square_averages_and_atomic_mass.md)，$\mu$ 没有原子，故是连续奇异概率测度。同时 $\widehat\mu(n_j)=1/2$ 永不趋零。这具体说明无原子与逐点 Fourier 衰减是两个不同条件。

## 51.5 习题

<div data-mb-exercise="ch51-ex01">

当 $n_1=1,n_2=3$、$\omega_1=\omega_2=1$ 时，把 $R_2(t)$ 展开成余弦和，写出各非零 Fourier 系数，并计算全部系数的平方和。

</div>

<div data-mb-exercise="ch51-ex02">

若 $P(t)=2\operatorname{Re}\sum_j a_j e^{in_jt}$，证明同样的间隙假设下 $\sum_j|a_j|\le\|P\|_\infty$。指出怎样选每个乘积因子的相位。

</div>

<div data-mb-exercise="ch51-ex03">

把所有乘积因子改成 $1+b\cos(n_jt)$，其中 $0<|b|\le1$ 为同一个实常数。证明所得弱极限仍是无原子的奇异概率测度；平均 $S_{l^2}$ 在该测度下趋于何值？

</div>

<div data-mb-exercise="ch51-ex04">

解释为何 $\widehat\mu(n_j)=1/2$ 与平方平均趋零不矛盾；并证明 $\{k:|\widehat\mu(k)|\ge\tau\}$ 对任意固定 $\tau>0$ 都具有零对称密度。

</div>

<div data-mb-exercise="ch51-ex05">

取 $\lambda$ 为归一化圆周长度，$X(t)=\cos t$、$Y(t)=\cos3t$。直接算它们的协方差，并用 $\int X^3Y\,d\lambda$ 验证它们并不是独立变量。为什么这不影响 51.3 的证明？

</div>

[本章习题解答](SOLUTIONS.md#第五十一章)
