# 第四十六章　可积独立同分布变量的强大数定律

弱大数定律描述样本均值依概率收敛于总体均值，而强大数定律进一步给出样本均值的几乎必然收敛。本章在独立同分布与有限绝对一阶矩的假设下，通过变量截断、Kolmogorov 最大不等式和 Borel–Cantelli 引理证明强大数定律，并说明可积性对有限样本路径极限的必要性。

## 46.1　变量截断与 Borel–Cantelli 引理

设 $X_1,X_2,\ldots$ 独立同分布，$\mathbb E|X_1|<\infty$。取随位置变化的截断 $Y_n=X_n\mathbf1_{\{|X_n|\le n\}}$。尾积分公式及单调性给

$$
\sum_{n\ge1}\Pr(|X_n|>n)
=\sum_{n\ge1}\Pr(|X_1|>n)
\le\int_0^\infty\Pr(|X_1|>t)\,dt=\mathbb E|X_1|.
$$

由[上一章](45_borel_cantelli_and_second_moment_recurrence.md)的第一 Borel–Cantelli 引理，几乎必然仅有有限个 $X_n$ 与 $Y_n$ 不相等。在这一满概率事件上，两列变量的部分和之差最终保持不变，除以 $n$ 后趋于零。同时 $\mathbb EY_n\to\mathbb EX_1$，因为同分布性给出的截断变量 $X_1\mathbf1_{\{|X_1|\le n\}}$ 被可积变量 $|X_1|$ 支配，可应用支配收敛定理。此后只需研究截断变量与其期望之差的样本平均。

## 46.2　截断变量的加权方差可和性

首先通过二阶矩控制各截断变量的方差，再对方差按序号平方的倒数加权求和。由 Tonelli 定理，

$$
\sum_{n\ge1}\frac{\operatorname{Var}(Y_n)}{n^2}
\le\mathbb E\left[X_1^2\sum_{n\ge\max(1,\lceil|X_1|\rceil)}\frac1{n^2}\right].
$$

当 $|X_1|\le1$ 时，方括号内的表达式可由 $C|X_1|$ 控制。当 $|X_1|>1$ 时，内和至多为 $2/\lceil|X_1|\rceil$，乘以 $X_1^2$ 后仍不超过 $2|X_1|$，故右端有限。由此得到加权方差级数的可求和性，而不必要求截断变量的二阶矩一致有界。

## 46.3　Kolmogorov 最大不等式与级数收敛

首先证明有限项的 Kolmogorov 最大不等式。设独立中心化随机变量 $U_j$ 均具有有限方差，记部分和 $S_k=\sum_{j=1}^kU_j$，则对 $x>0$ 有

$$
\Pr\!\left(\max_{1\le k\le N}|S_k|\ge x\right)
\le \frac{\sum_{j=1}^N\operatorname{Var}(U_j)}{x^2}.
$$

证明按部分和的绝对值首次达到或超过 $x$ 的时刻 $k$ 对事件进行划分。给定截至时刻 $k$ 的信息，后续增量与该信息独立且均值为零，故在相应事件上取期望时，$S_N^2$ 展开的交叉项为零，其中 $S_k^2$ 不小于 $x^2$。对全部首次达到阈值的事件求和，并应用 $\mathbb E S_N^2=\sum_j\operatorname{Var}(U_j)$，即得结论。该不等式直接控制部分和绝对值的最大值，无须逐项应用 Chebyshev 不等式再取并集。

现在令 $U_n=(Y_n-\mathbb EY_n)/n$，它们独立中心且方差和有限。选择严格递增至无穷的序号 $m_j$ 使从 $m_j$ 开始的方差尾和至多 $2^{-3j}$。将最大不等式施于从 $m_j$ 起的有限段，随后令末端趋无穷，得从 $m_j$ 开始的任一部分和超过 $2^{-j}$ 的概率至多 $2^{-j}$。更明确地，$\Pr(\sup_{r\ge m_j}|\sum_{n=m_j}^{r}U_n|>2^{-j})\le2^{-j}$，这是对有限尾段应用最大不等式后由事件的从下连续性所得。由第一 Borel–Cantelli 引理，几乎必然对充分大的 $j$，所有 $r\ge m_j$ 同时满足 $|\sum_{n=m_j}^{r}U_n|\le2^{-j}$。记 $T_r=\sum_{n=1}^r U_n$，则对 $r,s\ge m_j$，有 $|T_r-T_s|\le2^{1-j}$，故部分和列在该满概率事件上满足 Cauchy 条件，级数 $\sum_n U_n$ 几乎必然收敛。

## 46.4　Kronecker 引理与可积性条件

若 $s_n=\sum_{j\le n}z_j/j$ 收敛，则由 Abel 分部求和公式，

$$
\frac1n\sum_{j=1}^n z_j=s_n-\frac1n\sum_{j=1}^{n-1}s_j\longrightarrow0.
$$

这就是 Kronecker 引理在权重为 $n$ 时的情形。取 $z_j=Y_j-\mathbb EY_j$，再利用原变量与截断变量的平均差趋于零，以及期望的 Cesàro 收敛，得到强大数定律：

$$
\frac1n\sum_{j=1}^n X_j\longrightarrow\mathbb EX_1\qquad\text{几乎处处}.
$$

有限绝对一阶矩对上述有限路径极限也是必要的。若同一独立同分布模型中 $\mathbb E|X_1|=\infty$，由尾积分的另一方向比较可得 $\sum_{n\ge1}\Pr(|X_1|>n)=\infty$。对独立事件 $\{|X_n|>n\}$ 应用第二 Borel–Cantelli 引理，知这些事件几乎必然无穷多次发生。另一方面，若某条样本路径的样本均值收敛于有限值，则由相邻样本均值的差可知 $X_n/n$ 必趋于零，矛盾。因此绝对一阶矩无穷时，样本均值具有有限路径极限的概率等于零。

## 习题

<div data-mb-exercise="ch46-ex01">

对有限个独立中心化且具有有限方差的随机变量，写出第 46.3 节最大不等式中首次达到或超过阈值 $x$ 的事件 $E_k$，并证明 $\mathbb E[S_k(S_N-S_k)\mathbf1_{E_k}]=0$。

</div>

<div data-mb-exercise="ch46-ex02">

设独立同分布非负随机变量满足 $\Pr(X>x)=x^{-\alpha}$（$x\ge1$），其中 $1<\alpha<2$。求其期望，证明其二阶矩无穷，并判断样本均值是否几乎必然收敛。

</div>

<div data-mb-exercise="ch46-ex03">

若独立同分布的随机变量 $X_n\ge0$ 且 $\mathbb EX_1=\infty$，利用固定阈值截断变量 $X_n\wedge M$ 的强大数定律，证明原样本均值几乎必然趋于正无穷，而不仅仅是不具有有限极限。

</div>

<div data-mb-exercise="ch46-ex04">

令 $r=|x|$，证明
$x^2\sum_{n\ge\max(1,\lceil r\rceil)}n^{-2}\le 2r$。
据此说明第 46.2 节的估计是否要求 $\mathbb EX_1^2<\infty$。

</div>

<div data-mb-exercise="ch46-ex05">

一般地，若 $a_n>0$ 单调不减且趋于无穷，而级数 $\sum_n z_n/a_n$ 收敛，证明 $a_n^{-1}\sum_{j\le n}z_j\to0$。说明分部求和后所得加权平均项的收敛理由。

</div>
