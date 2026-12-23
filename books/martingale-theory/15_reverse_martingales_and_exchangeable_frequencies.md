# 第十五章　把信息逐次擦掉，条件平均最终还记得什么

普通鞅随着信息逐渐揭晓而变化；也可以反过来，只保留越来越粗的记录。比如一份感应器读数表，先抹掉前两项的具体次序，只留出现次数；再把前三项也并入同一份计数。我们对第一条读数的最佳预测就不断重算。这种过程不是把原来的样本路径倒放，它是把条件信息逐次变粗。本章证明预测会趋于什么，并用这个结论解释为什么无限可交换的读数依然有稳定频率，即使这频率不是确定的。

## 15.1 条件平均是向更小空间投影

设 $\mathcal G_1\supseteq\mathcal G_2\supseteq\cdots$ 是递减的 $\sigma$ 域，取 $Y\in L^2$，并记
$$
U_n=\mathbb E[Y\mid\mathcal G_n],\qquad
\mathcal G_\infty=\bigcap_{n\ge1}\mathcal G_n .
$$
条件期望的塔式性质给 $\mathbb E[U_n\mid\mathcal G_m]=U_m$（$m\ge n$），称为逆向鞅关系。要算极限，不是简单用方差不增，而是用两次投影的精确误差。

**定理 15.1（逆向条件平均收敛）。** $U_n$ 在 $L^2$ 中以及几乎处处趋于 $U_\infty=\mathbb E[Y\mid\mathcal G_\infty]$。

**证明。** 由塔式性质，$U_n-U_m$ 与 $U_m$ 正交，所以
$$
\|U_n-U_m\|_2^2=\|U_n\|_2^2-\|U_m\|_2^2\qquad(m\ge n).
$$
范数平方单调不增且有下界，因此 $(U_n)$ 在 $L^2$ 中 Cauchy。令 $U$ 为其极限，取一个几乎处处收敛的子列；对任意固定 $n$，子列最终均为 $\mathcal G_n$ 可测。用该子列的实际极限定义 $U$ 的版本，在没有有限极限处定为零；有限前缀不改变此规则，所以这个版本同时是每个 $\mathcal G_n$ 可测的。对 $A\in\mathcal G_\infty$，$\mathbb E[\mathbf1_AU_n]=\mathbb E[\mathbf1_AY]$；由 $L^2$ 收敛取极限，即得 $U=U_\infty$。

再固定 $m\ge n$，按 $m,m-1,\ldots,n$ 的顺序看 $U_k-U_\infty$。此时信息域递增，塔式性质给一个普通平方可积鞅。由[第六章](06_doob_lp_maximal_inequality.md)的 Doob 不等式，
$$
\mathbb E\max_{n\le k\le m}|U_k-U_\infty|^2\le4\|U_n-U_\infty\|_2^2.
$$
先让 $m\uparrow\infty$ 用单调收敛，再让 $n\to\infty$；尾部上确界非负、随 $n$ 递减且期望趋于零，所以它几乎处处趋于零。$\square$

例如独立读数的普通尾部 $\sigma(X_n,X_{n+1},\ldots)$ 最终只剩零一事件：事件如果在每个尾部里，就独立于任一有限前缀；再由生成全序列的信息域推广，它独立于自己，因此概率只能为零或一。这并不适用于在开头统一抽一个随机工况、随后各期共享该工况的读数；此时很晚的读数仍可能识别开局工况。

## 15.2 忘掉前缀次序，仍能留下它的计数

设 $X_1,X_2,\ldots$ 的字母表 $\mathcal A$ 有限，且序列可交换，即做任意有限的指标置换不会改变联合分布。令 $C_n(a)=\sum_{i=1}^n\mathbf1_{\{X_i=a\}}$，并定义
$$
\mathcal G_n=\sigma\bigl((C_n(a))_{a\in\mathcal A},X_{n+1},X_{n+2},\ldots\bigr).
$$
由于 $C_{n+1}(a)=C_n(a)+\mathbf1_{\{X_{n+1}=a\}}$，这些域递减。它们保留了前缀的多重集合和有序后缀；并不是把整个前缀信息都扔掉。

给定 $\mathcal G_n$，交换前 $n$ 个位置并不改变记录里的任何量。对任意 $A\in\mathcal G_n$，可交换性说明 $\mathbb E[\mathbf1_A\mathbf1_{\{X_i=a\}}]$ 对 $i\le n$ 都相同。将它们平均，就得到
$$
\mathbb E[\mathbf1_{\{X_1=a\}}\mid \mathcal G_n]=C_n(a)/n.
$$
于是逆向鞅收敛定理表明，各字母的经验频率几乎处处且在平方均值下趋于某个随机比例 $\Theta_a$。每个分量非负且总和为一，因为字母表有限，可以同时取极限。下一章会进一步证明：给定这份最终比例，有限多次读数会像相互独立的同分布抽样一样。

## 习题

<div data-mb-exercise="ch15-ex01">

**练习 15.1。** $X_i$ 是独立标准正态，$\mathcal G_n=\sigma(X_n,X_{n+1},\ldots)$，$Y=X_1+2X_2$。求前三个 $U_n$，核对 $n=1,m=2$ 的投影误差公式。

</div>

<div data-mb-exercise="ch15-ex02">

**练习 15.2。** $X_j$ 独立且各以一半概率取 $\pm1$，取 $Y=\sum_{j\ge1}2^{-j}X_j$，信息域仍为普通尾部。写出 $U_n$，并计算 $\|U_n\|_2^2$ 和极限。

</div>

<div data-mb-exercise="ch15-ex03">

**练习 15.3。** 先抛一次公平符号 $\Theta\in\{-1,1\}$，然后令 $X_j=\Theta+\varepsilon_j$，其中噪声独立标准正态且和 $\Theta$ 独立。证明 $\Theta$ 能从任一普通尾部 $\sigma(X_n,X_{n+1},\ldots)$ 恢复。这与独立序列的尾部零一律矛盾吗？

</div>

<div data-mb-exercise="ch15-ex04">

**练习 15.4。** 四位二元序列在恰有两个 $1$ 的六种顺序中等可能。若信息里只保留前两位中的 $1$ 的数目和后两位的完整顺序，求看到后两位为 $(1,0)$ 时 $P(X_1=1)$，并说明前两位在该条件下是否独立。

</div>

<div data-mb-exercise="ch15-ex05">

**练习 15.5。** 在定理 15.1 下令 $D_n=U_n-U_{n+1}$。证明这些差两两正交，并求 $\sum_{n\ge1}\mathbb E D_n^2$。

</div>

[查看本章题解](SOLUTIONS.md#第十五章)
