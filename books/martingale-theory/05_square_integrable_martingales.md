# 第五章　未来的方差怎样逐步累加

仪器的每次校正都有误差；打开机柜之前，工程师不知道这一项误差是正的还是负的。假如在已经记录的信息下，下一项误差的条件均值总为零，那么长期偏移的均值不会往一个方向走。但偏移的平方仍可能越来越大。要算它变大了多少，直觉上需要算出每两次误差的相关性；鞅差有一个更简洁的性质：越晚的误差对早先已知的量正交。

## 5.1 不必独立也能把方差拆开

**定义 5.1（平方可积鞅及鞅差）。** 设 $(\mathcal F_k)_{k\ge0}$ 是概率空间 $(\Omega,\mathcal F,\mathbb P)$ 上的递增信息流。实值鞅 $(M_k)$ 称为平方可积，是指每个 $k$ 都有 $\mathbb E M_k^2<\infty$。记 $D_k=M_k-M_{k-1}$，$k\ge1$。那么 $D_k$ 对 $\mathcal F_k$ 可测、平方可积，且
$$
\mathbb E(D_k\mid\mathcal F_{k-1})=0.
$$
反过来，满足这三个条件的 $D_k$，逐项加到一个 $\mathcal F_0$ 可测的平方可积起点上，就得到平方可积鞅。

**命题 5.2（鞅差的正交与等距）。** 对定义 5.1 的过程，任一平方可积的 $\mathcal F_{k-1}$ 可测变量 $Z$ 满足 $\mathbb E(ZD_k)=0$。特别地，不同的 $D_i,D_j$ 两两正交，且每个 $D_k$ 都与 $M_0$ 正交。因此只要 $0\le m\le n$，
$$
\mathbb E(M_n-M_m)^2=\sum_{k=m+1}^n\mathbb E D_k^2,\qquad
\mathbb E M_n^2=\mathbb E M_0^2+\sum_{k=1}^n\mathbb E D_k^2.
$$

**证明。** 如果 $Z$ 有界，则 $\mathbb E(ZD_k)=\mathbb E[Z\,\mathbb E(D_k\mid\mathcal F_{k-1})]=0$。一般平方可积的 $Z$，用有界截断 $Z\,\mathbf 1_{\{|Z|\le L\}}$ 逼近。用 Cauchy–Schwarz，截断后少掉的乘积的绝对期望不超过 $(\mathbb E[Z^2\mathbf 1_{\{|Z|>L\}}])^{1/2}(\mathbb E D_k^2)^{1/2}\to0$。当 $i<j$，$D_i$ 对 $\mathcal F_{j-1}$ 可测，可以作为 $Z$；同样 $M_0$ 对每个 $\mathcal F_{k-1}$ 可测。展开两处平方后，所有交叉项都消失。

正交说的是乘积的期望为零，不是说两个误差相互独立。比如后一项可以在前一项偏差很大时更容易出现大的绝对值，只要其正负在当时的信息下仍相互抵消。

## 5.2 记下已经发生的平方，也记下预计的平方

**定义 5.3（平方和与可预测二次变差）。** 在定义 5.1 下令
$$
[M]_n=\sum_{k=1}^n D_k^2,\qquad
\langle M\rangle_n=\sum_{k=1}^n \mathbb E(D_k^2\mid\mathcal F_{k-1}),
$$
两者在 $n=0$ 都取零。前一项记录已经实现的平方变化，后一项在每个时点用上一刻的信息计算下一项的条件二阶矩，称为可预测二次变差。一般的可预测序列在 $k$ 时的值要求是 $\mathcal F_{k-1}$ 可测的（$k\ge1$）；这与[第三章](03_martingale_upcrossing_finite.md)的可预测性约定相同。

**命题 5.4（平方的补偿量）。** 在定义 5.3 下，$M_n^2-\langle M\rangle_n$ 及 $[M]_n-\langle M\rangle_n$ 都是可积鞅。此外，若 $A_0=0$ 且 $A_n$ 为可积、$\mathcal F_{n-1}$ 可测的变量（$n\ge1$），使 $M_n^2-A_n$ 成为鞅，那么 $A_n=\langle M\rangle_n$ 几乎处处，逐时成立。

**证明。** 平方的增量是 $2M_{n-1}D_n+D_n^2$。两项都可积，且交叉项在 $\mathcal F_{n-1}$ 下的条件期望为零：可先截断 $M_{n-1}$，再按命题 5.2 的同一个误差界和条件期望的 $L^1$ 连续性取极限。因而平方的一步条件增量恰好是 $\langle M\rangle_n-\langle M\rangle_{n-1}$。对 $[M]_n$，实际增量直接是 $D_n^2$，结论也成立。若有另一可预测补偿量 $A$，$A_n-A_{n-1}$ 对 $\mathcal F_{n-1}$ 可测（$n=1$ 时 $A_0=0$），取两边的一步条件差，必须得到
$$
A_n-A_{n-1}=\mathbb E(D_n^2\mid\mathcal F_{n-1}).
$$
从 $A_0=0$ 累加，得到唯一性。

**例 5.5（水平不偏，下一次波动仍可依赖上一项）。** 令 $\epsilon$ 等概率取 $-1,1$，$U$ 独立于 $\epsilon$，以概率 $1/4,1/2,1/4$ 分别取 $-2,0,2$。依次观察 $\epsilon,U$，令 $M_0=0$，$D_1=\epsilon$、$D_2=(1+\epsilon)U$。因为 $\mathbb E U=0$，这是鞅差序列。第一项平方是 $1$。当 $\epsilon=-1$，第二项恒为零；当 $\epsilon=1$，第二项平方实际取 $0$ 或 $16$，但条件平均为 $8$。因此 $\langle M\rangle_2=1+8\mathbf 1_{\{\epsilon=1\}}$，而 $[M]_2$ 可以取 $1$ 或 $17$。命题 5.2 给出 $\mathbb E M_2^2=1+4=5$，也等于 $\mathbb E\langle M\rangle_2$。两个平方记账量有相同期望，并不意味着它们在每次观测中相等。

## 5.3 权重先定，平方误差仍能精确核算

**命题 5.6（可预测变换的平方等距）。** 给定定义 5.1 的过程，设 $H_k$ 是实值、$\mathcal F_{k-1}$ 可测，且 $\mathbb E(H_k^2D_k^2)<\infty$。令 $N_0=0$、$N_n=\sum_{k=1}^n H_kD_k$。那么 $N$ 是平方可积鞅，而且
$$
\langle N\rangle_n=\sum_{k=1}^n H_k^2\,\mathbb E(D_k^2\mid\mathcal F_{k-1}),\qquad
\mathbb E N_n^2=\mathbb E\langle N\rangle_n.
$$

**证明。** 有界 $H_k$ 的条件均值可直接提到条件期望外；一般 $H_k$ 先截断，截断后的乘积由 $|H_kD_k|$ 控制并在 $L^1$ 收敛，因此 $\mathbb E(H_kD_k\mid\mathcal F_{k-1})=0$。乘积平方可积，所以这些是平方可积鞅差。对 $H_k^2D_k^2$ 可用非负截断随截断界单调递增，把 $H_k^2$ 逐步提到条件期望外。这样算出 $\langle N\rangle_n$，再按命题 5.2 及全期望公式得等距。

这一等式只能把在误差揭晓前就决定的因子拿到条件期望外。例如 $H_k$ 可以由昨天的仪器状态决定，不能先看今天误差的符号再取权。本章的下一步用途是：知道总共还剩多少条件平方量时，怎样控制途中最大的偏移，而不仅是最后一项的平均平方。

## 5.4 有限的总平方量给出平方收敛

**命题 5.7（平方可积极限）。** 在定义 5.1 下，下列三个条件等价：
$$
\sup_n\mathbb E M_n^2<\infty,\qquad
\sum_{k\ge1}\mathbb E D_k^2<\infty,\qquad
M_n\text{ 在 }L^2\text{ 中收敛到某个 }M_\infty.
$$
在这种情形下，$M_n\to M_\infty$ 也几乎处处成立，且 $M_n=\mathbb E(M_\infty\mid\mathcal F_n)$。

**证明。** 前两项等价由命题 5.2 直接得到。总和有限时，命题 5.2 给出 $(M_n)$ 是 $L^2$ 的 Cauchy 序列，完整性提供极限。反过来，$L^2$ 收敛给出范数有界。又由 Cauchy–Schwarz，$\sup_n\mathbb E M_n^+\le\sup_n\|M_n\|_2<\infty$，因此[第四章](04_martingale_convergence_uniform_integrability.md)定理 4.1 给出几乎处处极限。$L^2$ 收敛蕴含依概率收敛，几乎处处极限和 $L^2$ 极限必须相同。对固定 $n$，有 $\mathbb E(M_m\mid\mathcal F_n)=M_n$（$m\ge n$）；令 $m\to\infty$，利用条件 Jensen 不等式给出的 $L^2$ 收缩性便得终值表示。

## 习题

[查看本章题解](SOLUTIONS.md#第五章)

<div data-mb-exercise="ch05-ex01">

**练习 5.1**　依次观察三个独立的 Rademacher 变量 $\epsilon_1,\epsilon_2,\epsilon_3$（各等概率取 $-1,1$）。令 $D_1=\epsilon_1$，$D_2=(1+\epsilon_1)\epsilon_2$，$D_3=(1+\epsilon_2)\epsilon_3$，$M_0=0$，$M_k=\sum_{j\le k}D_j$。验证鞅差条件，求 $[M]_3,\langle M\rangle_3,\mathbb E M_3^2$，再用具体事件说明 $D_1,D_2$ 不独立。

</div>

<div data-mb-exercise="ch05-ex02">

**练习 5.2**　对无限列独立 Rademacher 变量，用顺次揭晓的信息流。令 $D_k=\epsilon_k$。若取 $H_k=\epsilon_k$，所得变换是否为鞅？若取 $H_1=0$、$H_k=\epsilon_{k-1}$（$k\ge2$），所得变换是否为鞅，并求第 $n$ 项方差（$n\ge1$）。

</div>

<div data-mb-exercise="ch05-ex03">

**练习 5.3**　设 $(M_k)$ 如定义 5.1，$T$ 为[第二章](02_stopping_time_gambling_free.md)的停止时刻，且 $T\le n$ 几乎处处。用 $H_k=\mathbf 1_{\{T\ge k\}}$ 证明 $\mathbb E(M_T-M_0)^2=\mathbb E\langle M\rangle_T$。说明等式右边用到的是哪一种平方变化量。

</div>

<div data-mb-exercise="ch05-ex04">

**练习 5.4**　设 $M,N$ 是同一信息流下两个平方可积鞅，令 $D_k=M_k-M_{k-1}$、$E_k=N_k-N_{k-1}$。证明
$$
M_nN_n-\sum_{k=1}^n\mathbb E(D_kE_k\mid\mathcal F_{k-1})
$$
是鞅。若 $M$ 的增量是 $\epsilon_k$，$N$ 的增量是 $a\epsilon_k+b\eta_k$，且双序列独立取 Rademacher 值并逐对揭晓，求这里的补偿量。

</div>

<div data-mb-exercise="ch05-ex05">

**练习 5.5**　设 $M_0=0$，$D_k=\epsilon_k/k$，其中 $\epsilon_k$ 独立取 Rademacher 值。用命题 5.7 证明存在平方可积极限，并证明 $\mathbb E|M_\infty-M_n|^2\le1/n$（$n\ge1$）。若把 $D_k$ 换成 $\epsilon_k/\sqrt k$，能否得到 $L^2$ 收敛？

</div>
