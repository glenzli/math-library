# 第二十三章　少数读数特别大，为什么对数得分仍能找均值

在一批耗时记录里，一个罕见的大值可能把普通平均数整个拖走。直接把大值删掉也不总对，因为问题问的仍是原分布的均值，而不是剪掉尾部以后的新目标。前面的分块中位数用对一小块做平均、再跨块投票抵抗大值；本章用另一条路，把每个残差变成增长较慢的对数得分，再让正负得分抵消。关键是这条得分的指数仍能被一个二次多项式控制，因此即使原记录没有通常的指数矩，也能只用方差估计两个固定门槛之间是否一定有根，得到有限样本、可以画成区间的均值误差保证。

## 先把得分压慢，不把均值换成截尾目标

对实数 $u$，定义
$$
\psi(u)=
\begin{cases}
\log(1+u+u^2/2),&u\ge0,\\
-\log(1-u+u^2/2),&u<0 .
\end{cases}
$$
$\psi$ 是严格递增的奇函数，大幅残差的影响增长成对数，但并非完全封顶。它满足
$$
-\log(1-u+u^2/2)\le\psi(u)\le\log(1+u+u^2/2).
\tag{23.1}
$$
两个包络按定义总有一边取等；另一边由两多项式之积等于 $1+u^4/4\ge1$。两多项式本身始终严格为正。对 $n\ge1$ 个有限读数 $X_i$ 取 $\lambda>0$，记
$$
r_\lambda(t)=\frac1{n\lambda}\sum_i \psi(\lambda(X_i-t)).
$$
它在 $t$ 上连续严格下降，向左右无穷分别趋于正、负无穷，故零点 $\widehat\mu_\lambda$ 唯一。它位于全部读数的最小、最大值之间，两端符号也让二分夹根不必任意选择搜索范围。

## 把两个得分的符号变成误差半径

**引理 23.1（固定候选点的双边指数界）。** 若 $X_i$ 独立同分布、$\mathbb EX_i=\mu$、$\operatorname{Var}(X_i)\le v<\infty$，则对确定的 $t$ 与 $q>0$，以各至少 $1-e^{-q}$ 的概率分别有
$$
\begin{aligned}
r_\lambda(t)&\le
\mu-t+\tfrac{\lambda}{2}\bigl(v+(\mu-t)^2\bigr)+q/(n\lambda),\\
r_\lambda(t)&\ge
\mu-t-\tfrac{\lambda}{2}\bigl(v+(\mu-t)^2\bigr)-q/(n\lambda).
\end{aligned}
\tag{23.2}
$$
这里的 $t$ 不是由被求和的同一组数据事后选的。

**证明。** 由 (23.1)，$\mathbb E e^{\psi(\lambda(X-t))}\le1+\lambda(\mu-t)+\lambda^2\mathbb E(X-t)^2/2$，再用 $1+x\le e^x$ 与 $\mathbb E(X-t)^2\le v+(\mu-t)^2$。对独立样本乘起来，再对 $\exp(n\lambda r_\lambda(t))$ 用 Markov 不等式得第一式。对 $\exp[-\psi(\lambda(X-t))]$ 使用另一包络，线性项换号而二次项相同，得第二式。

**定理 23.2（已知方差上界时的均值区间）。** 若 $v>0$，给定 $0<\delta<1$，令
$$
q=\log(2/\delta),\quad s=\sqrt{vq/n},\quad
\lambda=\sqrt{q/(nv)} .
$$
当 $n\ge4q$ 时，
$$
P\{|\widehat\mu_\lambda-\mu|\le2s\}\ge1-\delta.
\tag{23.3}
$$

**证明。** 同时取 (23.2) 在 $\mu+2s$ 上的上界、在 $\mu-2s$ 上的下界，只付 $2e^{-q}=\delta$。前一上界是 $-2s+s/2+2s q/n+s\le0$；后一相反为非负。由严格单调性，零点位于这两处之间。两个门槛虽含未知的真均值，但对固定总体都是确定数，证明不需要在数据里知道或选中它们。

对任意其他固定 $\lambda$，同一个论证也允许半径 $R$ 满足
$$
\frac\lambda2 R^2-R+\frac{\lambda v}2+\frac{q}{n\lambda}\le0.
\tag{23.4}
$$
若 $\lambda^2v+2q/n\le1$，取较小的非负根 $R=(1-\sqrt{1-\lambda^2v-2q/n})/\lambda$。这给同一个区间法的调节余地，不意味着用样本随意挑一个使 (23.4) 看起来更小的 $\lambda$ 仍保持覆盖。若已知 $v=0$，所有读数都等于均值，无需对数得分或正半径。

## 有限方差不等于样本均值自动有好尾界

举一类随样本量作对照的总体：$X$ 以 $1-\epsilon$ 的概率取零，其余等概率取 $\pm\sqrt{v/\epsilon}$。均值为零，方差为 $v$；只要恰有一个非零读数，普通平均就偏离 $1/n$ 倍的尖峰幅度。让 $\epsilon$ 约为所需置信失误率除以 $n$，这个事件虽然少见，却不是指数界所需的 Gaussian 尺度。相反，(23.3) 的置信水平以对数进入来自得分包络的指数化，以及抵消方程在两个候选点的符号。它适用于独立重尾数据，不把它等同于任意污染下的估计保证。若确实只给「方差有限」却不给数字 $v$，半径仍无法直接算；[下一章的配对先导](24_paired_kurtosis_pilot_and_unknown_scale.md) 先说明为什么这个额外信息不能省掉，再在第四矩可控的模型中获得可观察的尺度。

## 习题

<div data-mb-exercise="ch23-ex01">

证明 $\psi$ 严格递增且是奇函数。若观测只有 $0,6$，不论怎样选 $\lambda>0$，写出零点并解释这为什么不表示一个读数可以被任意污染。

</div>

<div data-mb-exercise="ch23-ex02">

设方差上界 $v=9,n=100,\delta=0.01$。求定理 23.2 规定的 $\lambda$ 与区间半径，确认样本量条件。比较普通平均用 Chebyshev 以同一失误率所能保证的一个半径。

</div>

<div data-mb-exercise="ch23-ex03">

$v=1,n=200,q=4$，若改用固定的 $\lambda=1/5$，求 (23.4) 的最短容许半径及对应覆盖水平。为何求根式的两个实根时应取较小者来画区间？

</div>

<div data-mb-exercise="ch23-ex04">

对确定门槛 $t$，令 $d=\mu-t$，把式 (23.2) 的上下界合并成得分 $r_\lambda(t)$ 与 $d$ 的一个偏移不等式（可以保留二次项）。若方差上界报成实际方差的一半，指出证明中哪一步失效，不需要举一个区间确实漏盖的数值反例。

</div>

<div data-mb-exercise="ch23-ex05">

在文末罕见尖峰模型里，令 $0<\delta<1/4$、$\epsilon=2\delta/n$。证明以至少 $\delta$ 的概率普通样本均值的绝对误差至少为 $\sqrt{v/(2n\delta)}$，并与 (23.3) 的尺度比较。

</div>

## 延伸阅读

[Olivier Catoni, *Challenging the empirical mean and empirical variance: A deviation study*](https://doi.org/10.1214/11-AIHP454) 发展了以有界二阶矩给均值的高置信偏差保证；本章给出一套较直接的包络证明与可计算的半径。
