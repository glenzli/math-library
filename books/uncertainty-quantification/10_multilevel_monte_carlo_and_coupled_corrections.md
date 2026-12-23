# 第十章　大部分样本做得粗，为什么仍能得到精细的平均

估计一段温度曲线的平均响应时，模拟器用细网格跑一次很贵。粗网格跑得快，但只把很多份粗读数平均，偏差不会消失。换一种记账方式：先用粗模拟估总水平，再用快慢两种网格在同一个随机输入下的差来补误差。只要成对读数跟着同一股输入一起涨落，它们的差可以比任何一份都稳定。这样决定样本数时，就不该让每一层都达到同一精度。

## 10.1 两种独立性，不能混为一谈

以 $\mu=\mathbb E Q$ 为目标。第 $\ell$ 层的近似随机输出记 $Q_\ell$。定义 $\Delta_0=Q_0$，在 $\ell\ge1$ 时用**具有指定边缘分布**的配对输出构造 $\Delta_\ell=Q_\ell-Q_{\ell-1}$。同一对里面不要求独立；耦合正是用来减少差的波动。不同层使用独立的样本池，每层内的各对也独立同分布。记 $V_\ell=\operatorname{Var}(\Delta_\ell)$，$C_\ell>0$ 为生成一份差的（或确定，或平均）成本。

**命题 10.1（有限望远镜和）。** 固定最高层 $L$ 与每层样本数 $N_\ell\ge1$，令 $\widehat\mu_L=\sum_{\ell=0}^L\overline\Delta_{\ell,N_\ell}$。则
$$
\mathbb E\widehat\mu_L=\mathbb E Q_L,\quad
\operatorname{Var}(\widehat\mu_L)=\sum_{\ell=0}^L\frac{V_\ell}{N_\ell},\quad
\mathbb E[\mathrm{cost}]=\sum_{\ell=0}^L C_\ell N_\ell .
\tag{10.1}
$$
均方误差为上述方差加 $(\mathbb E Q_L-\mu)^2$。

**证明。** 对每对取期望只用到边缘分布，所以 $\mathbb E\Delta_\ell=\mathbb E Q_\ell-\mathbb E Q_{\ell-1}$，逐层相消只剩 $\mathbb E Q_L$。各层独立、层内样本独立，方差相加并各除样本数；期望成本只需线性相加。最后用均方误差的偏差方差分解。证毕。

若 $Q_\ell=Z+2^{-\ell}W$，可以让同一对共享 $Z,W$；$\Delta_\ell=-2^{-\ell}W$，共同的 $Z$ 完全消掉。用两个彼此独立的输入虽不改变差的均值，却会把两份 $Z$ 的方差叠回来。

## 10.2 给层分配计算量，不是平均分钱

**定理 10.2（固定层数的方差与工作量）。** 令 $S_L=\sum_{\ell=0}^L\sqrt{V_\ell C_\ell}$。给定总方差预算 $\eta^2>0$，若先在正实数样本数下只考虑正方差层，则最小成本为 $S_L^2/\eta^2$，最优实数配置为
$$
N_\ell^\circ=\frac{S_L}{\eta^2}\sqrt{V_\ell/C_\ell}.
\tag{10.2}
$$
取实际整数 $N_\ell=\max(1,\lceil N_\ell^\circ\rceil)$、零方差层也取一份，可保证方差至多 $\eta^2$，成本不超过 $S_L^2/\eta^2+\sum_{\ell=0}^L C_\ell$。若所有层均为零方差，直接每层一份。

**证明。** Cauchy–Schwarz 给 $(\sum V_\ell/N_\ell)(\sum C_\ell N_\ell)\ge S_L^2$。正方差层在两个平方根序列成比例时取等，把预算恰取满得到 (10.2)。上取整不会增加方差，而每层比实数配置多的样本不超过一个，结论成立。零方差不表示差的均值已知，故保留一份。证毕。

这与第六章的分层估计共用一条不等式，但这里的「层」是不同分辨率之差，而不是输入空间的分区。少抽哪一层首先取决于差值的方差与单次成本，不能仅看单层输出的方差。

## 10.3 三个速率决定最高层贵不贵

设 $\alpha,\beta,\gamma>0$，有 $|\mathbb E Q_\ell-\mu|\le b\,2^{-\alpha\ell}$、$V_\ell\le v\,2^{-\beta\ell}$、$C_\ell\le c\,2^{\gamma\ell}$，其中 $b,v,c>0$ 固定。第一条是均值偏差；第二条依赖实际配对；第三条是成本增长。给定目标均方根误差 $\epsilon$，把偏差预算与抽样标准差预算都取为 $\epsilon/\sqrt2$，取满足偏差界的最小 $L\ge0$。

**命题 10.3（三种成本尺度）。** 若 $\alpha\ge\min(\beta,\gamma)/2$，则上述整数配置达到均方根误差至多 $\epsilon$。当 $\epsilon\to0^+$，期望成本上界为
$$
\begin{cases}
O(\epsilon^{-2}),&\beta>\gamma,\\
O(\epsilon^{-2}\log^2(1/\epsilon)),&\beta=\gamma,\\
O(\epsilon^{-2-(\gamma-\beta)/\alpha}),&\beta<\gamma.
\end{cases}
\tag{10.3}
$$

**证明。** 上述两个误差预算经 (10.1) 相加给 $\epsilon^2$。所取 $L=O(\log(1/\epsilon))$，且 $2^L=O(\epsilon^{-1/\alpha})$。有 $S_L\le\sqrt{vc}\sum_{\ell=0}^L2^{(\gamma-\beta)\ell/2}$；依指数的符号，这和依次为 $O(1),O(L+1),O(2^{(\gamma-\beta)L/2})$。代回 (10.2) 给 (10.3) 的三种主成本。整数进位额外不超过 $\sum C_\ell=O(2^{\gamma L})=O(\epsilon^{-\gamma/\alpha})$；当 $\beta\ge\gamma$，假设保证 $\gamma/\alpha\le2$；当 $\beta<\gamma$，假设保证 $\gamma/\alpha\le2+(\gamma-\beta)/\alpha$，额外项均不超过所报量级。证毕。

这些是有速率假设下的成本上界，并非所有粗细网格都有同样的收益。多层路径模拟的原始用途可对读 [Giles 的研究](https://www.maths.ox.ac.uk/node/19107)；这一章只使用独立的样本池与上述可检查的三类界。

## 习题

[本章习题解答](SOLUTIONS.md#第十章)。

<div data-mb-exercise="ch10-ex01">

**练习 10.1。** 若 $Q_\ell=Z+2^{-\ell}W$，$Z,W$ 独立且方差都为一，求共享同一 $(Z,W)$ 时 $\operatorname{Var}\Delta_\ell$，以及两层完全独立重抽时的方差（$\ell\ge1$）。

</div>

<div data-mb-exercise="ch10-ex02">

**练习 10.2。** 两层有 $(V_0,V_1)=(4,1)$、$(C_0,C_1)=(1,4)$，抽样方差预算为 $1/4$。求最优实数配置及成本，并验证这次是否正好可以用整数。

</div>

<div data-mb-exercise="ch10-ex03">

**练习 10.3。** 取 $\alpha=\beta=\gamma=1$。随 $\epsilon\to0^+$，最高层深度、进位额外成本与总成本上界分别是什么尺度？

</div>

<div data-mb-exercise="ch10-ex04">

**练习 10.4。** 一层只有一个样本，取 $Q_0=Z,Q_1=2Z$，且用于两层估计的是同一个 $Z$，$\operatorname{Var} Z=1$。直接算 $\widehat\mu_1$ 方差，并解释为什么 (10.1) 的方差式此时不成立。

</div>

<div data-mb-exercise="ch10-ex05">

**练习 10.5。** 如果没有任何上界约束均值偏差，能否从看见前 $L+1$ 个近似输出的数值都是零，推出对极限均值的非平凡统一误差界？给出确定性反例。

</div>
