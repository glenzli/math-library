# 第九十五章 指数间隔、经验分位过程与平滑总体的 Wasserstein-p 桥极限

第89至94章从经验分布函数出发研究 Wasserstein-1 的波动。对于一般 $p\ge1$，第81章的最优分位耦合提供另一条自然道路：研究经验分位函数的整个随机误差。本章从指数间隔直接构造分位过程，证明光滑紧支撑总体的桥极限，并建立所有有限正阶矩的一致可积性。

## 95.1 均匀次序统计量的指数表示

令 $U_1,\ldots,U_n$ 独立均匀分布在 $[0,1]$，$U_{(1)}<\cdots<U_{(n)}$ 表示排序结果。取 $N=n+1$，令 $E_1,\ldots,E_N$ 为独立均值一的指数变量，$S_k=\sum_{j=1}^kE_j$，$S_0=0$。

**定理（指数间隔表示）。** 有联合分布恒等式

$$
(U_{(1)},\ldots,U_{(n)})\overset d=(S_1/S_N,\ldots,S_n/S_N).
$$

**证明。** 排序样本在区域 $0<u_1<\cdots<u_n<1$ 的联合密度为 $n!$，因为原来 $n!$ 个排列区域在排序后重合。改用间隔 $v_1=u_1$、$v_j=u_j-u_{j-1}$ 与 $v_N=1-u_n$，前 $N-1$ 个间隔的坐标变换行列式为 $1$，因此它们在单纯形 $v_j>0,\sum_{j<N}v_j<1$ 上密度仍为 $n!$。

另一方面令 $e_j=s v_j$，其中 $v_N=1-\sum_{j<N}v_j$、$s>0$，则变换 $(s,v_1,\ldots,v_{N-1})\mapsto(e_1,\ldots,e_N)$ 的绝对 Jacobian 为 $s^{N-1}$（从 $N-1$ 个间隔列提出 $s$ 后，把前 $N-1$ 行加到最后一行即可计算）。指数样本联合密度为 $e^{-s}$，故积分消去 $s$ 得到

$$
\int_0^\infty e^{-s}s^{N-1}\,ds=(N-1)!=n!.
$$

两份间隔向量分布相同，对其取部分和即得定理。

## 95.2 连续随机游走与桥

在 $[0,1]$ 定义 $B_N$ 为取值 $N^{-1/2}(S_j-j)$ 于 $j/N$ 的折线插值。它的连续路径分布弱收敛为标准布朗运动 $W$。

先验证有限维收敛。固定有限个递增时刻，相邻取整时刻之间的中心化指数和相互独立；长度除以 $N$ 趋于对应的时刻差。中心极限定理给出各段独立的中心高斯极限，方差为该时刻差。每个折线端点的附加误差，其二阶矩不超过 $1/N$，所以可忽略。

再证紧性。记 $Y_j=E_j-1$，有 $\mathbb EY_j=0$，$\mathbb EY_j^2=1$，$\mathbb EY_j^4=9$。任意 $0\le s<t\le1$，增量可写成

$$
B_N(t)-B_N(s)=N^{-1/2}\sum_{j=1}^N\alpha_jY_j,
\qquad 0\le\alpha_j\le1,\quad\sum_j\alpha_j=N(t-s).
$$

展开四次方并利用独立中心化，只有四次同指标及两对指标存活，故

$$
\mathbb E\left|\sum_j\alpha_jY_j\right|^4
=9\sum_j\alpha_j^4+6\sum_{i<j}\alpha_i^2\alpha_j^2
\le9\left(\sum_j\alpha_j^2\right)^2.
$$

由此得到 $\mathbb E|B_N(t)-B_N(s)|^4\le9|t-s|^2$。为说明此界如何保证紧性，任选 $0<\gamma<1/4$。第 $l$ 层二进网格相邻点差超过 $A2^{-\gamma l}$ 的概率，用 Markov 不等式与并集界控制为 $9A^{-4}2^{-(1-4\gamma)l}$；对所有层求和是有限的且随 $A\to\infty$ 趋零。在其补事件上，连续路径的二进链逼近给出统一的 $\gamma$-Hölder 界：当 $2^{-l-1}<|t-s|\le2^{-l}$ 时，连接两个第 $l$ 层近邻点，再向更细层逼近，增量至多 $2A2^{-\gamma l}+2A\sum_{j>l}2^{-\gamma j}$。加上 $B_N(0)=0$，Arzelà–Ascoli 给出紧集上的一致控制。有限维极限唯一决定连续过程分布，所以 $B_N\Rightarrow W$ 于 $C[0,1]$。

令 $H_N$ 为取值 $S_j/S_N$ 于 $j/N$ 的折线。逐点由定义可得精确恒等式

$$
\sqrt N(H_N(t)-t)=\frac{B_N(t)-tB_N(1)}{S_N/N}.
$$

因为 $S_N/N\to1$ 依概率，连续映射定理和 Slutsky 定理给出在 $C[0,1]$ 的收敛

$$
\sqrt N(H_N-\mathrm{id})\Rightarrow B,\qquad B(t)=W(t)-tW(1).
$$

$B$ 是标准布朗桥，协方差 $K(s,t)=\min(s,t)-st$。

## 95.3 从间隔回到总体分位过程

给经验均匀分位函数取版本 $Q_n^U(0)=0$、$Q_n^U(u)=U_{(\lceil nu\rceil)}$（$0<u\le1$）。在指数表示的概率空间上，它在百分位 $u$ 的值为 $H_N(k/N)$，其中 $k=\lceil nu\rceil$。参数差 $|k-Nu|\le1$，所以

$$
\|Q_n^U-H_N\|_\infty\le\frac{2\max_{j\le N}E_j}{S_N}.
$$

对指数尾，$\mathbb P(\max_jE_j>L\log N)\le N^{1-L}$，任取 $L>1$。结合大数定律，此误差乘 $\sqrt n$ 后趋零依概率。于是实际阶梯过程可用连续桥过程近似，特别对每个固定 $1\le p<\infty$ 在可分 Banach 空间 $L^p(0,1)$ 中有

$$
\sqrt n(Q_n^U-\mathrm{id})\Rightarrow B.
$$

同时 $\sqrt n\|Q_n^U-\mathrm{id}\|_\infty$ 依概率有界。

设总体 $\mu$ 支撑于有限区间 $[a,b]$，具有连续密度 $f$，其下界 $c>0$，即对每个 $x\in[a,b]$ 有 $f(x)\ge c$。它的分布函数 $F$ 在区间上严格递增，逆 $Q$ 延拓至闭单位区间并满足 $Q'(u)=1/f(Q(u))$（端点用单侧导数）。若实际样本为 $X_j=Q(U_j)$，则排序不变，经验分位函数可取 $Q_n=Q\circ Q_n^U$。由于 $Q'$ 一致连续，令 $\omega$ 为其连续模，积分型 Taylor 余项给出

$$
\left\|\sqrt n(Q_n-Q)-Q'\sqrt n(Q_n^U-\mathrm{id})\right\|_\infty
\le\sqrt n\|Q_n^U-\mathrm{id}\|_\infty\,
\omega(\|Q_n^U-\mathrm{id}\|_\infty)\to0
$$

依概率。乘法算子 $h\mapsto Q'h$ 在 $L^p$ 上有界，因此

$$
\sqrt n(Q_n-Q)\Rightarrow Z,\qquad Z(u)=\frac{B(u)}{f(Q(u))}.
$$

桥可以整体换号而不改变分布；这里来自间隔表示的正号已经统一选定。

**定理（经验 Wasserstein-p 极限）。** 在上述总体假设下，任意 $1\le p<\infty$ 都有

$$
\sqrt n W_p(\mu_n,\mu)\Rightarrow
\left(\int_0^1\frac{|B(u)|^p}{f(Q(u))^p}\,du\right)^{1/p}.
$$

**证明。** 第81章给出的分位积分公式恰表明左侧等于 $\|\sqrt n(Q_n-Q)\|_p$。$L^p$ 范数连续，应用上一过程收敛即可。

这些条件是本章的充分条件，并不是任意分布上 $\sqrt n$ 速率的必要条件。例如密度在端点消失时 $1/f(Q)$ 可以无界，尾区误差就需要另外控制。

## 95.4 全部有限阶矩的收敛

桥极限之外还可以控制随机距离的矩。对任意整数 $m\ge1$，中心化和 $T_k=S_k-k$ 是鞅。将 $T_N^{2m}$ 展开，任何只出现一次的指标都使期望消失；存活项至多涉及 $m$ 个不同指标，且每个固定阶矩有限。因此 $\mathbb E|T_N|^{2m}\le C_m N^m$。Doob 的 $L^{2m}$ 最大不等式给出

$$
\mathbb E\|B_N\|_\infty^{2m}
=N^{-m}\mathbb E\max_{k\le N}|T_k|^{2m}\le C'_m.
$$

在好事件 $S_N\ge N/2$ 上，归一化折线公式给 $\sqrt N\|H_N-\mathrm{id}\|_\infty\le4\|B_N\|_\infty$。此外 $\max_jE_j\le1+2\max_k|T_k|$，故阶梯逼近误差乘 $\sqrt n$ 同样被 $C(1+\|B_N\|_\infty)$ 控制。坏事件概率有指数上界

$$
\mathbb P(S_N<N/2)\le e^{N/2}\mathbb Ee^{-S_N}
=(e^{1/2}/2)^N.
$$

在坏事件上两份均匀分位函数的距离至多一，所以 $\sqrt n$ 倍误差的任意固定正阶坏事件矩都被多项式乘指数项控制。结合 $Q$ 的 $1/c$-Lipschitz 性，得到对每个 $r>0$

$$
\sup_n\mathbb E\left(\sqrt n\|Q_n-Q\|_\infty\right)^r<\infty.
$$

给定 $r>0$，取任意更高的矩阶并用上述上界，得到 $(\sqrt n W_p)^r$ 一致可积。弱收敛因而伴随 $r$ 阶矩收敛。特别在 $p=2$ 时，通过 Tonelli 和桥点态方差，

$$
\lim_n n\mathbb EW_2(\mu_n,\mu)^2
=\int_0^1\frac{u(1-u)}{f(Q(u))^2}\,du.
$$

## 习题

<div data-mb-exercise="ch95-ex01">

计算指数变量到总和和间隔的 Jacobian，证明 $S_N$ 与归一化间隔独立，并写出单个间隔 $E_j/S_N$ 的均值和方差。

</div>
<div data-mb-exercise="ch95-ex02">

从独立指数矩显式推导四阶增量界。在二进链证明中，为什么需要 $\gamma<1/4$？

</div>
<div data-mb-exercise="ch95-ex03">

证明 $\max_{1\le j\le N}E_j/\log N\to1$ 依概率，并用它验证阶梯分位与连续间隔插值的 $\sqrt n$ 误差趋零。

</div>
<div data-mb-exercise="ch95-ex04">

若 $\mu$ 为 $[a,b]$ 均匀分布，求 $\sqrt nW_2(\mu_n,\mu)$ 的极限分布及 $n\mathbb EW_2^2$ 的极限。求一般 $p$ 的 $n^{p/2}\mathbb EW_p^p$ 极限。

</div>
<div data-mb-exercise="ch95-ex05">

证明所有正阶矩有一致上界时，弱收敛的非负统计量的任意有限正阶矩收敛。对归一化指数间隔明确说明坏事件为何不会破坏这一结论。

</div>

[本章习题解答](SOLUTIONS.md#第九十五章)
