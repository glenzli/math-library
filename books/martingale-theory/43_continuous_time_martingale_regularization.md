# 第四十三章　只在网格上记账，怎样补全整条鞅路径

一条信号在某个时刻突然报告最终读数。在报告前，只能记下它的条件平均。在报告后的任意小一段时间里，读数已经成为过去。要画出这条预测曲线，需要决定报告发生的那一刻取哪个值。若从有理刻度上的记录出发，最自然的办法是取右极限，但记录越密，局部来回折返的机会也越多。能否在同一条路径上把所有右极限同时取出来？

## 43.1 固定时刻相同，整条轨迹还可能不同

设 $(\Omega,\mathcal F,\mathbb P)$ 为概率空间，时间范围为 $[0,T]$，其中 $0<T<\infty$。滤过 $(\mathcal F_t)_{0\le t\le T}$ 是递增的子 $\sigma$-代数族。称滤过满足通常条件，如果 $\mathcal F_0$ 包含所有 $\mathcal F$ 中零概率集的全部子集，且对 $t<T$ 有
$$
\mathcal F_t=\bigcap_{t<s\le T}\mathcal F_s.
$$
前一条件称为完备，后一条件称为右连续。实值鞅 $M=(M_t)_{0\le t\le T}$ 指对每个 $t$，$M_t$ 是 $\mathcal F_t$ 可测且可积的实随机变量，并对所有确定的 $s\le t$ 有 $\mathbb E[M_t\mid\mathcal F_s]=M_s$ 几乎必然。这样 $M_t$ 总是终值 $M_T$ 的条件平均。逐时刻的定义尚未规定 $t\mapsto M_t(\omega)$ 有什么样的规律。

**定义 43.1（修正与不可区分）。** 若对每个确定 $t$ 都有 $\mathbb P(X_t=Y_t)=1$，称 $Y$ 为 $X$ 的一个修正。若存在一个可测的概率一事件，其上 $X_t=Y_t$ 对所有 $t\in[0,T]$ 同时成立，则称二者不可区分。称一条实路径为 càdlàg，如果它在 $[0,T)$ 右连续，且在 $(0,T]$ 每一点都有有限左极限。

**反例 43.2（每次约好时间都看不到的脉冲）。** 取 $T=1$，令 $U$ 在 $(0,1)$ 上均匀分布，滤过始终给出完备的全信息。令 $X_t=\mathbf 1_{\{U=t\}}$。每个固定时刻都有 $X_t=0$ 几乎必然，因此 $X$ 是真鞅，恒零过程是它的修正。可是对每条路径，在随机时刻 $t=U$ 脉冲都为一；该时刻之后的右极限却为零。所以这两个过程并不可区分。图上的单个尖点会在任何确定时刻的概率检验中消失，却会被专门在尖点取样的规则读出。

## 43.2 两个离散结果负责两件事

给定递减的信息域，可以预先知道网格的右极限应选哪个条件平均。[第十五章](15_reverse_martingales_and_exchangeable_frequencies.md)证明了平方可积情形。这里的终值只要求可积，可以先裁掉两端的大值。

**引理 43.3（递减信息下的可积条件平均）。** 设 $\mathcal G_n$ 是递减的子 $\sigma$-代数，$\mathcal G_\infty=\bigcap_{n\ge1}\mathcal G_n$。对每个 $Y\in L^1$，$\mathbb E[Y\mid\mathcal G_n]$ 在 $L^1$ 中趋于 $\mathbb E[Y\mid\mathcal G_\infty]$。

**证明。** 取 $Y^{(K)}=\max(-K,\min(Y,K))$。它有界，故第十五章定理 15.1 给出相应条件期望在 $L^2$ 中收敛，进而在 $L^1$ 中收敛。原条件期望之差用三角不等式估计为
$$
\begin{aligned}
&\big\|\mathbb E[Y\mid\mathcal G_n]-\mathbb E[Y\mid\mathcal G_\infty]\big\|_1\\
&\quad\le 2\|Y-Y^{(K)}\|_1+
\big\|\mathbb E[Y^{(K)}\mid\mathcal G_n]-\mathbb E[Y^{(K)}\mid\mathcal G_\infty]\big\|_1.
\end{aligned}
$$
第一项用了条件期望在 $L^1$ 中的收缩性。先固定 $K$ 令 $n\to\infty$，再用 $|Y-Y^{(K)}|\le |Y|\mathbf 1_{\{|Y|>K\}}$ 令 $K\to\infty$。

信息收缩只处理一串确定时刻。为了在同一条路径上处理任意多的时刻，还需要[第三章](03_martingale_upcrossing_finite.md)的上穿计数。它使取极限前发生的折返能在整张网格上一并核算。

**定理 43.4（有限时域真鞅的 càdlàg 修正）。** 在满足通常条件的滤过上，每条实值可积鞅 $M$ 有适应的 càdlàg 修正 $\widetilde M$，它仍是鞅。任何两个 càdlàg 修正不可区分。

**证明。** 令 $D_n=\{kT/2^n:0\le k\le2^n\}$，$D=\bigcup_{n\ge0}D_n$。先在这些点看 $M$。在每张有限网格上，$|M|$ 是非负次鞅，因为条件期望保序且 $|\mathbb E[Z\mid\mathcal G]|\le\mathbb E[|Z|\mid\mathcal G]$。由[第六章](06_doob_lp_maximal_inequality.md)引理 6.1，
$$
\lambda\,\mathbb P\!\left(\max_{s\in D_n}|M_s|>\lambda\right)\le \mathbb E|M_T|,
\qquad \lambda>0.
$$
网格嵌套，令 $n\to\infty$ 后上式也适用于 $\sup_{s\in D}|M_s|>\lambda$。再令 $\lambda\to\infty$，得到网格上的路径值几乎必然有界。

对有理数 $a<b$，令 $U_n(a,b)$ 为网格 $D_n$ 顺序上的上穿数。第三章命题 3.2 说明加入更多取样点只会增加可配的上穿数；命题 3.8 给
$$
(b-a)\mathbb E U_n(a,b)
\le \mathbb E[(M_T-a)^+]-\mathbb E[(M_0-a)^+].
$$
右端有限且与 $n$ 无关，单调收敛保证 $\sup_n U_n(a,b)<\infty$ 几乎必然。把所有有理阈值对和网格有界的条件取交，得到可测的概率一事件 $A$；其补集属于 $\mathcal F_0$。任取有限个有序的 $D$ 中时刻，都落在某张共同网格中，所以在 $A$ 上，用任意这样的时刻配出的上穿数也受同一上界控制。

固定 $A$ 上的一条路径。若 $t<T$ 的网格右侧上、下极限不等，就可选有理 $a<b$ 严格夹在两者之间。从 $t$ 右侧可以任意接近 $t$ 地找到低于 $a$ 和高于 $b$ 的网格值。为排出任意多个上穿，先选最后一个高值，再往靠近 $t$ 的方向选一个低值，继续反向交替选取，最后按时间正序读出低、高成对的点。若某个 $t>0$ 的网格左侧上、下极限不等，则从左侧按时间正序交替选低、高值，每次选得更接近 $t$。两种情况都能配出任意多个上穿，产生矛盾。因此所有网格单侧极限都存在且有限。

在 $A$ 上，对 $0\le t<T$ 令 $\widetilde M_t$ 为网格点从右方趋向 $t$ 时的极限，在 $T$ 令 $\widetilde M_T=M_T$；在 $A$ 外令整条路径恒为零。若 $D$ 中恰在 $t$ 右侧的一小段内，所有值距右极限不超过 $\varepsilon$，则这段内每个实时间点的右极限也距它不超过 $\varepsilon$，只需从该实时间点向右取仍在小段内的网格点即可。因此新路径在 $t$ 右连续。对任意 $t>0$，从左侧选一小段，在其中每个时间点取右极限时可以让网格点仍在 $t$ 左侧；同样的夹界给出新路径在 $t$ 的左极限，等于原网格的左极限。

还要检验新路径在每个确定时刻沿用原来的条件平均。固定 $t<T$，取严格大于 $t$ 的网格点 $s_n\downarrow t$。对每个 $n$，用 $s_n,s_{n+1},\ldots$ 定义的右极限在 $A$ 上是 $\mathcal F_{s_n}$ 可测的，例外集已经属于 $\mathcal F_0$。所以 $\widetilde M_t$ 对 $\bigcap_n\mathcal F_{s_n}=\mathcal F_t$ 可测。由引理 43.3，$M_{s_n}=\mathbb E[M_T\mid\mathcal F_{s_n}]$ 在 $L^1$ 中趋于 $\mathbb E[M_T\mid\mathcal F_t]=M_t$。同一序列还在 $A$ 上逐点趋于 $\widetilde M_t$；两个依概率极限相等，故 $\widetilde M_t=M_t$ 几乎必然。$T$ 处也有这个等式。由每对确定时刻的等式，$\widetilde M$ 仍是鞅。最后任意两个 càdlàg 修正在可数的 $D$ 上可同时取等，右连续性把等式延及全部 $t<T$，终点 $T$ 已经在 $D$ 中。

## 43.3 报告时刻究竟归哪一边

**例题 43.5（在预定时刻揭晓）。** 取 $T=1$、样本空间 $\Omega=\{-2,2\}$，两点各以概率 $1/2$ 出现，令 $Y(\omega)=\omega$。在 $t_0=1/2$ 之前，信息域平凡；从 $t_0$ 开始，信息域为 $\sigma(Y)$。两种信息域都完备，因为唯一的零概率集是空集。求终值 $Y$ 的条件平均过程及其在 $t_0$ 的左右读数。

**解。** 在 $t<t_0$ 仅能使用 $\mathbb E Y=0$。在 $t\ge t_0$，已揭晓 $Y$，故条件平均为 $Y$。过程在 $t_0$ 的左极限是零，右极限及当时的值都是 $Y$，所以它有 càdlàg 路径。这里的跳幅为 $Y$，几乎必然非零。定理 43.4 给的是有左右极限的画法，揭晓本身仍可以带来一次跳跃。

**反例 43.6（右侧信息提前可见）。** 保留同一例子，但规定 $t_0$ 时信息仍平凡，只在每个 $t>t_0$ 才知道 $Y$。此时 $\mathcal F_{t_0}$ 严格小于 $\bigcap_{s>t_0}\mathcal F_s$。$M_t=\mathbb E[Y\mid\mathcal F_t]$ 依旧是鞅。任何修正在 $t_0$ 都几乎必然等于零，又在任取的一列 $s_n\downarrow t_0$、$s_n>t_0$ 上同时几乎必然等于 $Y$。因此不存在右连续修正。这说明右极限提供的额外信息必须已经计入当时的滤过。

## 习题

[查看本章题解](SOLUTIONS.md#第四十三章)

<div data-mb-exercise="ch43-ex01">

**练习 43.1（两次揭晓）。** 在 $[0,1]$ 上，独立公平符号 $A,B$ 分别于 $1/3,2/3$ 揭晓，并从该刻起纳入信息。令 $Y=A(1+B)$。求 $M_t=\mathbb E[Y\mid\mathcal F_t]$ 的阶梯路径、两个跳幅及 $\sup_{t\le1}|M_t|$ 的分布。

</div>

<div data-mb-exercise="ch43-ex02">

**练习 43.2（把逆向收敛加强到逐条记录）。** 沿用引理 43.3，写 $U_n=\mathbb E[Y\mid\mathcal G_n]$、$U_\infty=\mathbb E[Y\mid\mathcal G_\infty]$。在有限逆序记录 $U_m-U_\infty,\ldots,U_n-U_\infty$ 上应用第六章引理 6.1，证明 $U_n\to U_\infty$ 几乎必然。

</div>

<div data-mb-exercise="ch43-ex03">

**练习 43.3（补入右侧立即可见的信息）。** 设原滤过完备但未必右连续。对 $t<T$ 令 $\mathcal F_{t+}=\bigcap_{t<s\le T}\mathcal F_s$，在 $T$ 令 $\mathcal F_{T+}=\mathcal F_T$。证明新滤过满足通常条件，并说明 $M'_t=\mathbb E[M_T\mid\mathcal F_{t+}]$ 可选 càdlàg 修正。对反例 43.6，求 $M'_{t_0}$ 并比较原值。

</div>

<div data-mb-exercise="ch43-ex04">

**练习 43.4（网格上的最大值界）。** 若定理 43.4 的终值满足 $\mathbb E|M_T|^p<\infty$，其中 $p>1$，证明
$$
\left\|\sup_{0\le t\le T}|\widetilde M_t|\right\|_p
\le\frac{p}{p-1}\|M_T\|_p.
$$
说明为何 $T$ 必须在网格中单独读到。

</div>

<div data-mb-exercise="ch43-ex05">

**练习 43.5（把有限窗口拼到全时间）。** 若 $M$ 是通常条件下 $[0,\infty)$ 上的实值可积鞅，在每个 $[0,n]$ 构造 càdlàg 修正。证明它们能拼出一个全时间的适应 càdlàg 修正，并证明其唯一性到不可区分。

</div>
