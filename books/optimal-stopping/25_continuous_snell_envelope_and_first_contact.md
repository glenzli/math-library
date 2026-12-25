# 第二十五章　网格越加越细，连续时间究竟该何时停

给一台仪器设置定时读数时，可以从最后一格倒推，找出第一次值得收下的读数。网格变细，各次计算得到的最优值会逼近随时可以停止的价值，但按不同网格找到的时刻未必排成一列。单靠最优值的误差，仍无法指出连续读数下何时该按停止键。现在把「在这一刻立即停止」放进每一张网格估值表，让整条估值曲线都能比较。控制曲线的误差后，就能用它与收益第一次相等的时刻给出可执行的规则。

## 25.1　今刻或未来的网格点

固定 $0<T<\infty$，在滤过概率空间 $(\Omega,\mathcal F,(\mathcal F_s)_{0\le s\le T},\mathbb P)$ 上观察实值适应过程 $R$。假定滤过完备，且 $R$ 路径几乎处处连续。补齐零事件后可取处处连续的版本。设
$$
U=\sup_{0\le s\le T}|R_s|\in L^2(\mathbb P).
$$
此外要求对每个 $Z\in L^2(\mathcal F_T)$，鞅 $s\mapsto\mathbb E[Z\mid\mathcal F_s]$ 有连续版本。这个条件有关信息如何到达，收益曲线连续属于另一项假设。下文会对布朗运动的完备自然滤过验证连续版本条件，并用一个突然揭示信息的例子说明其作用。

给定确定时刻 $s$，记 $\mathcal T_{s,T}$ 为取值于 $[s,T]$ 的停时集合，定义条件停止值
$$
S_s=\operatorname*{ess\,sup}_{\tau\in\mathcal T_{s,T}}\mathbb E[R_\tau\mid\mathcal F_s].
\tag{25.1}
$$
本质上确界指几乎处处意义下的最小随机上界。结论中将直接构造这样的上界。每个停时收益都由 $U$ 控制，$R_\tau$ 的可测性和停时信息沿用[第五章](05_continuous_stopping_and_dyadic_approximation.md)。可以立即停止，也必须在 $T$ 之前或恰在 $T$ 停止。

取嵌套网格 $D_n=\{t_i=iT/2^n:0\le i\le2^n\}$，网格宽度 $\Delta_n=T/2^n$。记 $Z^n_{t_i}$ 为只能在该网格上停时的条件价值。其递推为 $Z^n_T=R_T$，以及
$$
Z^n_{t_i}=\max\bigl(R_{t_i},\,\mathbb E[Z^n_{t_{i+1}}\mid\mathcal F_{t_i}]\bigr),\qquad i<2^n .
$$
这是[第三章](03_doob_decomposition_and_stopping_duality.md)的有限步最早接触规则。给定任何网格时刻，按等式比较立即收益与条件继续值，直到首次选择停止，即可实现相应值。因为 $|R_{t_i}|\le\mathbb E[U\mid\mathcal F_{t_i}]$，倒推也给出 $|Z^n_{t_i}|\le\mathbb E[U\mid\mathcal F_{t_i}]$，所以这些网格变量都平方可积。

在 $s\in[t_i,t_{i+1})$ 时，放行两种选择。可以今刻停，也可以等到下一网格点再继续用网格规则。于是定义
$$
S^n_s=\max\!\left(R_s,\,\mathbb E[Z^n_{t_{i+1}}\mid\mathcal F_s]\right),\qquad
S^n_T=R_T .
\tag{25.2}
$$
第二项包含从下一网格点开始的全部可行规则。对任一这样的策略，是否今刻停由 $\mathcal F_s$ 决定。若继续，由下一网格点的最优值和塔式法则，其条件收益至多为第二项。因此所有这些策略的条件收益都被两项的最大值上挡。在时刻 $s$ 先用两项大小选择这两种行动，再按网格最早接触停止，给一个合法停时 $\tau_n(s)$，满足 $\mathbb E[R_{\tau_n(s)}\mid\mathcal F_s]=S^n_s$。在网格点 $t_i$，式 (25.2) 恰给 $Z^n_{t_i}$。

对每个 $i$，为条件期望项选择连续版本。走到区间右端时，继续值趋于 $Z^n_{t_{i+1}}$，它至少是 $R_{t_{i+1}}$，所以左极限正是下一网格点的值。在网格点右侧，递推式给出相同的起点。只须在可数个网格上的端点取共同的全测事件，便得到每个 $S^n$ 的连续适应版本。

## 25.2　由连续模控制整条价值曲线

设 $\omega_n=\omega_R(\Delta_n)$ 是[第五章](05_continuous_stopping_and_dyadic_approximation.md)的路径连续模。因为 $0\le\omega_n\le2U$，且 $\omega_n\downarrow0$ 几乎必然，所以 $\omega_n\to0$ 于 $L^2$。记 $K^n_s=\mathbb E[\omega_n\mid\mathcal F_s]$ 的连续版本。

**定理 25.1（连续 Snell 包络）。** 在以上假设下，$S^n$ 几乎必然于 $[0,T]$ 上一致收敛到连续适应过程 $S$，且对每个确定的 $s$，$S_s$ 实现 (25.1)。过程 $S$ 是上鞅并支配 $R$，满足
$$
0\le S_s-S^n_s\le K^n_s\quad(0\le s\le T),\qquad
\bigl\|\sup_{s\le T}|S_s-S^n_s|\bigr\|_2\le 2\|\omega_n\|_2 .
\tag{25.3}
$$
它还是支配 $R$ 的连续上鞅中逐时最小者，比较的上鞅 $N$ 要求 $\mathbb E\sup_{s\le T}|N_s|<\infty$。

**证明。** 给定确定的 $s$ 与任意 $\tau\in\mathcal T_{s,T}$，在 $D_n$ 上对 $\tau$ 向上取整得 $\widehat\tau_n$。它是停时，且为今刻或未来网格规则中可以采用的一种。由路径连续模，
$$
\mathbb E[R_\tau\mid\mathcal F_s]
\le \mathbb E[R_{\widehat\tau_n}\mid\mathcal F_s]+K^n_s
\le S^n_s+K^n_s .
$$
应用于 $\tau_m(s)$，再利用嵌套网格，使 $0\le S^m_s-S^n_s\le K^n_s$ 对 $m\ge n$ 成立。这个比较先在可数稠密时刻和全部 $m,n$ 上取共同事件，再由连续版本推广到整个区间。$K^n$ 非负且随 $n$ 不增，也可用同样的方法同时成立。另外，按 $S^n_s$ 的最优停时表示，有 $|S^n_s|\le\mathbb E[U\mid\mathcal F_s]$，连续版本把它推广到全部时刻。

第五章引理 5.2 给出 $\|\sup_s K^n_s\|_2\le 2\|\omega_n\|_2\to0$。由于这些路径上确界随层数不增，极限几乎必然为零。因此 $S^n$ 几乎必然一致 Cauchy，连续极限 $S$ 给出 (25.3)。在固定的 $s$，所有条件候选值都被 $S_s$ 上挡，另一方面 $S^n_s$ 本身是一个候选值，取极限便得到 (25.1) 的最小上界性质。并且 $|S_s|\le\mathbb E[U\mid\mathcal F_s]$，所以 $S$ 的路径上确界由同一个平方可积鞅控制。

证明上鞅性质时，取确定的 $s\le t$。对时刻 $t$ 的网格最优停时用塔式法则，
$$
\mathbb E[S^n_t\mid\mathcal F_s]=\mathbb E[R_{\tau_n(t)}\mid\mathcal F_s]\le S_s .
$$
因为 $\tau_n(t)\ge t\ge s$，它也是时刻 $s$ 可选的停时。让 $n$ 增大，用可积上界取条件期望的极限，得到 $\mathbb E[S_t\mid\mathcal F_s]\le S_s$。可立即停止保证 $S_s\ge R_s$。对任意题设中的比较上鞅 $N$，第五章定理 5.1 给 $\mathbb E[R_\tau\mid\mathcal F_s]\le\mathbb E[N_\tau\mid\mathcal F_s]\le N_s$。取本质上确界得 $S_s\le N_s$。这些版本在可数稠密时刻之外的顺序，仍由路径连续性保留。

连续插值与上鞅性质在证明里承担不同任务。式 (25.2) 保留每个时刻的立即选择，给误差一个能逐路径比较的连续曲线。上鞅不等式来自极限允许的所有停止机会与塔式法则。

## 25.3　第一次接触就是一份最优规则

**定理 25.2（最早接触）。** 在定理 25.1 的假设下，从任意确定时刻 $s$ 开始，
$$
\tau^*(s)=\inf\{t\in[s,T]:S_t=R_t\}
\tag{25.4}
$$
是停时，并满足 $\mathbb E[R_{\tau^*(s)}\mid\mathcal F_s]=S_s$。任何达到这个条件值的停时都几乎必然不早于 $\tau^*(s)$。对任意停时 $s\le\sigma\le\tau^*(s)$，有 $\mathbb E[S_{\tau^*(s)}\mid\mathcal F_\sigma]=S_\sigma$。

**证明。** 记 $\tau^*=\tau^*(s)$。由 $S_T=R_T$，接触集合非空。对确定的 $t\in[s,T]$，$\{\tau^*\le t\}$ 恰是连续函数 $S-R$ 在 $[s,t]$ 上的最小值为零的事件。可在可数稠密时刻加上区间端点求该最小值的下确界，故事件属于 $\mathcal F_t$。$S-R$ 连续，所以在 $\tau^*$ 确实取零。

对 (25.2) 选取先前构造的最早网格规则 $\tau_n=\tau_n(s)$。若它在 $s$ 即停止，则 (25.2) 的立即收益分支取等。否则它按网格首次接触停止。因此两种情况下都有 $S^n_{\tau_n}=R_{\tau_n}$。由 (25.3)，
$$
0\le S_{\tau_n}-R_{\tau_n}\le \sup_{t\le T}|S_t-S^n_t|\longrightarrow0
\qquad\text{几乎必然}.
$$
在每条满足上述收敛的路径上，取沿 $\liminf_n\tau_n$ 收敛的子列。由连续性，这个极限时刻也满足 $S-R=0$，因而 $\liminf_n\tau_n\ge\tau^*$。于是停时 $\eta_n=\tau_n\wedge\tau^*$ 几乎必然趋于 $\tau^*$。

第五章定理 5.1 用于 $\eta_n\le\tau_n$，给 $\mathbb E S_{\eta_n}\ge\mathbb E S_{\tau_n}$。由共同可积上界及连续性，$\mathbb E S_{\eta_n}\to\mathbb E S_{\tau^*}$。另一方面，$\mathbb E R_{\tau_n}=\mathbb E S_s^n\to\mathbb E S_s$，且 (25.3) 使 $\mathbb E(S_{\tau_n}-R_{\tau_n})\to0$。所以 $\mathbb E S_{\tau^*}\ge\mathbb E S_s$。再对 $s\le\tau^*$ 使用可选抽样，$\mathbb E[S_{\tau^*}\mid\mathcal F_s]\le S_s$，两边期望相等迫使条件式取等。用接触处 $S_{\tau^*}=R_{\tau^*}$ 得最优性。

若另一个停时 $\tau$ 也达到条件值，则 $\mathbb E R_\tau=\mathbb E S_s$，而可选抽样使 $\mathbb E S_\tau\le\mathbb E S_s$。因 $S_\tau-R_\tau\ge0$，它必须几乎必然为零，从而 $\tau\ge\tau^*$。对 $s\le\sigma\le\tau^*$，两次可选抽样给 $\mathbb E S_s\ge\mathbb E S_\sigma\ge\mathbb E S_{\tau^*}=\mathbb E S_s$。条件不等式 $\mathbb E[S_{\tau^*}\mid\mathcal F_\sigma]\le S_\sigma$ 的两边均有上述共同期望，故也是等式。

## 25.4　布朗信息如何满足连续版本条件

取 $B$ 为标准布朗运动，信息为其自然滤过补齐零事件。给定一个有限时刻组 $t_1,\ldots,t_k$ 和有界连续函数 $\phi$，对终值 $Z=\phi(B_{t_1},\ldots,B_{t_k})$，可用一条独立的布朗运动 $\widehat B$ 对未来增量积分。条件期望在时刻 $s$ 的版本是
$$
\mathbb E_{\widehat B}\!\left[
\phi\bigl((B_{t_j\wedge s}+\widehat B_{(t_j-s)_+})_{1\le j\le k}\bigr)\right],
\qquad (a)_+=\max(a,0).
$$
已到的时刻用实际读数，未到的时刻按从 $B_s$ 起步的联合增量平均。两条布朗路径连续且 $\phi$ 有界连续，所以控制收敛给出上式沿 $s$ 的连续性。

有界连续的这种有限读数函数在 $L^2(\mathcal F_T)$ 中稠密。布朗路径连续使终端信息由有理时刻及 $T$ 的读数生成。固定有限组读数时，闭集指标可用到闭集距离的有界连续函数逐点逼近。在 $L^2$ 闭包里，指标对应的事件族对取补、取可列不交并闭合。闭集对有限交闭合并生成 Borel 集，由[《测度与积分》第七章引理 7.5 的 $\pi$–$\lambda$ 定理](https://github.com/glenzli/math-library/blob/main/books/measure-and-integration/07_product_measures_and_tonelli.md)，可将逼近推广到所有有限读数事件的指标。有限读数事件形成生成终端信息的代数，再用这一方法和简单函数逼近得稠密性，零事件的完备化不改变 $L^2$ 等价类。

对任意 $Z\in L^2(\mathcal F_T)$，选这种终值 $Z_j$ 使 $\|Z_j-Z\|_2\le 2^{-2j}$。按第五章引理 5.2，相邻两个连续条件期望鞅在路径最大值 $L^2$ 范数中的距离至多 $2\|Z_{j+1}-Z_j\|_2$。这些上界可求和，所以相邻最大差的和几乎必然有限，得到连续的统一极限。固定时刻用 $L^2$ 收敛识别极限，就得到 $s\mapsto\mathbb E[Z\mid\mathcal F_s]$ 的连续版本。

**例 25.3（警戒线触发后，收益已被冻结）。** 令 $B_0=0$，$H=\inf\{t\ge0:|B_t|=1\}$，并记 $R_t=B_{t\wedge H}^2$。它有界且连续。记[第五章习题 5.2](05_continuous_stopping_and_dyadic_approximation.md)的平方鞅为 $M_t=B_t^2-t$。对 $s\le t$，在 $\{H\le s\}$ 上 $M_{t\wedge H}=M_{s\wedge H}$。在 $\{H>s\}$ 上，任意 $\mathcal F_s$ 事件与该事件的交属于 $\mathcal F_{s\wedge H}$，故可选抽样给 $\mathbb E[M_{t\wedge H}\mid\mathcal F_s]=M_{s\wedge H}$。因此 $R$ 是下鞅，固定终点 $T$ 的条件收益在所有停时中最大，$S_t=\mathbb E[R_T\mid\mathcal F_t]$ 是连续鞅。

为了定位随机的接触时刻，对任意停时 $0\le\sigma\le T$，分别对有界鞅 $S_t$ 和 $M_{t\wedge H}$ 用定理 5.1。由 $S_T=R_T$ 以及 $M_{t\wedge H}=R_t-(t\wedge H)$，得到
$$
S_\sigma-R_\sigma=\mathbb E[(T\wedge H)-(\sigma\wedge H)\mid\mathcal F_\sigma].
$$
事件 $\{\sigma<H\wedge T\}$ 可由停止时已知的 $\sigma<T$ 以及 $\sup_{t\le\sigma}|B_t|<1$ 判定，因而属于 $\mathcal F_\sigma$。在该事件上时间差严格为正，故条件期望也严格为正。取 $\sigma=\tau^*(0)$，由接触处差为零，知 $\tau^*(0)\ge H\wedge T$。再取 $\sigma=H\wedge T$，同一等式给差为零，故最早接触恰为 $H\wedge T$。一直等到 $T$ 同样最优，因为触线以后收益不会再改变。

## 习题

<div data-mb-exercise="ch25-ex01">

**练习 25.1（给同一个读数加上时间费）。** 设 $M_t$ 是连续平方可积鞅，$T=1$，滤过满足本章的连续版本条件。对 $c>0$，分别取收益 $R_t^-=M_t-ct$ 与 $R_t^+=M_t+ct$。求任意确定起点 $s$ 的连续包络与最早接触。说明何时还有同样最优的别的停止时刻。

</div>

<div data-mb-exercise="ch25-ex02">

**练习 25.2（网格之间要保留立即停止）。** 取确定收益 $R_t=1-t$、$T=1$ 和 $D_2=\{0,1/4,1/2,3/4,1\}$。求 $Z_t^2$ 在各网格点的值，并计算 $t=1/4$ 刚过之后的纯等待值及式 (25.2) 的值。比较两种插值在 $1/4$ 处的连续性。

</div>

<div data-mb-exercise="ch25-ex03">

**练习 25.3（随机的连续模仍能给统一误差）。** 假设 $|R_t-R_s|\le L|t-s|^\alpha$ 几乎必然对所有 $s,t$ 成立，$L\ge0$、$L\in L^2$。从条件连续模推出 $S_s-S_s^n$ 的逐时条件上界和路径最大误差的 $L^2$ 上界。若 $\alpha=1/2$、$T=1$、$\|L\|_2=3$，按此保证把最大误差控制在 $3/16$ 内，至少应取多大的 $n$？

</div>

<div data-mb-exercise="ch25-ex04">

**练习 25.4（曲线连续，消息却可以突发）。** 取一枚独立的公平硬币，令 $B$ 为其取值 $\pm1$。在 $1/2$ 时刻揭示结果，此前信息平凡，此后一直知道 $B$。设 $R_t=0$ 当 $t\le1/2$，$R_t=(t-1/2)B$ 当 $t>1/2$，最后时刻为 $1$。逐段算出条件价值与从零开始的最早接触。指出连续版本条件如何失效。

</div>

<div data-mb-exercise="ch25-ex05">

**练习 25.5（读数平方以后，为什么等到终点）。** 标准布朗运动从零出发，$T=1$，在其完备自然滤过上令 $M_t=\mathbb P(B_1\ge0\mid\mathcal F_t)$。用独立增量写出 $M_t$ 在 $t<1$ 的式子，说明它有连续版本。若收益为 $R_t=M_t^2$，求包络、初始最优值和最早接触时刻。

</div>

[查看本章题解](SOLUTIONS.md#第二十五章)
