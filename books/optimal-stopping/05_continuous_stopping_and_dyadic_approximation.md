# 第五章　连续时间能停在哪一刻：用网格逼近

设观察者一直看着一个连续变化的读数，按下停止键时就记录当时的数。第三章的办法只允许在钟响时按键；钟加密以后，它能逼近一直可按的规则吗？关键不是把一个实数改成邻近的网格点，而是不能在时刻到来之前就决定按键。有了这个区别，连续时间的有界可选停止和停止值近似可以由同一个构造得到，还能指出读数跳变时哪一步失效。

## 5.1　向下取整可能偷看，向上取整可以执行

设 $(\Omega,\mathcal F,\mathbb P)$ 上有递增的信息流 $(\mathcal F_t)_{0\le t\le T}$，$T>0$。为处理几乎处处连续的路径，假定 $\mathcal F_0$ 包含所讨论的零概率事件及其子集；可以在一个共同的零概率例外集上改成连续路径，不影响可测性和期望。随机时刻 $\tau\in[0,T]$ 是停时，如果对每个 $t$ 有 $\{\tau\le t\}\in\mathcal F_t$。停下时可用的信息记为
$$
\mathcal F_\tau
=\{A\in\mathcal F: A\cap\{\tau\le t\}\in\mathcal F_t\text{ 对每个 }t\in[0,T]\}.
$$
当 $\sigma\le\tau$，有 $\mathcal F_\sigma\subseteq\mathcal F_\tau$：和 $\{\tau\le t\}$ 取交已经保证 $\sigma\le t$，可以先与 $\{\sigma\le t\}$ 取交。

取嵌套网格 $D_n=\{jT/2^n:0\le j\le 2^n\}$，间隔 $\Delta_n=T/2^n$。令 $\tau_n$ 为 $D_n$ 中第一个不小于 $\tau$ 的点。若 $t$ 在两格之间，判定 $\tau_n\le t$ 只需判定 $\tau$ 是否不晚于 $D_n$ 中不超过 $t$ 的最后一个点。因此 $\tau_n$ 仍是停时，而且 $0\le\tau_n-\tau\le\Delta_n$。$\tau_n\downarrow\tau$，因为网格一层层细化。向下取整则可能需要知道下一格结束前有没有发生停止，第一题给出这种失败。

本文用到一个可测性事实：若 $X$ 适应且路径连续，则 $X_\tau$ 在 $\mathcal F_\tau$ 中可测。给定确定的 $t$，把 $\tau\wedge t$ 在 $[0,t]$ 的网格上向上取整；这些近似时刻都在 $[0,t]$ 内，且按 $\mathcal F_t$ 中的事件选取确定时刻的 $X$，故对应的取值都在 $\mathcal F_t$ 中可测。由连续性取极限，得 $X_{\tau\wedge t}$ 仍在 $\mathcal F_t$ 中可测。和 $\{\tau\le t\}$ 取交后，这就是 $X_\tau$ 需要满足的可测性。

## 5.2　有界可选停止先要控制随机取值

**定理 5.1（连续路径、可积上确界下的有界可选停止）。** 设 $X$ 是适应的连续路径上鞅，且 $\mathbb E\sup_{0\le t\le T}|X_t|<\infty$。对于 $0\le\sigma\le\tau\le T$ 的两个停时，
$$
\mathbb E[X_\tau\mid\mathcal F_\sigma]\le X_\sigma .
\tag{5.1}
$$
若 $X$ 是鞅，等号成立。若为下鞅，不等号反向。

**证明。** 将两个停时在同一层网格向上取整，仍有 $\sigma_n\le\tau_n$。对任意 $A\in\mathcal F_\sigma$，有 $A\in\mathcal F_{\sigma_n}$。在网格上逐项展开
$$
\mathbf 1_A(X_{\tau_n}-X_{\sigma_n})
=\sum_{j=0}^{2^n-1}
\mathbf 1_{A\cap\{\sigma_n\le t_j<\tau_n\}}\,(X_{t_{j+1}}-X_{t_j}),
\qquad t_j=j\Delta_n .
$$
每个指示事件都在 $\mathcal F_{t_j}$ 中，因而对上鞅，逐项期望都非正。由路径连续和可积上确界，对左边用控制收敛得 $\mathbb E\mathbf 1_AX_\tau\le\mathbb E\mathbf 1_AX_\sigma$。这对每个 $A\in\mathcal F_\sigma$ 成立，且 $X_\sigma$ 具有所需可测性，故得到 (5.1)。鞅时每项等于零，下鞅可对 $-X$ 应用同一结论。证毕。

一个常用的充分条件可以直接从有限网格推出来，而不必先知道整条路径的上确界分布。

**引理 5.2（平方可积鞅有可积路径上界）。** 若 $M$ 是在 $[0,T]$ 上连续的实鞅、$M_T\in L^2$，则
$$
\mathbb E\sup_{0\le t\le T}|M_t|^2\le4\mathbb E|M_T|^2.
\tag{5.2}
$$

**证明。** 固定一层网格，记 $M_n^*=\max_{t\in D_n}|M_t|$。对 $b>0$，把 $\{M_n^*>b\}$ 分割成第一次越过 $b$ 的各个网格事件。某事件在它对应的时刻 $t$ 可测，$\mathbb E(|M_T|\mid\mathcal F_t)\ge|M_t|>b$ 在该事件上成立。相加得 $b\mathbb P(M_n^*>b)\le\mathbb E[|M_T|\mathbf1_{\{M_n^*>b\}}]$。对 $b$ 积分：
$$
\mathbb E(M_n^*)^2
=2\int_0^\infty b\mathbb P(M_n^*>b)\,db
\le2\mathbb E[|M_T|M_n^*].
$$
右边由 Cauchy–Schwarz 控制；网格有限且各 $M_t\in L^2$（$M_t=\mathbb E(M_T\mid\mathcal F_t)$），所以可以约去 $\|M_n^*\|_2$，为零时结论也成立。用网格的稠密性及路径连续，$M_n^*$ 单调趋于路径上确界，单调收敛给 (5.2)。证毕。

定理 5.1 没有说，任意长的停时都可以无条件套用 (5.1)。把 $\tau$ 换成 $\tau\wedge T$ 后怎样让 $T\to\infty$，需要另给控制或只取能由 Fatou 引理保证的方向。下一章的两个无限时域论证会分别处理这件事。

## 5.3　加密网格，停止值能差多少

设 $R_t$ 是连续、适应的收益过程，且 $\mathbb E\sup_{t\le T}|R_t|<\infty$。对 $\delta\ge0$ 定义路径的连续模
$$
\omega_R(\delta)=\sup_{\substack{s,t\in[0,T]\\|s-t|\le\delta}}|R_s-R_t|.
$$
连续路径使这个量可测（可在稠密的可数时刻上逼近），并且 $\omega_R(\delta)\downarrow0$ 当 $\delta\downarrow0$。显然 $\omega_R(\delta)\le2\sup_{t\le T}|R_t|$。

**定理 5.3（网格停止值和连续停止值的差）。** 令
$$
v=\sup_{\tau\in[0,T]\text{ 为停时}}\mathbb E R_\tau,\qquad
v_n=\sup_{\tau\in D_n\text{ 为停时}}\mathbb E R_\tau .
$$
则 $v_n$ 递增，并且
$$
0\le v-v_n\le\mathbb E\omega_R(\Delta_n)\longrightarrow0 .
\tag{5.3}
$$
每个 $v_n$ 可由有限时域的向后递推精确表示。若几乎处处有 $|R_s-R_t|\le L|s-t|^\alpha$，其中 $0<\alpha\le1$、$L$ 是可积的非负随机量，则 $v-v_n\le\mathbb E L\,\Delta_n^\alpha$。

**证明。** 嵌套网格只增加可用策略，所有网格停时也都是连续时域停时，给 $v_n\le v_{n+1}\le v$。反过来，任一 $\tau$ 的取整版本 $\tau_n$ 是合法网格停时，逐路径有 $R_\tau\le R_{\tau_n}+\omega_R(\Delta_n)$。取期望并对 $\tau$ 取上确界得 (5.3)。控制收敛给极限；路径 Hölder 条件可直接估计连续模。有限网格上的收益可积，因此可直接用第三章式 (3.4) 的递推以及定理 3.3 的首次接触证明，不必假定信息只在网格时刻到达。证毕。

**例 5.4（网格足够细不等于先知道何时停止）。** 假设每次实验都有一条读数曲线，其 Lipschitz 常数小于等于 $3$，实验时域为 $T=2$。即使没有连续时域的最优时刻公式，使用间隔 $1/32$ 的网格时，平均最优值至多损失 $3/32$。这个结论只需要整条曲线的变化速度界，不要求观察者预知未来；实际递推仍只用各时刻已有的信息。

式 (5.3) 是对**值**的收敛。它没有把一串网格最优停时自动变成一个连续最优停时，也不说明任意非连续收益下仍能使用相同误差界。要确认具体连续规则最优，可以找一条覆盖收益的上鞅，再验证某个停时恰好达到上界。下一章将完整做一次。

## 习题

[查看本章题解](SOLUTIONS.md#第五章)

<div data-mb-exercise="ch05-ex01">

**练习 5.1（向下取整为何不合法）。** 一枚公平硬币的结果到时刻 $3/4$ 才揭示；在此之前没有这枚硬币的信息。若正面就在 $3/4$ 停，否则在 $1$ 停。验证这是停时，并比较它在网格 $\{0,1/2,1\}$ 上的向下与向上取整。

</div>

<div data-mb-exercise="ch05-ex02">

**练习 5.2（布朗运动的有界停时二阶矩）。** 设 $B_t$ 是从 $0$ 出发的标准布朗运动，其增量独立于过去信息。证明 $B_t^2-t$ 是鞅。用本章结论证明对任意 $0\le\tau\le T$ 的停时有 $\mathbb E B_\tau=0$、$\mathbb E B_\tau^2=\mathbb E\tau$；解释为什么后一个式子也符合可积上确界的要求。

</div>

<div data-mb-exercise="ch05-ex03">

**练习 5.3（光滑峰顶的误差更小）。** 设 $\Theta\in[0,T]$ 在时刻零已知，收益 $R_t=1-(t-\Theta)^2$。求连续停止值及其最优停时，求网格停止的最佳策略，并给出只依赖 $\Delta_n$ 的准确误差上界。构造一个 $\Theta$ 使该上界达到。

</div>

<div data-mb-exercise="ch05-ex04">

**练习 5.4（到终点突然掉下来）。** 令 $T=1$，确定的收益为 $R_t=t$（$t<1$）及 $R_1=0$。求连续停止值与 $D_n$ 上的值，说明连续值虽是网格值的极限，却没有连续最优停时。指出定理 5.3 的哪条假设和哪步证明不能照搬。

</div>

<div data-mb-exercise="ch05-ex05">

**练习 5.5（用一次有界停止估计路径最高点）。** 设 $B_t$ 如练习 5.2，$b,T>0$。由独立高斯增量证明 $e^{\lambda B_t-\lambda^2t/2}$ 是鞅（$\lambda>0$）。对它在第一次到达 $b$ 与 $T$ 中较早时刻使用定理 5.1，得到 $\mathbb P(\sup_{0\le t\le T}B_t\ge b)\le e^{-b^2/(2T)}$。

</div>
