# 第九章　哪些路径涨落会随观测时间积累

逐次记录跳跃，计数很容易随着时间变大；净计数却未必如此。只有一扇门时，进出净次数最多差一次。若有三扇门组成一圈，系统就能反复同向绕行，净次数才可能积累。我们要算的是长时间观测中电荷、粒子或能量净转移的方差增长率。关键是把只记得起点和终点的量剥离，再把状态依赖的局部平均漂移变成同一个常数。所需的工具只是一组有限线性方程。

## 9.1 从每一跳到总流

沿用[第六章](06_stationary_currents_and_cycle_affinities.md)的连通有限图、正向与反向皆正的转移率 $k_{ij}$、稳态 $\pi$，但本节**不要求**详细平衡。用 $\mathcal E_\to$ 表示所有允许的有向边；生成元作用于列函数：
$$
(Qf)(i)=\sum_{j:\,(i,j)\in\mathcal E_\to}k_{ij}\bigl(f(j)-f(i)\bigr).
$$
让 $X_t$ 从 $\pi$ 出发。给每个跳跃 $i\to j$ 一个带符号增量 $g_{ij}=-g_{ji}$，路径总流是
$$
I_g(T)=\sum_{0<t\le T:\,X_{t-}\ne X_t}g_{X_{t-},X_t}.
$$
在状态 $i$ 的瞬时流期望率和稳态流期望率分别是
$$
j_g(i)=\sum_{j:\,(i,j)\in\mathcal E_\to} k_{ij}g_{ij},
\qquad \overline j_g=\sum_i\pi_i j_g(i).
$$
它们不可互换：虽然稳态每一刻的分布相同，给定当前状态后的平均下一跳仍可能因状态而异。

**命题 9.1（泊松校正）。** 存在唯一满足 $\sum_i\pi_i h_g(i)=0$ 的函数 $h_g$，使 $Qh_g=\overline j_g-j_g$。令
$$
\widehat g_{ij}=g_{ij}+h_g(j)-h_g(i).
$$
则 $\sum_{j:(i,j)\in\mathcal E_\to}k_{ij}\widehat g_{ij}=\overline j_g$ 对每个状态 $i$ 成立；路径上 $I_{\widehat g}(T)=I_g(T)+h_g(X_T)-h_g(X_0)$。

**证明。** 若 $Qf=0$，在 $f$ 最大的顶点，每一跳造成的差都不为正。正率的所有邻点必须同取最大值；连通性于是使 $f$ 为常数。所以 $Q$ 的秩为顶点数减一；因 $\pi Q=0$，其像就是 $\pi$-均值为零的函数空间。右端具有零均值，故可解，减去解的均值即可唯一选定。定义 $\widehat g$ 后，局部率和改变量恰是 $Qh_g$；将跳跃中的函数差逐项相消，就得到路径恒等式。

## 9.2 长时方差可以按边一次求和

**定理 9.2（稳态流的协方差率）。** 对同一条稳态路径上的两个增量 $g,d$，分别用命题 9.1 校正。则
$$
\mathbb E_\pi I_g(T)=T\overline j_g,\qquad
\lim_{T\to\infty}\frac{\operatorname{Cov}_\pi(I_g(T),I_d(T))}{T}
= \sum_{(i,j)\in\mathcal E_\to}\pi_i k_{ij}\widehat g_{ij}\widehat d_{ij}.
$$
特别地，长时方差率为零，当且仅当 $g$ 是某个顶点函数的差，即 $g_{ij}=f(j)-f(i)$。

**证明。** 先固定 $g$。取常数 $\Lambda>0$ 大于所有总流出率；可以用率 $\Lambda$ 的 Poisson 时钟和转移矩阵 $I+Q/\Lambda$ 产生 $X_t$，时钟到了而状态不动时计零增量。这给出所需跳率。在长 $\epsilon$ 的短区间，恰一个时钟的概率是 $\Lambda\epsilon+O(\epsilon^2)$；两个以上时钟的次数和次数平方在该事件上的期望都是 $O(\epsilon^2)$。有限图使 $\widehat g$ 有界，所以给定当前状态 $i$ 时，
$$
\mathbb E[\Delta I_{\widehat g}\mid X_t=i]
=\epsilon\,\overline j_g+O(\epsilon^2),\qquad
\mathbb E[(\Delta I_{\widehat g})^2\mid X_t=i]
=\epsilon\sum_j k_{ij}\widehat g_{ij}^{\,2}+O(\epsilon^2),
$$
此处求和限于允许的出边，误差常数对状态一致。第一个等式减去 $\epsilon\overline j_g$ 后，把任意时间区间均分为 $n$ 份，用马尔可夫性和条件期望的塔式法则相加，条件期望余项绝对值为 $O(1/n)$。因此 $M_T=I_{\widehat g}(T)-T\overline j_g$ 是平方可积的零均值鞅。从稳态出发时端点差期望为零，故 $\mathbb E_\pi I_g(T)=T\overline j_g$。

在 $[0,T]$ 的等分中，不同时段的 $M$ 增量两两正交。常数漂移的扣除不改变二阶条件矩的 $\epsilon$ 项。用上面的短时间二阶式与每一时刻均服从 $\pi$ 的事实，令步长趋零，得
$$
\mathbb E_\pi M_T^2=T\sum_{(i,j)\in\mathcal E_\to}\pi_i k_{ij}\widehat g_{ij}^{\,2}.
$$
端点差有界，因而将 $M_T$ 换回 $I_g(T)-T\overline j_g$ 后，交叉项至多 $O(\sqrt T)$，端点平方项至多 $O(1)$。除以 $T$ 即得方差率。校正关于 $g$ 线性，故对 $g+d$ 和 $g-d$ 的方差率做极化得到协方差公式。每条允许边的 $\pi_i k_{ij}>0$，故方差率为零正好等价于 $\widehat g=0$，此时 $g$ 是 $-h_g$ 的函数差。反过来，若 $g_{ij}=f(j)-f(i)$，每条路径上的总流等于 $f(X_T)-f(X_0)$，从而长时方差率为零。

长时方差率不是对每个固定 $T$ 的精确方差公式；若校正端点项不为零，有限时间仍可出现显著差异。这里也未证明正态极限，不能只由方差增长率断言渐近正态。

## 9.3 平衡下：绕行不变量与并联通道

现在另假设详细平衡。对一条无向边任取一个方向，记这样的边集合为 $\mathcal E$，并定义边电导 $c_{ij}=\pi_i k_{ij}=\pi_j k_{ji}$。这只是网络计算中的系数名称，不要求真实系统是电路。此时 $\overline j_g=0$，校正场满足 $\sum_j c_{ij}\widehat g_{ij}=0$。

**命题 9.3（方差等于最小边平方和的两倍）。** 在详细平衡下，
$$
\lim_{T\to\infty}\frac{\operatorname{Var}_\pi(I_g(T))}{T}
=2\min_f\sum_{(i,j)\in\mathcal E} c_{ij}\bigl(g_{ij}+f(j)-f(i)\bigr)^2.
$$
极小函数为 $h_g$ 加任意常数。

**证明。** 对任意顶点函数 $u$，逐边收集起点和终点项，得到
$$
\sum_{(i,j)\in\mathcal E}c_{ij}\widehat g_{ij}(u(j)-u(i))
=-\sum_i u(i)\sum_j c_{ij}\widehat g_{ij}=0.
$$
所以把 $f=h_g+u$ 代入平方和，交叉项为零，只增加非负的 $\sum_{(i,j)\in\mathcal E}c_{ij}(u(j)-u(i))^2$。它为零当且仅当 $u$ 在连通图上常值。定理 9.2 按两个方向计数，每条无向边恰贡献两次，给出系数 $2$。

**例 9.4（长时只记得绕了一圈多少）。** 对一个用 $\ell\ge3$ 个点组成的环，按同一绕行方向给每条边电导 $c_e$ 和增量 $g_e$。校正后的有向边流 $c_e\widehat g_e$ 在每个顶点守恒，因而恒等于某个 $J$。顶点函数差绕一圈相消，所以 $\sum_e g_e=\sum_e\widehat g_e=J\sum_e c_e^{-1}$。代回方差率得到
$$
\lim_{T\to\infty}\frac{\operatorname{Var}_\pi(I_g(T))}{T}
= \frac{2(\sum_e g_e)^2}{\sum_e c_e^{-1}}.
$$
等价的边计数可从某一扇门移到另一扇门，绕行总增量相同，方差增长也相同。反之，在一棵树上无论怎样选反对称边增量，总能沿唯一树路定义顶点函数使其成为函数差，长时方差率皆为零。

## 习题

<div data-mb-exercise="ch09-ex01">

**习题 9.1。** 两状态之间转移率均为 $k>0$，记 $0\to1$ 的增量为 $1$，反向为 $-1$。从均匀稳态出发，求 $I_g(T)$ 的期望、精确有限时方差及长时方差率。

</div>

<div data-mb-exercise="ch09-ex02">

**习题 9.2。** 把任意顶点函数 $f$ 的差加到 $g$ 上，得到 $g'_{ij}=g_{ij}+f(j)-f(i)$。证明 $\overline j_{g'}=\overline j_g$，且命题 9.1 校正后的边增量完全相同，而不只方差相同。

</div>

<div data-mb-exercise="ch09-ex03">

**习题 9.3。** 三点按 $A\to B\to C\to A$ 成环，顺向率均为 $2$，逆向均为 $1$。仅给 $A\to B$ 增量 $1$ 与逆向 $-1$，其余为零。求 $\overline j_g$、$h_g$ 及长时方差率。

</div>

<div data-mb-exercise="ch09-ex04">

**习题 9.4。** 三点环的稳态均匀，三条边的双向转移率依次为 $1,2,4$。只记录第一条边的净流，求长时方差率。若改成每条边顺向通过都计 $1$，方差率是多少？

</div>

<div data-mb-exercise="ch09-ex05">

**习题 9.5。** 连通有限图上，证明「沿任意闭走法的增量总和为零」与「每条路径的总流只取决于起点与终点」等价，并说明这两者为什么等价于稳态长时方差率为零。

</div>
