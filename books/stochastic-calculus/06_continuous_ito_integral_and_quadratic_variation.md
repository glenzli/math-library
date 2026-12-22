# 第六章　连续的 Itô 积分与二次变差

第三章在每个确定时刻构造了一个积分随机变量。若要沿同一条样本路径观察这些积分，仅知道每个时刻的均方误差还不够：误差可能在时间轴上移动。先用鞅的极大不等式控制整段时间，再看这条连续路径的增量平方和，会得到一个与被积过程有关的、通常是随机的极限。

固定 $0<T<\infty$，沿用[第三章](03_ito_integral_l2_completion.md)的实 Brownian 运动 $B$、滤过 $(\mathcal F_t)_{0\le t\le T}$、简单适应过程的闭包 $\mathcal H_T$ 和范数 $\|H\|_T=(\mathbb E\int_0^T|H_s|^2ds)^{1/2}$。从本章起另假定概率空间和滤过已完备，即所有 $\mathcal F$ 零测集及其子集都属于 $\mathcal F_0$。这样可在一个公共零测集上修改路径而不破坏适应性。不需要右连续性。仍用 $I_t(H)=I_T(\mathbf1_{(0,t]}H)$ 表示第三章的逐时积分等价类。

## 6.1 用终点的均方误差控制整条路径

**引理 6.1（Doob 的 $L^2$ 极大不等式）。** 若 $M$ 是 $[0,T]$ 上的实平方可积鞅，且有几乎必然连续的路径，则
$$
\mathbb E\sup_{0\le s\le T}|M_s|^2\le4\mathbb E|M_T|^2.
$$

**证明。** 先在一个有限确定网格 $0=t_0<\cdots<t_m=T$ 上设 $S=\max_j |M_{t_j}|$。对 $\lambda>0$，按首次超过 $\lambda$ 的位置把 $\{S>\lambda\}$ 分成互不相交的事件 $A_j\in\mathcal F_{t_j}$。由鞅性质和条件 Jensen 不等式，$|M_{t_j}|\le\mathbb E[|M_T|\mid\mathcal F_{t_j}]$，故
$$
\lambda\mathbb P(S>\lambda)\le \sum_j\mathbb E[\mathbf1_{A_j}|M_{t_j}|]
\le\mathbb E[\mathbf1_{\{S>\lambda\}}|M_T|].
$$
对 $\lambda$ 积分，利用非负积分的 Tonelli 定理，
$$
\mathbb E S^2=2\int_0^\infty\lambda\mathbb P(S>\lambda)\,d\lambda
\le2\mathbb E[S|M_T|]\le2\|S\|_2\|M_T\|_2.
$$
有限个平方可积变量的最大值仍平方可积。若 $\|S\|_2>0$，约去它再平方；若等于零，结论也成立。最后取递增的二进网格，网格最大值在连续路径上递增趋于全时段的上确界。由单调收敛定理，得到同一估计。

**定理 6.2（连续积分过程）。** 对每个 $H\in\mathcal H_T$，存在一个适应、几乎必然连续的平方可积鞅 $M^H$，满足每个确定的 $t$ 都有 $M^H_t=I_t(H)$ 几乎必然。它在连续版本中唯一到不可区分，即任意两个这样的版本几乎必然对所有 $t\in[0,T]$ 同时相等。且对 $H,G\in\mathcal H_T$，
$$
\mathbb E\sup_{0\le t\le T}|M_t^H-M_t^G|^2\le4\|H-G\|_T^2 .
$$

**证明。** 对简单过程 $S=\sum_i\xi_i\mathbf1_{(t_i,t_{i+1}]}$，令
$$
M_t^S=\sum_i \xi_i\bigl(B_{t\wedge t_{i+1}}-B_{t\wedge t_i}\bigr).
$$
每一项在 $t\le t_i$ 时为零，在 $t>t_i$ 时用到的系数和增量都对 $\mathcal F_t$ 可测。故过程适应；由 $B$ 的路径性质它几乎必然连续。在各确定时刻，这就是第三章的 $I_t(S)$，故由命题 3.3 是平方可积鞅。对两个简单过程之差用引理 6.1，再用等距，
$$
\left(\mathbb E\sup_{t\le T}|M_t^S-M_t^{\widetilde S}|^2\right)^{1/2}
\le2\|S-\widetilde S\|_T.
$$

给定 $H$，可取简单过程 $S_n$ 使 $\|S_n-H\|_T\le2^{-2n}$。由上式与 Cauchy–Schwarz，$\sum_n \mathbb E\sup_t|M_t^{S_{n+1}}-M_t^{S_n}|<\infty$；Tonelli 定理便说明几乎必然每条这样的路径都具有可求和的一致差，因此连续路径 $M^{S_n}$ 一致趋向连续的 $M^H$。在例外零测集上取零，由完备性，所得过程仍适应。由 Fatou 不等式，对固定 $n$，
$$
\mathbb E\sup_t |M_t^{S_n}-M_t^H|^2
\le4\|S_n-H\|_T^2 .
$$
在每个确定的 $t$，$I_t(S_n)\to I_t(H)$ 于 $L^2$，因此它与上面构造出的 $M^H_t$ 相同；平方可积和鞅性质由第三章的确定时刻结论得到。两条连续版本若在每个确定时刻几乎必然相等，就在一个公共全测集上对稠密的可数时刻同时相等，故整个区间上相等。最后对鞅 $M^H-M^G$ 应用引理 6.1，终点的二阶矩由第三章等距等于 $\|H-G\|_T^2$，得到所需估计。

## 6.2 把积分过程的增量先平方再相加

设 $\pi=\{0=t_0<\cdots<t_n=t\}$ 是确定分割，$|\pi|=\max_i(t_{i+1}-t_i)$。对连续过程 $X$ 记
$$
Q_\pi(X)=\sum_i(X_{t_{i+1}}-X_{t_i})^2 .
$$
以下讨论任意网格趋零的确定分割列，不要求均匀或互相嵌套，也不把收敛结论理解为沿任意随机分割的路径等式。

**定理 6.3（Itô 积分的二次变差）。** 在上述条件下，对 $H\in\mathcal H_T$ 和任意确定的 $0\le t\le T$，
$$
Q_\pi(M^H)\longrightarrow \int_0^t |H_s|^2\,ds
\qquad\text{于 }L^1(\mathbb P),\quad |\pi|\to0.
$$

**证明。** $t=0$ 时为零。先设 $H=S$ 是简单过程且所有系数由常数 $D$ 统一控制。把 $S$ 在 $(0,t)$ 的确定网格点全部插入 $\pi$，得细化 $\pi'$。每一小格 $[u_j,u_{j+1}]$ 上有 $\Delta_j M^S=\xi_j\Delta_j B$，其中 $\xi_j$ 对 $\mathcal F_{u_j}$ 可测。设 $d_j=u_{j+1}-u_j$，则
$$
Q_{\pi'}(M^S)-\int_0^t S_s^2\,ds
=\sum_j \xi_j^2\big((\Delta_j B)^2-d_j\big).
$$
各项给定左端信息时均值为零，因而不同的项在 $L^2$ 中正交。由[第二章](02_brownian_quadratic_variation.md)引理 2.3 的高斯平方方差，每项的二阶矩不超过 $2D^4d_j^2$，故全和的二阶矩不超过 $2D^4t|\pi|$，趋于零。

还要把细化前后的和分开。一次插入 $r$ 于 $[u,v]$ 内，平方和的差为 $2(M_r^S-M_u^S)(M_v^S-M_r^S)$。由 Cauchy–Schwarz 与增量的 Itô 等距，其绝对值的期望不超过 $2D^2\sqrt{(r-u)(v-r)}\le D^2|\pi|$。插入的点数至多为 $S$ 的网格点数，与 $\pi$ 无关，所以两种求和的 $L^1$ 误差趋零。得到有界简单过程的结论。

任给 $H\in\mathcal H_T$，可以取有界简单过程 $S$ 使 $\|H-S\|_T$ 任意小：先用简单过程逼近，再对它的有限个平方可积系数作截断。对任何确定分割，由平方差公式、对随机变量与有限索引的 Cauchy–Schwarz 及分段的 Itô 等距，有
$$
\begin{aligned}
\mathbb E|Q_\pi(M^H)-Q_\pi(M^S)|
&\le \left(\mathbb E\sum_i|\Delta_i M^{H-S}|^2\right)^{1/2}
      \left(\mathbb E\sum_i|\Delta_i M^{H+S}|^2\right)^{1/2}\\
&\le\|H-S\|_T\|H+S\|_T.
\end{aligned}
$$
这里积分版本的线性在每个确定网格点成立，足以比较这些和。目标量之间同样有
$$
\mathbb E\left|\int_0^t(|H_s|^2-|S_s|^2)ds\right|
\le\|H-S\|_T\|H+S\|_T.
$$
两界与网格无关。先固定 $S$ 令网格变细，再使 $\|H-S\|_T$ 任意小，即得结论。

**推论 6.4（二次协变差）。** 对 $H,K\in\mathcal H_T$，沿同样的分割，
$$
\sum_i \Delta_i M^H\,\Delta_i M^K\longrightarrow
\int_0^t H_sK_s\,ds\qquad\text{于 }L^1(\mathbb P).
$$

**证明。** 乘积和是 $\tfrac14(Q_\pi(M^{H+K})-Q_\pi(M^{H-K}))$；这由有限网格上的积分线性与平方差公式得到。对两项应用定理 6.3，并用同一个平方差公式化简极限。

**例 6.5（积分系数可以让二次变差随机）。** 取确定时刻 $0<a<T$，令 $H_s=(1+B_a^2)\mathbf1_{(a,T]}(s)$。系数 $1+B_a^2$ 在 $a$ 时已知，且平方可积，因此这是一个简单过程。对应的连续积分为零直到时刻 $a$，此后为 $(1+B_a^2)(B_t-B_a)$。由定理 6.3，它在 $[0,t]$ 上的二次变差是 $(1+B_a^2)^2(t-a)_+$，而不仅是一个确定的时长。取期望可恢复 $\mathbb E|M_t^H|^2=\mathbb E\int_0^t H_s^2\,ds$，但取期望前的二次变差是随机变量。

## 习题

[查看本章题解](SOLUTIONS.md#第六章)

<div data-mb-exercise="ch06-ex01">

**练习 6.1（只估计超水平概率，可以少一个常数）。** 对引理 6.1 的连续平方可积鞅 $M$，证明对每个 $\lambda>0$，
$$
\mathbb P\{\sup_{t\le T}|M_t|>\lambda\}
\le \lambda^{-2}\mathbb E|M_T|^2 .
$$
可先在有限网格上按首次越线分事件，这次用 $|M_t|^2\le\mathbb E[|M_T|^2\mid\mathcal F_t]$。再写出对 $M^H$ 的相应界。

</div>

<div data-mb-exercise="ch06-ex02">

**练习 6.2（无条件协方差为零，路径上的协变差仍可能随机）。** 固定 $0<a<T$。令 $H_s=B_a\mathbf1_{(a,T]}(s)$、$K_s=\mathbf1_{(a,T]}(s)$。写出两条连续积分过程，计算它们在 $[0,t]$ 上的二次变差和二次协变差。对 $t>a$，比较终点协方差与二次协变差。

</div>

<div data-mb-exercise="ch06-ex03">

**练习 6.3（布朗平方鞅的随机二次变差）。** 定义 $X_t=(B_t^2-t)/2$。用第五章的平方公式和本章的连续版本证明 $X_t=M_t^B$ 对所有 $t$ 几乎必然同时成立，计算其在 $[0,t]$ 的二次变差 $V_t$ 的期望和方差。

</div>

<div data-mb-exercise="ch06-ex04">

**练习 6.4（确定系数只改变时间尺度）。** 设 $h\in L^2([0,T])$ 为确定的实函数，验证 $h\in\mathcal H_T$。证明 $M_t^h$ 在任意有限个相邻确定时段上的增量互相独立、服从中心高斯分布，并给出方差。写出其有限维分布与一个布朗运动作确定时间变换后的关系。

</div>

<div data-mb-exercise="ch06-ex05">

**练习 6.5（连续有限变差部分没有二次变差）。** 设 $A$ 几乎必然具有连续且有限总变差的路径，$H\in\mathcal H_T$。证明沿任意网格趋零的确定分割列，$Q_\pi(A)\to0$ 几乎必然，且 $\sum_i\Delta_i A\,\Delta_i M^H\to0$ 于概率。由此求 $A+M^H$ 的二次变差（在概率收敛意义下）。不假设 $A$ 的总变差可积。

</div>
