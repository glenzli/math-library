# 第九十五章　指数间隔、经验分位过程与 Wasserstein-p 距离的桥极限

本章研究一般 $p\ge1$ 情形的经验 Wasserstein-p 距离。利用第81章的最优分位数耦合，将问题化为经验分位过程的极限。首先建立均匀次序统计量的指数间隔表示及连续随机游走的桥极限，再利用总体分位数函数的正则性得到运输距离的分布极限及其有限正阶矩收敛。

## 95.1 均匀次序统计量的指数表示

令 $U_1,\ldots,U_n$ 独立均匀分布在 $[0,1]$，$U_{(1)}<\cdots<U_{(n)}$ 表示次序统计量。取 $N=n+1$，令 $E_1,\ldots,E_N$ 为独立的均值为一的指数分布随机变量，$S_k=\sum_{j=1}^kE_j$，$S_0=0$。

**定理（指数间隔表示）。** 有联合分布恒等式

$$
(U_{(1)},\ldots,U_{(n)})\overset d=(S_1/S_N,\ldots,S_n/S_N).
$$

**证明。** 排序样本在区域 $0<u_1<\cdots<u_n<1$ 的联合密度为 $n!$，由排序映射将 $n!$ 个排列区域按置换映至同一区域可得。改用间隔坐标 $v_1=u_1$、$v_j=u_j-u_{j-1}$ 与 $v_N=1-u_n$，前 $N-1$ 个间隔的坐标变换行列式为 $1$，因此它们在单纯形 $v_j>0,\sum_{j<N}v_j<1$ 上密度仍为 $n!$。

另一方面令 $e_j=s v_j$，其中 $v_N=1-\sum_{j<N}v_j$、$s>0$，则变换 $(s,v_1,\ldots,v_{N-1})\mapsto(e_1,\ldots,e_N)$ 的 Jacobi 行列式的绝对值为 $s^{N-1}$（从 $N-1$ 个间隔坐标的对应列提取 $s$ 后，再将前 $N-1$ 行逐一加到最后一行即可计算）。指数样本联合密度为 $e^{-s}$，故积分消去 $s$ 得到

$$
\int_0^\infty e^{-s}s^{N-1}\,ds=(N-1)!=n!.
$$

由两组间隔向量的联合分布相同，取相应部分和即得所述恒等式。

## 95.2 连续随机游走的弱收敛与桥极限

在 $[0,1]$ 定义 $B_N$ 为取值 $N^{-1/2}(S_j-j)$ 于 $j/N$ 的折线插值函数。下面证明该过程在连续函数空间中依分布收敛至标准布朗运动 $W$。

先验证有限维收敛。固定有限个递增时刻，相邻时刻所对应网格点之间的中心化指数和相互独立；各段所含求和项的数目除以 $N$ 趋于对应的时刻差。中心极限定理给出各段独立的中心高斯极限，方差为该时刻差。折线插值相对于左端网格点的附加误差，其二阶矩不超过 $1/N$，故依概率趋于零。

再证紧性。记 $Y_j=E_j-1$，有 $\mathbb EY_j=0$，$\mathbb EY_j^2=1$，$\mathbb EY_j^4=9$。任意 $0\le s<t\le1$，增量可写成

$$
B_N(t)-B_N(s)=N^{-1/2}\sum_{j=1}^N\alpha_jY_j,
\qquad 0\le\alpha_j\le1,\quad\sum_j\alpha_j=N(t-s).
$$

展开四次方并利用随机变量独立且中心化，非零期望项只能是同一指标出现四次或两个指标各出现两次，故

$$
\mathbb E\left|\sum_j\alpha_jY_j\right|^4
=9\sum_j\alpha_j^4+6\sum_{i<j}\alpha_i^2\alpha_j^2
\le9\left(\sum_j\alpha_j^2\right)^2.
$$

由此得到 $\mathbb E|B_N(t)-B_N(s)|^4\le9|t-s|^2$。下面由此界证明紧性，任选 $0<\gamma<1/4$。第 $l$ 层二进网格相邻点差超过 $A2^{-\gamma l}$ 的概率，用 Markov 不等式与并集界控制为 $9A^{-4}2^{-(1-4\gamma)l}$；对所有层求和是有限的且随 $A\to\infty$ 趋零。在全部网格增量均不超过相应阈值的事件上，连续路径的二进网格链逼近给出统一的 $\gamma$-Hölder 界：当 $2^{-l-1}<|t-s|\le2^{-l}$ 时，连接两个第 $l$ 层近邻点，再向更细层逼近，增量至多 $2A2^{-\gamma l}+2A\sum_{j>l}2^{-\gamma j}$。加上 $B_N(0)=0$，Arzelà–Ascoli 给出所需的一致紧性。有限维极限唯一决定连续过程分布，所以 $B_N\Rightarrow W$ 于 $C[0,1]$。

令 $H_N$ 为取值 $S_j/S_N$ 于 $j/N$ 的折线插值函数。由两类折线定义可得逐点恒等式

$$
\sqrt N(H_N(t)-t)=\frac{B_N(t)-tB_N(1)}{S_N/N}.
$$

因为 $S_N/N\to1$ 依概率，连续映射定理和 Slutsky 定理给出在 $C[0,1]$ 的收敛

$$
\sqrt N(H_N-\mathrm{id})\Rightarrow B,\qquad B(t)=W(t)-tW(1).
$$

$B$ 是标准布朗桥，协方差 $K(s,t)=\min(s,t)-st$。

## 95.3 经验分位过程与运输距离的极限

选取均匀分布经验分位数函数的版本 $Q_n^U(0)=0$、$Q_n^U(u)=U_{(\lceil nu\rceil)}$（$0<u\le1$）。在指数表示的概率空间上，它在分位参数 $u$ 的值等于 $H_N(k/N)$，其中 $k=\lceil nu\rceil$。参数差 $|k-Nu|\le1$，所以

$$
\|Q_n^U-H_N\|_\infty\le\frac{2\max_{j\le N}E_j}{S_N}.
$$

利用指数分布的尾概率，$\mathbb P(\max_jE_j>L\log N)\le N^{1-L}$，任取 $L>1$。结合大数定律，此误差乘以 $\sqrt n$ 后依概率趋零。于是经验分位数阶梯过程可用连续桥过程近似，特别对每个固定 $1\le p<\infty$ 在可分 Banach 空间 $L^p(0,1)$ 中有

$$
\sqrt n(Q_n^U-\mathrm{id})\Rightarrow B.
$$

同时 $\sqrt n\|Q_n^U-\mathrm{id}\|_\infty$ 依概率有界。

设 $a<b$，总体 $\mu$ 支撑于有限区间 $[a,b]$，其密度在闭区间上具有连续代表 $f$，满足 $f(x)\ge c>0$ 对每个 $x\in[a,b]$ 成立；这里不要求延拓为零的全实线密度在端点处连续。它的分布函数 $F$ 在区间上严格递增，分布函数的逆 $Q$ 延拓至闭单位区间并满足 $Q'(u)=1/f(Q(u))$（端点用单侧导数）。若实际样本为 $X_j=Q(U_j)$，则排序不变，经验分位数函数可取 $Q_n=Q\circ Q_n^U$。由 $Q'$ 的一致连续性，记 $\omega$ 为其连续模，积分型 Taylor 余项给出

$$
\left\|\sqrt n(Q_n-Q)-Q'\sqrt n(Q_n^U-\mathrm{id})\right\|_\infty
\le\sqrt n\|Q_n^U-\mathrm{id}\|_\infty\,
\omega(\|Q_n^U-\mathrm{id}\|_\infty)\to0
$$

依概率。乘法算子 $h\mapsto Q'h$ 在 $L^p$ 上有界，因此

$$
\sqrt n(Q_n-Q)\Rightarrow Z,\qquad Z(u)=\frac{B(u)}{f(Q(u))}.
$$

布朗桥整体取负号不改变其分布；本章的正号约定来自指数间隔表示。

**定理（经验 Wasserstein-p 极限）。** 在上述总体假设下，任意 $1\le p<\infty$ 都有

$$
\sqrt n W_p(\mu_n,\mu)\Rightarrow
\left(\int_0^1\frac{|B(u)|^p}{f(Q(u))^p}\,du\right)^{1/p}.
$$

**证明。** 第81章给出的分位积分公式表明左侧等于 $\|\sqrt n(Q_n-Q)\|_p$。$L^p$ 范数连续，故由上述过程收敛及连续映射定理得结论。

上述条件仅为 $\sqrt n$ 缩放下分布收敛的充分条件，而非必要条件。例如密度在端点消失时 $1/f(Q)$ 可以无界，需要另行估计分位参数靠近端点时的误差。

## 95.4 有限正阶矩的一致控制与收敛

进一步考察随机距离的矩。对任意整数 $m\ge1$，中心化和 $T_k=S_k-k$ 是鞅。将 $T_N^{2m}$ 展开，若某个指标仅出现一次，则相应乘积项的期望为零；非零期望项至多涉及 $m$ 个不同指标，且每个固定阶矩有限。因此 $\mathbb E|T_N|^{2m}\le C_m N^m$。Doob 的 $L^{2m}$ 最大不等式给出

$$
\mathbb E\|B_N\|_\infty^{2m}
=N^{-m}\mathbb E\max_{k\le N}|T_k|^{2m}\le C'_m.
$$

在事件 $S_N\ge N/2$ 上，归一化折线公式给 $\sqrt N\|H_N-\mathrm{id}\|_\infty\le4\|B_N\|_\infty$。此外 $\max_jE_j\le1+2\max_k|T_k|$，故阶梯逼近误差乘 $\sqrt n$ 亦受 $C(1+\|B_N\|_\infty)$ 控制。补事件的概率有指数上界

$$
\mathbb P(S_N<N/2)\le e^{N/2}\mathbb Ee^{-S_N}
=(e^{1/2}/2)^N.
$$

在上述补事件上，均匀经验分位数函数与总体均匀分位数函数的距离至多一，所以 $\sqrt n$ 倍误差的任意固定正阶矩在补事件上的贡献均有多项式因子乘指数衰减项的上界。结合 $Q$ 的 $1/c$-Lipschitz 性，得到对每个 $r>0$

$$
\sup_n\mathbb E\left(\sqrt n\|Q_n-Q\|_\infty\right)^r<\infty.
$$

给定 $r>0$，选取严格更高的矩阶并用上述上界，可知 $(\sqrt n W_p)^r$ 构成均匀可积族。结合弱收敛，得到 $r$ 阶矩收敛。特别在 $p=2$ 时，通过 Tonelli 和桥点态方差，

$$
\lim_n n\mathbb EW_2(\mu_n,\mu)^2
=\int_0^1\frac{u(1-u)}{f(Q(u))^2}\,du.
$$

## 95.5 习题

<div data-mb-exercise="ch95-ex01">

计算指数变量到总和与归一化间隔坐标变换的 Jacobi 行列式，证明 $S_N$ 与归一化间隔独立，并写出单个间隔 $E_j/S_N$ 的均值和方差。

</div>
<div data-mb-exercise="ch95-ex02">

从独立指数矩推导四阶增量界。在二进网格链证明中，为什么需要 $\gamma<1/4$？

</div>
<div data-mb-exercise="ch95-ex03">

证明 $\max_{1\le j\le N}E_j/\log N\to1$ 依概率，并用它验证阶梯分位与连续间隔插值的 $\sqrt n$ 误差趋零。

</div>
<div data-mb-exercise="ch95-ex04">

若 $\mu$ 为 $[a,b]$ 均匀分布，求 $\sqrt nW_2(\mu_n,\mu)$ 的极限分布及 $n\mathbb EW_2^2$ 的极限。求一般 $p$ 的 $n^{p/2}\mathbb EW_p^p$ 极限。

</div>
<div data-mb-exercise="ch95-ex05">

证明各有限正阶矩均有一致上界时，弱收敛的非负统计量的任意有限正阶矩收敛。对归一化指数间隔明确说明总和低于规定阈值的事件为何不会破坏这一结论。

</div>

[本章习题解答](SOLUTIONS.md#第九十五章)
