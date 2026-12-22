# 第六章　只知道终点的波动，怎样控制途中最大偏移

同一台仪器校正十次。最后一次的累计误差并不大，但中间可能曾经偏离很多，然后才被后面的误差抵消。只检查终点，不能代替检查沿途的最大误差。[第一章](01_introduction_to_martingale_theory.md)给出一次越界的概率界；本章把各个越界高度连起来，约束最大偏移的整个 $p$ 次矩。这让[第五章](05_square_integrable_martingales.md)的平方等距可以用来检查一整段误差，而不是单独一个终点。

## 6.1 先按首次越界取条件，再对高度积分

设 $(\mathcal F_k)_{k=0}^n$ 为概率空间上的递增信息流，有限时域内的实值次鞅记为 $X_k$。它是适应、可积的，满足 $\mathbb E(X_{k+1}\mid\mathcal F_k)\ge X_k$。塔式性质给出 $\mathbb E(X_n\mid\mathcal F_k)\ge X_k$。若 $X_k\ge0$，写
$$
X_n^*=\max_{0\le k\le n}X_k.
$$

**引理 6.1（首次越界后的终点贡献）。** 若 $X$ 是非负次鞅，则对任意 $\lambda>0$，
$$
\lambda\,\Pr(X_n^*\ge\lambda)\le
\mathbb E[X_n\,\mathbf 1_{\{X_n^*\ge\lambda\}}].
$$

**证明。** 令 $A_k$ 为路径第一次达到或超过 $\lambda$ 发生在 $k$ 时的事件，$0\le k\le n$。事件 $A_k$ 属于 $\mathcal F_k$，其上 $X_k\ge\lambda$。由次鞅条件和塔式性质，
$$
\mathbb E[X_n\mathbf 1_{A_k}]
=\mathbb E[\mathbb E(X_n\mid\mathcal F_k)\mathbf 1_{A_k}]
\ge\mathbb E[X_k\mathbf 1_{A_k}]
\ge \lambda\Pr(A_k).
$$
这些事件不交，且并集就是 $\{X_n^*\ge\lambda\}$，求和即得结果。证明没有要求事件 $\{X_n^*\ge\lambda\}$ 在起点已经知道。

**定理 6.2（Doob 的 $L^p$ 最大不等式）。** 设 $1<p<\infty$，且引理 6.1 的非负次鞅满足 $\mathbb E X_n^p<\infty$。则
$$
\|X_n^*\|_p\le\frac{p}{p-1}\|X_n\|_p,\qquad
\|Y\|_p=(\mathbb E|Y|^p)^{1/p}.
$$
特别地，若 $M$ 是实值鞅且 $\mathbb E|M_n|^p<\infty$，则
$$
\left\|\max_{0\le k\le n}|M_k|\right\|_p
\le\frac{p}{p-1}\|M_n\|_p.
$$

**证明。** 首先，由 $0\le X_k\le\mathbb E(X_n\mid\mathcal F_k)$ 与条件 Jensen 不等式，
$\mathbb E X_k^p\le\mathbb E X_n^p$。时域有限且 $(X_n^*)^p\le\sum_{k=0}^n X_k^p$，所以左边的范数有限。

对固定的 $x\ge0$，$x^p=\int_0^\infty p\lambda^{p-1}\mathbf 1_{\{x\ge\lambda\}}\,d\lambda$。用 Tonelli 定理换序，再依引理 6.1，
$$
\begin{aligned}
\mathbb E(X_n^*)^p
&=\int_0^\infty p\lambda^{p-1}\Pr(X_n^*\ge\lambda)\,d\lambda\\
&\le\int_0^\infty p\lambda^{p-2}\mathbb E[X_n\mathbf 1_{\{X_n^*\ge\lambda\}}]\,d\lambda\\
&=\frac{p}{p-1}\mathbb E[X_n(X_n^*)^{p-1}]\\
&\le\frac{p}{p-1}\|X_n\|_p\,\|X_n^*\|_p^{p-1}.
\end{aligned}
$$
第三行仍用 Tonelli，并利用 $p>1$ 时 $\lambda^{p-2}$ 在零附近可积；最后一步是 Hölder 不等式。若最大值范数为零，结论直接成立，否则除以它的 $p-1$ 次幂。对实值鞅，$|M_k|$ 由条件 Jensen 成为非负次鞅，应用同一结论即可。

只把引理右端放宽成 $\mathbb E X_n$ 再积分，是得不到上述强界的：那样会丢掉“同一条路径只在最大值以前的高度参与积分”这一信息。

## 6.2 为什么不能把 $p$ 直接取成 $1$

**例 6.3（终点均值不变，最大值的均值随时间增长）。** 依次揭晓独立的公平二元变量 $B_1,\ldots,B_n$。取 $M_0=1$，$M_k=2^k\mathbf 1_{\{B_1=\cdots=B_k=1\}}$。如果已经有一次零，那么下一项仍然为零；若前面全是一，下一项以概率 $1/2$ 翻倍，以概率 $1/2$ 化为零。因此 $M$ 是非负鞅，且 $\mathbb E M_n=1$。

若前 $j$ 项全是一、第 $j+1$ 项为零（$0\le j<n$），最大值就是 $2^j$，这个事件概率为 $2^{-(j+1)}$；若没有遇到零，最大值为 $2^n$，概率为 $2^{-n}$。于是
$$
\mathbb E M_n^*=\sum_{j=0}^{n-1}2^j2^{-(j+1)}+2^n2^{-n}
=1+\frac n2.
$$
所以不存在与时域 $n$ 无关的有限常数 $C$，使所有非负鞅都满足 $\mathbb E M_n^*\le C\mathbb E M_n$。然而 $\Pr(M_n^*\ge 2^j)=2^{-j}$ 对 $0\le j\le n$ 仍成立；在这些高度上，弱概率界是有效的，甚至可取等。一个个高度的越界概率能控制，并不保证把尾概率对全部高度积分后仍有一个与时域无关的界。

## 6.3 余下的平方量给整段路径的误差界

**命题 6.4（固定时域内的最大偏差）。** 对[第五章](05_square_integrable_martingales.md)的平方可积鞅，若 $0\le m\le n$，令
$$
B_{m,n}=\sum_{k=m+1}^n\mathbb E D_k^2.
$$
则对任意 $\epsilon>0$，
$$
\Pr\!\left(\max_{m\le k\le n}|M_k-M_m|\ge\epsilon\right)\le\frac{B_{m,n}}{\epsilon^2},\qquad
\mathbb E\!\left[\max_{m\le k\le n}|M_k-M_m|^2\right]\le4B_{m,n}.
$$

**证明。** 以 $m$ 为初时刻，$M_k-M_m$ 仍是鞅，它的平方因条件 Jensen 成为非负次鞅。对平方过程用引理 6.1，阈值为 $\epsilon^2$，并将右侧放宽为终点平方的整个期望；这由命题 5.2 等于 $B_{m,n}$。第二式用定理 6.2 的 $p=2$ 形式控制原鞅的最大绝对值，系数 $2$ 在平方后变为 $4$。最后再用命题 5.2 算终点平方期望。

两个界控制的是不同问题。第一个直接问超过指定误差的概率；第二个问最大误差的二阶矩，并不只是对前者随意积分得到的。

**推论 6.5（无限尾段）。** 若 $B_m=\sum_{k>m}\mathbb E D_k^2<\infty$，则
$$
\Pr\!\left(\sup_{k\ge m}|M_k-M_m|>\epsilon\right)\le\frac{B_m}{\epsilon^2},\qquad
\mathbb E\!\left[\sup_{k\ge m}|M_k-M_m|^2\right]\le4B_m.
$$
若 $\sum_{k\ge1}\mathbb E D_k^2<\infty$，则 $B_m\to0$，并且这些界还给出 $M_n$ 几乎处处收敛的一个直接证明。

**证明。** 对固定 $m$ 令 $n\to\infty$。有限最大值单调上升到可数上确界，对平方用单调收敛定理。若上确界严格大于 $\epsilon$，一定在某个有限时刻超过 $\epsilon$；所以第一个事件是有限时域严格越界事件的递增并，可用命题 6.4 的概率界。这里写严格不等式，避免上确界恰等于阈值而有限项从未到达的情形。

若总和有限，取递增的 $m_j$ 使 $B_{m_j}\le2^{-4j}$。以 $\epsilon_j=2^{-j}$ 应用第一式，得到各越界事件的概率和不超过 $\sum_j2^{-2j}<\infty$。Borel–Cantelli 引理意味着，几乎处处从某个 $j$ 起，对所有 $k\ge m_j$ 都有 $|M_k-M_{m_j}|\le2^{-j}$。所以充分晚的任意两项之差不超过 $2^{1-j}$，路径为 Cauchy 序列，因而收敛。由第五章命题 5.7，极限仍等于平方可积极限。

## 习题

[查看本章题解](SOLUTIONS.md#第六章)

<div data-mb-exercise="ch06-ex01">

**练习 6.1**　令 $M_0=0$，$M_1=\epsilon_1$，$M_2=\epsilon_1+\epsilon_2$，两个增量独立取 Rademacher 值。枚举 $M_2^*=\max_{0\le k\le2}|M_k|$ 的分布与二阶矩。对阈值 $\epsilon=2$，比较命题 6.4 的概率上界和真概率，并写出它给二阶矩的上界。

</div>

<div data-mb-exercise="ch06-ex02">

**练习 6.2**　把例 6.3 中取 $1$ 的概率改成 $0<q<1$，并令 $M_k=q^{-k}\mathbf 1_{\{B_1=\cdots=B_k=1\}}$。验证鞅性质，求 $\mathbb E M_n^*$ 和 $\mathbb E M_n$。用这个例子再次说明 $p=1$ 时不能有与 $n$ 无关的强不等式常数。

</div>

<div data-mb-exercise="ch06-ex03">

**练习 6.3**　令 $M_0=0$、$D_k=2^{-k}\epsilon_k$，其中 $\epsilon_k$ 独立取 Rademacher 值。求 $B_m$ 及推论 6.5 给出的两个上界。按该概率界，要使第 $m$ 项之后最大偏移超过 $1/8$ 的概率上界不超过 $0.01$，最小的非负整数 $m$ 是多少？

</div>

<div data-mb-exercise="ch06-ex04">

**练习 6.4**　设 $M_k$ 是 $\mathbb R^d$ 值鞅，即每个分量都是同一信息流下的鞅。证明 $\|M_k\|_2$（欧氏长度）是非负次鞅。再假设 $\mathbb E\|M_n\|_2^2<\infty$，给出 $\mathbb E[\max_{k\le n}\|M_k\|_2^2]$ 的上界，并把其中的终点平方期望写成初值平方期望与各增量平方期望的和。

</div>

<div data-mb-exercise="ch06-ex05">

**练习 6.5**　设 $B_0<\infty$，令 $M_\infty$ 为第五章的极限。证明
$$
\mathbb E\!\left[\sup_{k\ge m}|M_k-M_\infty|^2\right]\le16 B_m.
$$
说明为什么不能直接把 $M_k-M_\infty$ 作为原信息流下的鞅来套用 Doob 不等式。

</div>
