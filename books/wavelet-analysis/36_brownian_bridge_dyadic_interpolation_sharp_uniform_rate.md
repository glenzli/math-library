# 第三十六章　二进折线何时逼近 Brownian 路径，最大误差为什么多一个对数

上一章证明 Gaussian 帐篷系数的随机级数几乎处处一致收敛，也说明二进有限级数恰是 Brownian 路径在相应网格的折线插值。本章进一步求插值的统一误差。每一条长度为 $h$ 的网格区间内，折线误差不是一般 Brownian 运动，而是一条方差尺度为 $h$ 的 Brownian bridge；不同区间的桥相互独立，并独立于已知网格点。将这些桥的最大振幅取遍所有区间，恰会出现 $\sqrt{h\log(1/h)}$ 的尺度，我们将严格证明其锐的几乎处处渐近常数。

## 36.1　条件网格后的独立桥结构

令 $B$ 为 [0,1] 上的标准 Brownian 运动。对整数 $N\ge1$（此处暂不要求二进），记 $h=1/N,t_k=kh$，$I_NB$ 为网格点 $t_k$ 上的连续折线插值。定义第 $k$ 个归一化误差路径
$$
 W_{k,N}(s)=\frac{B(t_k+hs)-B(t_k)
              -s(B(t_{k+1})-B(t_k))}{\sqrt h},
 \quad 0\le s\le1 .
 \tag{36.1}
$$
这是原路径减去折线插值后在单一区间内的误差，端点均为零。

**定理 36.1（网格误差的独立桥分解）。** 各 $W_{k,N}$（$0\le k<N$）均为标准 Brownian bridge；对固定 $N$，它们作为连续随机函数相互独立，且整个桥族独立于网格值 $(B(t_0),\dots,B(t_N))$。

**证明。** 令 $V_k(s)=h^{-1/2}[B(t_k+hs)-B(t_k)]$。由 Brownian 增量协方差，$V_k$ 为标准 Brownian 运动。不同区间的增量族由独立增量性质而独立；更直接地，任意有限个来自不同区间的坐标都是联合 Gaussian 且交叉协方差零。对同个区间，$W_{k,N}(s)=V_k(s)-sV_k(1)$，其协方差为 $\min(s,t)-st$；又与 $V_k(1)$ 的协方差为 $s-s=0$，由联合 Gaussian 性独立。它对其他区间的整个增量族也独立。因此所有桥的有限维坐标相互独立，并与整个网格增量列 $(\sqrt h V_k(1))_k$ 独立。网格值是这些增量的累加，故仍独立。

每个桥具连续路径，因而其 Borel 随机函数信息由可数稠密时刻的坐标产生（例如开范数球可用这些点值描述）。有限维独立性通过生成 sigma 代数的单调类推广为连续随机函数之间的独立性。于是得到完整结论。证毕。

令 $M=\sup_{0\le s\le1}|W(s)|$，$W$ 为标准 bridge。由上式，对固定 $N$，
$$
 \|B-I_N B\|_\infty
 =N^{-1/2}\max_{0\le k<N}M_{k,N},
 \tag{36.2}
$$
其中 $M_{k,N}=\|W_{k,N}\|_\infty$ 独立同分布为 $M$。不同 $N$ 之间的整组变量并不假定独立。

## 36.2　标准桥的单侧最大振幅尾

首先证明一个对标准 bridge 的精确概率恒等式。令 $W(s)=V(s)-sV(1)$，$V$ 为标准 Brownian 运动；上一章已证明 $W$ 与 $V(1)$ 独立。记正态密度 $\phi(x)=(2\pi)^{-1/2}e^{-x^2/2}$。

**引理 36.2（单侧 bridge 最大值）。** 对任意 $a>0$，
$$
 \mathbb P\left(\max_{0\le s\le1} W(s)\ge a\right)=e^{-2a^2}.
 \tag{36.3}
$$
故
$$
 \mathbb P(M\ge a)\le2e^{-2a^2}.
 \tag{36.4}
$$

**证明。** 对标准 Brownian 运动 $V$，记第一次到达高度 $a$ 的时刻 $\tau_a$。反射原理给，当 $y<a$ 时，联合事件 $\{\max_{s\le1}V(s)\ge a,V(1)\in dy\}$ 的密度为 $\phi(2a-y)dy$：在 $\tau_a\le1$ 的路径上将 $\tau_a$ 之后的增量反号，强 Markov 性与布朗增量的对称性保证反射不改变路径概率，而终点反射至 $2a-y>a$；所有终点大于 $a$ 的连续路径都先到达 $a$，因此这个路径变换在两个事件间可逆。取 $0<\epsilon<a$，得到
$$
 \mathbb P(\max V\ge a\mid |V(1)|\le\epsilon)
 =\frac{\int_{-\epsilon}^\epsilon \phi(2a-y)dy}
        {\int_{-\epsilon}^\epsilon \phi(y)dy}
 \longrightarrow e^{-2a^2}.
 \tag{36.5}
$$
我们不直接将零概率事件 $V(1)=0$ 当做普通条件事件。记 $M_+=\max W$，在 $|V(1)|\le\epsilon$ 时 $|V(s)-W(s)|\le\epsilon$ 对所有 $s$ 成立。于是
$$
 \mathbb P(M_+\ge a+\epsilon)
 \le \mathbb P(\max V\ge a\mid |V(1)|\le\epsilon)
 \le \mathbb P(M_+\ge a-\epsilon),
$$
这里使用 $W$ 与 $V(1)$ 独立消去外侧的条件。令 $\epsilon\downarrow0$，得到
$\mathbb P(M_+>a)\le e^{-2a^2}\le\mathbb P(M_+\ge a)$。
为免预先假设 $M_+$ 的分布连续，在该不等式中先用较小的正数 $a-\eta$ 作阈值，得到
$$
 \mathbb P(M_+\ge a)\le\mathbb P(M_+>a-\eta)
 \le e^{-2(a-\eta)^2}.
$$
令 $\eta\downarrow0$，与已有的反方向夹逼得到 (36.3)。由于 $-W$ 具有相同分布，对正、负两个方向使用并集上界便得 (36.4)。证毕。

我们只需要这个单侧精确公式及绝对最大值的上界；不需要计算绝对最大值的完整分布级数。由 (36.2)，也立即有固定网格数的统一误差尾证书
$$
 \mathbb P(\|B-I_NB\|_\infty\ge a)\le
    \min(1,\,2N e^{-2Na^2}).
 \tag{36.6}
$$

## 36.3　精确渐近上界：沿二进网格的几乎处处速率

接下来取 $N=2^J,J\ge1$，这样 $I_NB=B_J$ 与上一章的有限级数一致。定义确定尺度
$$
 b_N=\sqrt{\frac{\log N}{2N}}.
 \tag{36.7}
$$
对任意固定 $\eta>0$，将 $a=(1+\eta)b_N$ 代入 (36.6)，
$$
 \mathbb P(\|B-I_NB\|_\infty\ge(1+\eta)b_N)
 \le 2N^{1-(1+\eta)^2}.
$$
指数 $1-(1+\eta)^2$ 严格负，故沿 $N=2^J$ 为可和的几何序列。第一 Borel–Cantelli 引理说明对给定 $\eta$ 几乎处处最终不发生这些事件。取可数列 $\eta_\ell\downarrow0$，联合概率一事件，得到
$$
 \limsup_{J\to\infty}
 \frac{\|B-B_J\|_\infty}{b_{2^J}}\le1
 \quad\text{几乎处处}.
 \tag{36.8}
$$
使用的是跨尺度的概率可和性，不需要不同 $J$ 的桥误差相互独立。

## 36.4　精确渐近下界：仅观察二进中点已经足够

标准 bridge 的中点 $W(1/2)$ 为 $N(0,1/4)$，因此 $M\ge|W(1/2)|$，而固定 $N$ 下这些中点在不同区间相互独立。为估计所有中点都过小的概率，先得到简单 Gaussian 下尾估计：若 $Z$ 为标准正态，$v\ge1$，
$$
 \mathbb P(|Z|>v)
 =2\int_v^\infty\phi(z)dz
 \ge \frac{2}{v}\phi(v+1/v)
 \ge c\,v^{-1}e^{-v^2/2}
 \tag{36.9}
$$
其中 $c>0$ 为绝对常数。第一不等式只取积分区间 $[v,v+1/v]$ 并用密度递减；第二不等式利用 $(v+1/v)^2/2\le v^2/2+3/2$。

固定 $0<\eta<1$，令
$u_N=(1-\eta)\sqrt{\log N/2}$，
则标准 bridge 中点超过 $u_N$ 的绝对值概率就是
$$
 p_N=\mathbb P(|Z|>2u_N)
 \ge c_\eta(\log N)^{-1/2}N^{-(1-\eta)^2}
$$
对充分大 $N$ 成立。因固定网格中的 $N$ 个中点独立，
$$
 \begin{aligned}
 \mathbb P(\|B-I_NB\|_\infty\le(1-\eta)b_N)
 &\le (1-p_N)^N\\
 &\le \exp\left[-c_\eta
       \frac{N^{1-(1-\eta)^2}}{\sqrt{\log N}}\right].
 \end{aligned}
 \tag{36.10}
$$
注意指数 $1-(1-\eta)^2>0$；沿二进数列该概率可和（对充分大 $J$，它甚至被 $2^{-J}$ 控制）。因此由第一 Borel–Cantelli，引理36.1的独立中点估计已经证明几乎处处最终不发生下阈值事件。再对可数 $\eta_\ell\downarrow0$ 合并概率一事件，得到
$$
 \liminf_{J\to\infty}
 \frac{\|B-B_J\|_\infty}{b_{2^J}}\ge1 .
 \tag{36.11}
$$

**定理 36.3（二进折线插值的锐统一误差律）。** 对标准 Brownian 运动，在 $[0,1]$ 上的二进折线插值 $B_J$，
$$
 \lim_{J\to\infty}
 \frac{\|B-B_J\|_\infty}{\sqrt{J\log2/(2^{J+1})}}=1
 \quad\text{几乎处处}.
 \tag{36.12}
$$

**证明。** 因 $b_{2^J}=\sqrt{J\log2/(2^{J+1})}$，将 (36.8) 与 (36.11) 在共同概率一事件合并，即得到确切等价。证毕。

对于每个固定网格点附近的单个误差变量，其尺度仅为 $N^{-1/2}$；额外的 $\sqrt{\log N}$ 来自对 $N$ 个近似同尺度的独立桥的最大值。结论给的是二进均匀网格的几乎处处锐速率；它不自动外推到任意不均匀网格、自适应插值策略或其它随机过程。

## 习题

<div data-mb-exercise="ch36-ex01">

**36.1　单区间中点方差。** 长度 $h$ 的任一网格区间，中点的实际折线插值误差是什么 Gaussian 分布？它与网格端点值是否独立？

</div>

<div data-mb-exercise="ch36-ex02">

**36.2　指定失败概率的统一误差上界。** 若固定网格数 $N$，给定 $0<\delta<1$，用 (36.6) 求一个误差阈值 $a$，使超过该阈值的概率不大于 $\delta$。

</div>

<div data-mb-exercise="ch36-ex03">

**36.3　比较单点与全区间尺度。** 设 $N=2^{10}$。计算标准差最大的单区间中点误差的标准差，及尺度 (36.7) 的比值。

</div>

<div data-mb-exercise="ch36-ex04">

**36.4　绝对桥最大值的下界。** 使用 $M\ge|W(1/2)|$ 及 (36.9)，证明对所有充分大 $a$，存在常数 $c'>0$ 使
$$
 c'a^{-1}e^{-2a^2}\le\mathbb P(M>a)\le2e^{-2a^2}.
$$
求 $a^{-2}\log\mathbb P(M>a)$ 的极限。

</div>

<div data-mb-exercise="ch36-ex05">

**36.5　线性桥与运动的同样误差。** 设 $W(t)=B(t)-tB(1)$ 为 $[0,1]$ 上的标准 bridge。证明其二进折线误差逐路径等于 Brownian 过程的二进折线误差，因而也满足 (36.12)。

</div>

[查看本章题解](SOLUTIONS.md#第三十六章)
