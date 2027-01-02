# 第一百零三章　分位数梯度流的连续极限与演化变分不等式

本章在第102章 JKO 离散轨道的累积运动能量估计与紧性结果基础上研究其连续极限。通过对离散演化变分不等式求和，并利用相对熵下半连续性和平方速度估计，证明极限曲线满足连续时间演化变分不等式。继而建立两条解轨道的距离稳定性、有限熵初值的唯一性与离散族的一致收敛。

## 103.1 极限曲线的绝对连续性与平方可积速度

沿用第101、102章的紧区间 $I=[a,b]$ 及 $V\in C^2(I)$、$V''\ge\kappa$，取 $\mathcal H=L^2(0,1)$、分位数函数构成的紧凸集 $\mathcal K$ 和相对熵 $H$。初值 $x^0\in\mathcal K$ 满足 $H(x^0)<\infty$。对满足 $\tau>0$、$1+\kappa\tau>0$ 的时间步长，设 $x^{k+1}=J_\tau x^k$，$X_\tau$ 是分位数线性插值，$U_\tau(t)=x^{k+1}$ 当 $k\tau<t\le(k+1)\tau$，$U_\tau(0)=x^0$。

对于任意固定 $T>0$，由上一章累积运动能量估计可得
$$
\int_0^T\|X_\tau'(t)\|^2dt\le 2H(x^0),\qquad
\sup_{0\le t\le T}\|U_\tau(t)-X_\tau(t)\|\le\sqrt{2\tau H(x^0)}.
$$
对任一满足上述步长条件且 $\tau_j\downarrow0$ 的序列，由第102.5节的紧性可取子列使 $X_{\tau_j}\to X$ 一致，继而 $U_{\tau_j}\to X$ 一致，且极限曲线的值域包含于闭集 $\mathcal K$。一致极限的 Hölder 连续性不足以推出绝对连续性。为证明后者，利用 Hilbert 空间 $L^2((0,T);\mathcal H)$ 中有界序列的弱相对紧性，进一步选取子列使 $X_{\tau_j}'\rightharpoonup W$。对每个 $t$ 和 $h\in\mathcal H$，取时间测试函数 $1_{(0,t)}h$ 代入弱收敛，得到
$$
\langle X(t)-x^0,h\rangle=\int_0^t\langle W(r),h\rangle dr .
$$
由于该式对每个 $h$ 都成立，在 Hilbert 空间中有 $X(t)=x^0+\int_0^t W(r)dr$（$W$ 在有限时间区间平方可积，故 Bochner 可积）。于是 $X$ 绝对连续，几乎处处 $X'=W$，由范数平方的弱下半连续性得
$$
\int_0^T\|X'(r)\|^2dr\le2H(x^0).
$$
第102章的单步熵单调性及第101章的下半连续性还可推出对所有 $t$，
$$
H(X(t))\le\liminf_j H(U_{\tau_j}(t))\le H(x^0).
$$
因此极限曲线在每个时刻均具有有限相对熵。

## 103.2 从离散 EVI 到积分 EVI

**定理。** 上述每条子列极限都满足：对任意 $v\in\mathcal K$、$H(v)<\infty$ 以及 $0\le s<t\le T$，
$$
\frac{\|X(t)-v\|^2-\|X(s)-v\|^2}{2}
+\int_s^t\left(\frac\kappa2\|X(r)-v\|^2+H(X(r))\right)dr
\le(t-s)H(v).
$$

取 $s_j=\lceil s/\tau_j\rceil\tau_j$、$t_j=\lfloor t/\tau_j\rfloor\tau_j$，当 $j$ 足够大有 $s_j<t_j$。将第102章的离散 EVI 在 $s_j$ 到 $t_j$ 之间的各网格段上求和，再利用单步距离平方项的非负性，得到
$$
\frac{\|X_{\tau_j}(t_j)-v\|^2-\|X_{\tau_j}(s_j)-v\|^2}{2}
+\int_{s_j}^{t_j}\left(\frac\kappa2\|U_{\tau_j}(r)-v\|^2+H(U_{\tau_j}(r))\right)dr
\le(t_j-s_j)H(v).
$$
由一致收敛及 $s_j\to s,\ t_j\to t$ 可得两端距离项收敛，积分中的距离项同样收敛（即使 $\kappa<0$，有界一致收敛仍足以推出该结论）。对熵项，函数 $1_{(s_j,t_j)}H(U_{\tau_j})$ 非负可测，对于任意 $r\in(s,t)$，充分大 $j$ 时有 $s_j<r<t_j$，其下极限由熵下半连续性至少为 $H(X(r))$，由 Fatou 引理得
$$
\int_s^t H(X(r))dr\le\liminf_j\int_{s_j}^{t_j}H(U_{\tau_j}(r))dr .
$$
从而得到所需积分 EVI。该论证仅利用熵的下半连续性，不要求熵一致收敛。

## 103.3 微分 EVI 的共同零测集

因为 $X$ 绝对连续，$D_v(t)=\|X(t)-v\|^2/2$ 绝对连续，几乎处处 $D_v'(t)=\langle X'(t),X(t)-v\rangle$。由于积分 EVI 在所有子区间上成立，且曲线上的相对熵有界可测，依据 Lebesgue 微分定理，对每个固定的有限熵参照 $v$，
$$
\langle X'(t),X(t)-v\rangle+\frac\kappa2\|X(t)-v\|^2+H(X(t))\le H(v)
\quad\text{几乎处处 }t.
$$
但“每个 $v$ 各自几乎处处”尚不足以直接将 $v$ 替换为另一条轨道在时刻 $t$ 的值；异常集可能依赖 $v$。为构造与参照点无关的满测集，取集合
$$
G=\{(v,H(v)):v\in\mathcal K,\ H(v)<\infty\}\subset\mathcal H\times\mathbb R.
$$
因为 $\mathcal H$ 可分，$\mathcal H\times\mathbb R$ 是第二可数空间，故其任意子空间也可分。选择 $G$ 的可数稠密子集 $\{(v_n,H(v_n))\}$。对全部 $v_n$ 的不等式取其成立时间集合的交集，并除去 $X$ 导数不存在的时刻；所除去的集合是可数个零测集之并。此时对于任意有限熵 $v$，取序列 $v_{n_j}\to v$ 且 $H(v_{n_j})\to H(v)$，由内积与距离连续性在固定时刻将不等式传给 $v$。因此存在时间满测集，在其上
$$
\boxed{\langle X',X-v\rangle+\frac\kappa2\|X-v\|^2+H(X)\le H(v)\quad
\text{对所有有限熵 }v.}
$$
选取熵函数图像中的稠密集，可以在分位数函数逼近的同时使对应的熵值收敛；仅在分位数函数集合中选取稠密集不能保证后一性质。

## 103.4 EVI 的唯一性与离散族收敛

设 $X,Y$ 为两条绝对连续的分位数曲线，在每个时刻熵有限且在与有限熵参照点无关的时间满测集上满足上述微分 EVI（也可从有界熵的积分 EVI 得到），二者初值允许不同。在共同满测集上，以 $v=Y(t)$、$v=X(t)$ 分别代入，相加消去熵差项，
$$
\langle X'-Y',X-Y\rangle+\kappa\|X-Y\|^2\le0 .
$$
令 $F(t)=\|X(t)-Y(t)\|^2$，则几乎处处 $F'+2\kappa F\le0$。利用绝对连续性，乘以积分因子 $e^{2\kappa t}$ 得到
$$
\boxed{\|X(t)-Y(t)\|\le e^{-\kappa t}\|X(0)-Y(0)\|.}
$$
特别地，初值相同时两轨道相同。这证明所有 JKO 子列极限相同；若整个族 $X_\tau$ 在任一固定有限区间上不一致收敛，则存在 $\tau_j\downarrow0$ 且与唯一极限在 $[0,T]$ 的一致距离至少 $\epsilon>0$。由紧性可进一步选取一致收敛子列，其极限仍满足 EVI，必与唯一曲线相同，矛盾。故整个离散族一致收敛。在任意有限 $T$ 上的解由唯一性彼此相容，因而得到整个非负时间半轴上的有限熵曲线。由分位数等距表示，可将其视为概率测度空间中的 $W_2$ 曲线。

平衡分位数函数 $Q_\gamma$ 确定的常值轨道满足 EVI：$H(Q_\gamma)=0$，当 $\kappa>0$ 时由第101章的运输-熵不等式可得 $\kappa\|v-Q_\gamma\|^2/2\le H(v)$；若 $\kappa\le0$ 则从 $H(v)\ge0$ 得到同一不等式。于是连续时间距离的衰减因子为 $e^{-\kappa t}$，适用于 $\kappa>0$。在 $\kappa>0$ 条件下，固定 $t>0$，$U_\tau(t)=x^{k_\tau}$、$k_\tau=\lceil t/\tau\rceil$，故 $k_\tau\tau\to t$。第102章给出 $H(U_\tau(t))\le(1+\kappa\tau)^{-2k_\tau}H(x^0)$，使用 $k_\tau\log(1+\kappa\tau)\to\kappa t$ 和熵下半连续性，有 $H(X(t))\le e^{-2\kappa t}H(x^0)$。这里建立的是有限熵初值的存在唯一性和相应的衰减上界；更一般的初值正则化及熵的时间导数恒等式需要另外处理。

## 103.5 习题

<div data-mb-exercise="ch103-ex01">

由一致收敛和离散平方速度积分估计证明极限曲线绝对连续，且积分速度平方不超过同一上界。

</div>
<div data-mb-exercise="ch103-ex02">

说明 Fatou 引理如何用于积分 EVI 中的熵积分，并证明 $\kappa<0$ 时距离项仍收敛。

</div>
<div data-mb-exercise="ch103-ex03">

证明利用有限熵函数图像的可数稠密子集构造共同满测集，从而微分 EVI 可在同一时刻对所有有限熵参照点成立。

</div>
<div data-mb-exercise="ch103-ex04">

证明两条满足第103.4节条件的 EVI 曲线的距离稳定性上界与正曲率时的收缩率，进一步证明整个离散族一致收敛。

</div>
<div data-mb-exercise="ch103-ex05">

当 $\kappa>0$ 时证明连续时间距离与熵分别具有衰减因子为 $e^{-\kappa t}$ 和 $e^{-2\kappa t}$ 的上界。

</div>

[本章习题解答](SOLUTIONS.md#第一百零三章)
