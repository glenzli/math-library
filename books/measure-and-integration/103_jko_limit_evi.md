# 第一百零三章 分位梯度流的连续极限、演化变分不等式与唯一性

上一章的时间离散方法给出了累积位移预算，这使我们能够在紧时间区间提取分位曲线的一致极限。然而仅有曲线存在还不足以说明离散算法构造了正确的运动规律，因为不同步长的子列可能趋向不同的曲线。本章通过累加离散变分不等式，将熵的下半连续性和平方速度预算结合起来，获得连续时间的演化变分不等式。随后证明不同轨道的距离收缩，从而同时解决极限的辨识、唯一性与整个离散族的收敛。

## 103.1 极限曲线具有平方可积速度

沿用第101、102章的紧区间 $I=[a,b]$ 及 $V\in C^2(I)$、$V''\ge\kappa$，取 $\mathcal H=L^2(0,1)$、分位紧凸集 $\mathcal K$ 和相对熵 $H$。初值 $x^0\in\mathcal K$ 满足 $H(x^0)<\infty$。设 $x^{k+1}=J_\tau x^k$，$X_\tau$ 是线性插值，$U_\tau(t)=x^{k+1}$ 当 $k\tau<t\le(k+1)\tau$，$U_\tau(0)=x^0$。

对于任意固定 $T>0$，上一章的步长预算给
$$
\int_0^T\|X_\tau'(t)\|^2dt\le 2H(x^0),\qquad
\sup_{0\le t\le T}\|U_\tau(t)-X_\tau(t)\|\le\sqrt{2\tau H(x^0)}.
$$
当 $\tau_j\downarrow0$，提取子列使 $X_{\tau_j}\to X$ 一致，继而 $U_{\tau_j}\to X$ 一致；值域在闭集 $\mathcal K$。注意一致极限的 Hölder 连续性本身并不能保证绝对连续性。为得到更强性质，利用 Hilbert 空间 $L^2((0,T);\mathcal H)$ 的有界列弱子列紧性，继续抽取使 $X_{\tau_j}'\rightharpoonup W$。对每个 $t$ 和 $h\in\mathcal H$，以时间测试 $1_{(0,t)}h$ 代入弱收敛，得到
$$
\langle X(t)-x^0,h\rangle=\int_0^t\langle W(r),h\rangle dr .
$$
由于该式对每个 $h$ 都成立，在 Hilbert 空间有 $X(t)=x^0+\int_0^t W(r)dr$（Bochner 积分）。于是 $X$ 绝对连续，几乎处处 $X'=W$，弱下半连续给
$$
\int_0^T\|X'(r)\|^2dr\le2H(x^0).
$$
第102章的每步熵下降及第101章的下半连续性还意味着对所有 $t$，
$$
H(X(t))\le\liminf_j H(U_{\tau_j}(t))\le H(x^0).
$$
因此极限曲线在每个时刻都具有有限熵，不仅介于有限熵测度的弱极限之间。

## 103.2 从离散 EVI 到积分 EVI

**定理。** 上述每条子列极限都满足：对任意 $v\in\mathcal K$、$H(v)<\infty$ 以及 $0\le s<t\le T$，
$$
\frac{\|X(t)-v\|^2-\|X(s)-v\|^2}{2}
+\int_s^t\left(\frac\kappa2\|X(r)-v\|^2+H(X(r))\right)dr
\le(t-s)H(v).
$$

取 $s_j=\lceil s/\tau_j\rceil\tau_j$、$t_j=\lfloor t/\tau_j\rfloor\tau_j$，当 $j$ 足够大有 $s_j<t_j$。将第102章的离散 EVI 在从 $s_j$ 到 $t_j$ 的全部网格段求和，并删去非负的步长平方项，得到
$$
\frac{\|X_{\tau_j}(t_j)-v\|^2-\|X_{\tau_j}(s_j)-v\|^2}{2}
+\int_{s_j}^{t_j}\left(\frac\kappa2\|U_{\tau_j}(r)-v\|^2+H(U_{\tau_j}(r))\right)dr
\le(t_j-s_j)H(v).
$$
两端距离项因一致收敛和 $s_j\to s,\ t_j\to t$ 收敛，积分中的距离项也收敛（即使 $\kappa<0$，因有界一致收敛仍成立）。对熵项，函数 $1_{(s_j,t_j)}H(U_{\tau_j})$ 非负可测，在 $r\in(s,t)$ 上的下极限至少为 $H(X(r))$，Fatou 引理给
$$
\int_s^t H(X(r))dr\le\liminf_j\int_{s_j}^{t_j}H(U_{\tau_j}(r))dr .
$$
这给所需不等式。注意不需要熵的一致收敛，也不把下半连续性误作等号。

## 103.3 微分 EVI 的共同零测集

因为 $X$ 绝对连续，$D_v(t)=\|X(t)-v\|^2/2$ 绝对连续，几乎处处 $D_v'(t)=\langle X'(t),X(t)-v\rangle$。积分 EVI 在所有子区间成立且熵沿曲线有界可测，因此 Lebesgue 微分定理给每个固定有限熵 $v$，
$$
\langle X'(t),X(t)-v\rangle+\frac\kappa2\|X(t)-v\|^2+H(X(t))\le H(v)
\quad\text{几乎处处 }t.
$$
但“每个 $v$ 各自几乎处处”还不允许直接将 $v$ 替成另一条轨道在时刻 $t$ 的值；异常集可能依赖 $v$。为消除这一点，取集合
$$
G=\{(v,H(v)):v\in\mathcal K,\ H(v)<\infty\}\subset\mathcal H\times\mathbb R.
$$
因为 $\mathcal H$ 可分，$\mathcal H\times\mathbb R$ 是第二可数空间，故其任意子空间也可分。选择 $G$ 的可数稠密子集 $\{(v_n,H(v_n))\}$。对全部 $v_n$ 的不等式取共同成立集，再去掉 $X$ 导数不存在的时刻；删去的是可数个零测集之并。此时对于任意有限熵 $v$，取序列 $v_{n_j}\to v$ 且 $H(v_{n_j})\to H(v)$，由内积与距离连续性把不等式在同一个时刻传到 $v$。因此存在时间满测集，在其上
$$
\boxed{\langle X',X-v\rangle+\frac\kappa2\|X-v\|^2+H(X)\le H(v)\quad
\text{对所有有限熵 }v.}
$$
使用熵图像的稠密性而非仅仅分位集的稠密性至关重要，因为后者并不控制右侧熵值。

## 103.4 EVI 唯一性与离散族收敛

设 $X,Y$ 为两条绝对连续分位曲线，在每时刻熵有限且满足上述微分 EVI（也可从有界熵的积分 EVI 得到），二者初值允许不同。在共同满测集上，以 $v=Y(t)$、$v=X(t)$ 分别代入，求和消去熵，
$$
\langle X'-Y',X-Y\rangle+\kappa\|X-Y\|^2\le0 .
$$
令 $F(t)=\|X(t)-Y(t)\|^2$，则几乎处处 $F'+2\kappa F\le0$。绝对连续性及乘以积分因子 $e^{2\kappa t}$ 给
$$
\boxed{\|X(t)-Y(t)\|\le e^{-\kappa t}\|X(0)-Y(0)\|.}
$$
特别初值相同时两轨道完全相同。这证明所有 JKO 子列极限相同；若整个族不一致收敛，则存在 $\tau_j\downarrow0$ 且与唯一极限在 $[0,T]$ 的一致距离至少 $\epsilon>0$。紧性再提取一致收敛子列，其极限仍满足 EVI，必与唯一曲线相同，矛盾。所以不再需要选取子列。任意有限 $T$ 上的解由唯一性相容，拼接得到整个非负时间半轴上的有限熵曲线。分位等距将其解释为概率的 $W_2$ 曲线。

平衡 $Q_\gamma$ 的常值轨道满足 EVI：$H(Q_\gamma)=0$，当 $\kappa>0$ 时第101章运输-熵下界直接给 $\kappa\|v-Q_\gamma\|^2/2\le H(v)$；若 $\kappa\le0$ 则从 $H(v)\ge0$ 立即成立。于是连续距离率为 $e^{-\kappa t}$，适用于 $\kappa>0$。同样利用离散熵率和下半连续性（用 $U_\tau(t)$ 对应的网格步数），有 $H(X(t))\le e^{-2\kappa t}H(x^0)$。这里建立的是有限熵初值的存在唯一性和明确衰减上界；更一般的初值正则化及熵导数身份需要另外处理。

## 习题

<div data-mb-exercise="ch103-ex01">

由一致收敛和离散平方速度预算证明极限曲线绝对连续，且积分速度平方不超过同一预算。

</div>
<div data-mb-exercise="ch103-ex02">

解释如何使用 Fatou 处理积分 EVI 中的熵，并证明 $\kappa<0$ 时距离项仍收敛。

</div>
<div data-mb-exercise="ch103-ex03">

证明用有限熵图像的可数稠密集选取共同满测集，从而微分 EVI 可在同一时刻对所有有限熵参照成立。

</div>
<div data-mb-exercise="ch103-ex04">

证明两条 EVI 曲线的距离收缩率，进一步证明离散族不必选择子列便一致收敛。

</div>
<div data-mb-exercise="ch103-ex05">

当 $\kappa>0$ 时证明连续时间距离与熵分别按 $e^{-\kappa t}$ 和 $e^{-2\kappa t}$ 的上界衰减。

</div>

[本章习题解答](SOLUTIONS.md#第一百零三章)
