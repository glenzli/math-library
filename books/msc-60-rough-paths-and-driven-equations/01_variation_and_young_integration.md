# 第一章　把短段积分缝成一条路径

在 $[0,1]$ 上考察 $X_t=\sqrt t$。虽然导数在靠近零时无界，任何递增划分上都有 $\sum_i|X_{t_{i+1}}-X_{t_i}|=1$。如果换成一条振荡路径，同一时段的两端可以重合，路上走过的距离却很长。想用分割和定义 $\int Y\,\mathrm dX$ 时，有时可以直接控制走过的总距离，还有一种办法是估计每次切开时间段后和式改变多少。后一种办法即使面对总变差无穷的路径也能工作。

## 1.1　区间的长度和路径走过的距离

设 $T>0$，$E$ 为实赋范空间，$X\colon[0,T]\to E$ 为连续路径。写作 $X_{s,t}=X_t-X_s$。在闭区间 $J=[s,t]\subseteq[0,T]$，对 $0<\alpha\le 1$ 定义 Hölder 半范数

$$
[X]_{\alpha;J}=\sup_{s\le u<v\le t}\frac{\|X_{u,v}\|}{(v-u)^\alpha}.
$$

该量有限时，称 $X$ 在 $J$ 上为 $\alpha$-Hölder 路径。它衡量单段增量。在同一区间，$p\ge1$ 的 $p$-变差半范数由所有有限分割 $P=\{s=t_0<\cdots<t_m=t\}$ 定义

$$
V_p(X;J)=\left(\sup_P\sum_{i=0}^{m-1}\|X_{t_i,t_{i+1}}\|^p\right)^{1/p}.
$$

$V_1(X;J)$ 是 $J$ 上的总变差，可以取 $+\infty$。记全程总变差时取 $J=[0,T]$，记短段变差时仍写明 $J$。单点区间的两个半范数都定为零，空和也取零。有限 $p$-变差不提供由 $p$ 决定的统一正 Hölder 指数。比如 $t\mapsto t^\varepsilon$ 在 $[0,1]$ 上总变差为 $1$，而在零附近无法满足比 $\varepsilon$ 更高的 Hölder 指数，其中 $0<\varepsilon<1$。

**命题 1.1（由局部 Hölder 界控制局部变差）。** 对 $p\ge 1$ 且 $\alpha p\ge 1$，若 $[X]_{\alpha;J}<\infty$，则

$$
V_p(X;J)\le [X]_{\alpha;J}|t-s|^\alpha.
$$

**证明。** 记 $h_i=t_{i+1}-t_i$，$L=t-s$。总和满足 $\sum_i\|X_{t_i,t_{i+1}}\|^p\le [X]_{\alpha;J}^p\sum_i h_i^{\alpha p}$。对 $L>0$，每一项有 $h_i^{\alpha p}\le L^{\alpha p-1}h_i$，而 $\sum_i h_i=L$。对所有分割取上确界再开 $p$ 次方即得估计。若 $L=0$，按约定两侧为零。

对一阶变差，$\alpha p\ge1$ 要求 $\alpha=1$。所以在 $\alpha<1$ 时，这个命题提供的是较高次幂的变差界。若要继续用一阶增量构造积分，需要找出 $X$ 和被积路径 $Y$ 在同一小段上共同产生的衰减。

## 1.2　为什么可以随意细分

设 $W$ 是实 Banach 空间，$\Delta_T=\{(s,t)\mid 0\le s\le t\le T\}$。用 $A\colon\Delta_T\to W$ 给出每一段的局部近似，取 $A_{t,t}=0$。把 $[s,t]$ 在 $u$ 处切开时，近似值之差由缺陷

$$
\delta A_{s,u,t}=A_{s,t}-A_{s,u}-A_{u,t}
$$

衡量。对任意分割 $P$，记 $S_A(P)=\sum_i A_{t_i,t_{i+1}}$，$\lvert P\rvert=\max_i(t_{i+1}-t_i)$。若短段误差由段长的高于一次幂控制，逐段相加时可以先提取一个随网格缩小而趋零的因子，剩下的段长之和是固定的。

**引理 1.2（缝合引理）。** 若存在 $\theta>1$ 和 $M\ge0$，使得对所有 $s\le u\le t$ 都有 $\|\delta A_{s,u,t}\|\le M(t-s)^\theta$，则存在唯一可加增量 $I\colon\Delta_T\to W$，满足对所有 $s\le t$

$$
\|I_{s,t}-A_{s,t}\|\le C_\theta M(t-s)^\theta,
\qquad C_\theta=2^\theta\left(1+\frac1{\theta-1}\right).
$$

这里可加是指 $I_{s,t}=I_{s,u}+I_{u,t}$ 且 $I_{t,t}=0$。$I_{s,t}$ 是 $S_A(P)$ 在任意分割的网格 $\lvert P\rvert\to0$ 时的极限。

**证明。** 先删掉分割里的一个内点。若分割当前有 $m\ge2$ 个小段，相邻两段长度之和的总和不超过 $2(t-s)$，因此某个内点 $t_j$ 所在的那对相邻小段满足 $t_{j+1}-t_{j-1}\le 2(t-s)/(m-1)$。删掉 $t_j$，分割和的变化范数至多是 $M(2(t-s)/(m-1))^\theta$。对每份缩短后的分割重复选点，直到只剩两端。用 $\sum_{k=1}^\infty k^{-\theta}\le 1+\int_1^\infty r^{-\theta}\,\mathrm dr$ 得到

$$
\|S_A(P)-A_{s,t}\|\le C_\theta M(t-s)^\theta.
$$

若 $Q$ 细分 $P$，在 $P$ 的每个原段内用同一不等式，得到

$$
\|S_A(Q)-S_A(P)\|
\le C_\theta M\sum_i(t_{i+1}-t_i)^\theta
\le C_\theta M(t-s)|P|^{\theta-1}.
$$

对两份任意分割 $P,P'$，分别将它们与公共细分 $P\cup P'$ 比较，两份和式之差范数至多是 $C_\theta M(t-s)(|P|^{\theta-1}+|P'|^{\theta-1})$。可先取一列均匀分割，用 $W$ 的完备性得到极限，再用这个界得知所有趋细分割都有同一极限。在 $[s,u]$、$[u,t]$ 各取趋细分割，合起来的分割和正好相加，故 $I$ 可加。将第一条分割和估计取极限得到所需界。

若 $J$ 是另一个满足该界的可加增量，用分割上逐段相加得到 $\|I_{s,t}-J_{s,t}\|\le 2C_\theta M(t-s)|P|^{\theta-1}$。令网格趋零即得唯一性。这个论证也说明，即使两个增量各自用了不同的有限误差常数，只要误差指数同为 $\theta>1$，可加极限仍唯一。$s=t$ 时直接取零。

## 1.3　Young 积分

现在令 $E,F$ 为实 Banach 空间，$\mathcal L(E,F)$ 为从 $E$ 到 $F$ 的有界线性映射空间，配备算子范数。被积路径 $Y\colon[0,T]\to\mathcal L(E,F)$ 在一个短段左端对驱动增量取值，给出 $A_{s,t}=Y_s X_{s,t}\in F$。把同一段切成两段，改变的只有第二段使用的算子

$$
\delta A_{s,u,t}=(Y_s-Y_u)X_{u,t}.
$$

**定理 1.3（Hölder 形式的 Young 积分）。** 若 $X\colon[0,T]\to E$ 是 $\alpha$-Hölder，$Y$ 是 $\beta$-Hölder，$0<\alpha,\beta\le1$ 且 $\theta=\alpha+\beta>1$，则极限

$$
I_{s,t}=\int_s^t Y_r\,\mathrm dX_r
=\lim_{|P|\to0}\sum_i Y_{t_i}X_{t_i,t_{i+1}}
$$

存在于 $F$，给出可加增量，且每个子区间 $J=[s,t]$ 上都有

$$
\left\|\int_s^t Y_r\,\mathrm dX_r-Y_sX_{s,t}\right\|
\le C_\theta [Y]_{\beta;J}[X]_{\alpha;J}(t-s)^\theta.
$$

积分不随标签点的选择改变。若 $X$ 为分段 $C^1$ 路径，这个积分等于逐段的 Riemann 积分 $\int_s^t Y_r\dot X_r\,\mathrm dr$。这里分段 $C^1$ 指存在有限分段，路径在每段上可微且导数连续延拓至该段两端。

**证明。** 缺陷至多为 $[Y]_{\beta;J}[X]_{\alpha;J}(u-s)^\beta(t-u)^\alpha$，因此引理 1.2 用 $M=[Y]_{\beta;J}[X]_{\alpha;J}$ 给出全部左端和式的极限与局部估计。若把左端换为 $\xi_i\in[t_i,t_{i+1}]$，每项差至多为 $[Y]_{\beta;J}[X]_{\alpha;J}(t_{i+1}-t_i)^\theta$，总误差由相同半范数的积乘 $(t-s)|P|^{\theta-1}$ 控制。

当 $X$ 分段 $C^1$ 时，$X_{t_i,t_{i+1}}=\int_{t_i}^{t_{i+1}}\dot X_r\,\mathrm dr$，导数在全程各分段有一个共同有限上界 $K$。把 $Y_{t_i}$ 换成区间中每一点的 $Y_r$，整个和式的误差不超过 $K[Y]_{\beta;J}(t-s)|P|^\beta$。这证明两种积分一致。

例如令 $X_t=t^a$、$Y_t=t$，其中 $0<a<1$。$X$ 是 $a$-Hölder，因为对 $v\ge u\ge0$ 有 $v^a-u^a\le(v-u)^a$。这个不等式可由 $u\mapsto (u+h)^a-u^a$ 在 $u>0$ 递减再取 $u\downarrow0$ 得到。定理 1.3 给出从零出发的积分。对 $\varepsilon\in(0,t)$，驱动在 $[\varepsilon,t]$ 上为 $C^1$，所以

$$
\int_\varepsilon^t r\,\mathrm d(r^a)
=\frac{a}{a+1}\bigl(t^{a+1}-\varepsilon^{a+1}\bigr).
$$

在 $[0,\varepsilon]$ 上 $Y_0=0$，局部估计将漏掉的积分控制在 $C_{1+a}\varepsilon^{1+a}$ 内。由可加性得到 $\int_0^t r\,\mathrm d(r^a)=a t^{a+1}/(a+1)$，在 $t=0$ 两侧为零。尽管指数 $a$ 可以小于 $1/2$，被积路径的额外正则性仍给出了超过一次的缺陷界。

## 1.4　临界处的和式可以发散

条件 $\alpha+\beta>1$ 用在细化误差的指数上。取两个实值路径

$$
X_t=\sum_{k\ge0}2^{-k/2}\sin(2\pi 2^k t),
\qquad
Y_t=\sum_{k\ge0}2^{-k/2}\cos(2\pi 2^k t),
\qquad 0\le t\le1.
$$

级数一致收敛。对 $h=|t-s|>0$ 取 $K\ge0$ 使 $2^{-K-1}<h\le2^{-K}$。单项增量由 $2^{-k/2}\min(2,2\pi 2^k h)$ 控制。前 $K+1$ 项求和由常数乘 $h2^{K/2}$ 控制，后面的几何级数由常数乘 $2^{-K/2}$ 控制。两个上界都至多是常数乘 $\sqrt h$，所以两个路径都为 $1/2$-Hölder。

对 $m=2^n$（$n\ge2$），在网格 $j/m$ 上，$k\ge n$ 的正弦都为零，余弦都为 $1$。频率 $k=n-1$ 的正弦也为零，其余弦是 $(-1)^j$。在 $k=0,\ldots,n-2$ 时写 $\lambda_k=2\pi 2^k/m$。由有限几何和 $\sum_{j=0}^{m-1}\exp(2\pi \mathrm i \ell j/m)$ 在 $\ell$ 不是 $m$ 的倍数时为零，可得以下求和规则。对这些低频，$\cos(\lambda_k j)$ 与 $\sin(\lambda_l j)$ 的乘积的和为零，两个余弦的乘积的和为 $\tfrac m2$（同频）或零（异频）。常数及 $(-1)^j$ 也与这些低频正交。这些规则可直接把乘积写成频率和、差来核对，低频之和小于 $m$，低频之差只有在同频时才为零。

把正弦增量展开为

$$
\sin(\lambda_k(j+1))-\sin(\lambda_k j)
=\sin(\lambda_k j)(\cos\lambda_k-1)+\cos(\lambda_k j)\sin\lambda_k.
$$

因此 $Y\,\mathrm dX$ 的网格左端和为

$$
\sum_{j=0}^{m-1}Y_{j/m}X_{j/m,(j+1)/m}
=\frac m2\sum_{k=0}^{n-2}2^{-k}\sin\lambda_k
\ \ge\ 2(n-1).
$$

最后一步用了 $0<\lambda_k\le\pi/2$ 上由凹性给出的 $\sin\lambda_k\ge 2\lambda_k/\pi$。和式沿这列分割发散。临界指数下，还需要某种额外信息才能普遍控制跨网格的累积误差。对同一条多维驱动的两个坐标，[第二章](02_second_level_and_chen_relation.md)将这种信息放入二阶增量。

## 习题

<div data-mb-exercise="rough-01-01">

**1.1　单调路径的局部变差。** 对 $0<a<1$、$p\ge1$ 和 $X_t=t^a$，求 $V_p(X;[s,t])$，其中 $0\le s\le t\le1$。解释为什么全区间总变差不足以给出一个与 $a$ 无关的正 Hölder 指数。

</div>

<div data-mb-exercise="rough-01-02">

**1.2　Hölder 路径的无限总变差。** 令 $u_n=1-1/(n+1)$（$n\ge0$）。在 $[u_{n-1},u_n]$ 上取两端为零、中点高度为 $\sqrt{u_n-u_{n-1}}$ 的三角形折线，并在 $t=1$ 取值零。证明这条路径在 $[0,1]$ 上为 $1/2$-Hölder，且总变差无穷。

</div>

<div data-mb-exercise="rough-01-03">

**1.3　删点之后留下什么。** 在 $0\le s\le t\le1$，取 $A_{s,t}=s(t-s)+(t-s)^2$。求 $\delta A_{s,u,t}$，指出可以使用的缺陷指数和常数，再用任意分割直接求缝合得到的 $I_{s,t}$ 及精确余项 $I_{s,t}-A_{s,t}$。

</div>

<div data-mb-exercise="rough-01-04">

**1.4　Young 链式法则。** 设实值路径 $X$ 为 $\alpha$-Hölder，$1/2<\alpha\le1$，$F\in C^2(\mathbb R)$。从分割和证明 $\int_s^t F'(X_r)\,\mathrm dX_r=F(X_t)-F(X_s)$，再计算 $\int_0^1\cos(t^{3/4})\,\mathrm d(t^{3/4})$。

</div>

<div data-mb-exercise="rough-01-05">

**1.5　同时扰动驱动和被积路径。** 在定理 1.3 的条件下，再取一对正则指数相同的 $\widetilde X,\widetilde Y$。用差路径的半范数和 $\sup_{r\in J}\|Y_r-\widetilde Y_r\|$ 控制两个积分的差，并写出足以得到整条原函数一致收敛的条件。常数应明确依赖于哪些半范数和区间长度。

</div>
