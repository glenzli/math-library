# 第一章　读数有空档时怎样定义导数与积分

一段运动在时刻 $0$ 到 $1$ 之间可以连续测量，到 $1$ 以后要等到时刻 $2$ 才得到下一次读数。时刻 $1$ 手上既有左边的连续数据，也有右边跨过空档的一次变化。怎样选择变化率，才能用它乘以相应的时间长度，再把各段累加起来得到总变化？先把空档的长度记到它的左端点，就能同时确定差商的分母和积分的权重。

## 1.1 下一个时刻是否真的在前面

时间尺度是实数的非空闭子集。本册固定紧时间尺度 $T\subset\mathbb R$，记最小和最大元分别为 $a,b$，且 $a<b$。单点时间尺度的任何定积分均为零，以下在至少有两个点时讨论导数。对 $t<b$，定义前跳与步长

$$
\sigma(t)=\inf\{s\in T:s>t\},\qquad \mu(t)=\sigma(t)-t.
$$

在 $t=b$ 处约定 $\sigma(b)=b$、$\mu(b)=0$。由闭性知 $\sigma(t)\in T$。若 $\mu(t)>0$，称 $t$ 为右散点，此时 $\sigma(t)$ 是严格下一个读数。若 $\mu(t)=0$，称 $t$ 为右稠密点。对 $t<b$，后一条件等价于存在任意靠近 $t$ 的较大时刻。最大点 $b$ 能否取导数还取决于左侧，故取

$$
T^\kappa=(T\setminus\{b\})\cup\{b\in T:b\text{ 是 }T\setminus\{b\}\text{ 的极限点}\}.
$$

若 $b$ 左孤立，就只作为最终读数。若 $b$ 左侧有时刻趋近它，则保留 $b$ 作为单侧导数的定义点。

前跳 $\sigma:T\to T$ 非降，因为 $t<s$ 且 $t,s\in T$ 时有 $\sigma(t)\le s\le\sigma(s)$，所以它是 Borel 函数。在右稠密点 $t$，$\sigma$ 相对 $T$ 连续。若 $s<t$ 且 $s\to t$，由 $s\le\sigma(s)\le t$ 得其前跳趋于 $t$。若 $s>t$ 且 $s\to t$，可先选 $u\in T$ 满足 $t<u<t+\varepsilon$，再对充分靠近的 $s<u$ 用 $s\le\sigma(s)\le u$。最大点只需前一侧的估计。因此在右稠密点也有 $\mu(s)\to0$。

在 $T=[0,1]\cup\{2,4\}$ 中，$\sigma(t)=t$ 对 $0\le t<1$ 成立，$\sigma(1)=2$、$\sigma(2)=4$。连续段的结束时刻 $1$ 自身是右散点，虽然该点的左侧没有空档。时刻 $4$ 被排除在 $T^\kappa$ 外。

## 1.2 把差商与相对导数放在同一定义内

设 $f:T\to\mathbb R$、$t\in T^\kappa$。若有实数 $L$，使对每个 $\varepsilon>0$ 都能找到 $\delta>0$，使所有 $s\in T$ 且 $|s-t|<\delta$ 满足

$$
|f(\sigma(t))-f(s)-L(\sigma(t)-s)|\le\varepsilon|\sigma(t)-s|,
$$

就称 $f$ 在 $t$ **$\Delta$ 可微**，并写 $f^\Delta(t)=L$。

**命题 1.1（两种局部读数）。** 在右散点 $t\in T^\kappa$，$f$ 在 $t$ $\Delta$ 可微当且仅当它在 $t$ 相对 $T$ 连续，此时

$$
f^\Delta(t)=\frac{f(\sigma(t))-f(t)}{\mu(t)}.
$$

在右稠密点 $t\in T^\kappa$，$\Delta$ 可微等价于相对差商 $\lim_{s\to t,\,s\in T\setminus\{t\}}(f(s)-f(t))/(s-t)$ 存在为有限数，此时导数等于该极限。两种情况下导数均唯一。

**证明。** 右散时，在定义中置 $s=t$，得到误差至多 $\varepsilon\mu(t)$，对每个 $\varepsilon$ 都成立，所以 $L$ 必为给出的前向差商。用这个等式改写定义，得 $|f(s)-f(t)-L(s-t)|\le\varepsilon|\sigma(t)-s|$。当 $s\to t$ 时分母趋于 $\mu(t)>0$，先任取小的 $\varepsilon$ 再令 $s$ 靠近 $t$，可得连续性。反过来，若 $f$ 连续且取该差商为 $L$，则 $|f(s)-f(t)-L(s-t)|$ 趋于零，而 $|\sigma(t)-s|$ 在充分小的邻域内至少是 $\mu(t)/2$，故满足定义中的误差界。

右稠密时 $\sigma(t)=t$，对 $s\ne t$ 直接用 $|t-s|$ 除定义式，就得到相对差商的极限条件。在 $T^\kappa$ 的右稠密点总有其他时刻趋近，极限因而唯一，也蕴含 $f$ 连续。$\square$

由此可从普通极限及有限差商分别推出线性性。特别有 $t\mapsto t$ 的 $\Delta$ 导数恒为一。若 $u,v$ 都在 $t\in T^\kappa$ $\Delta$ 可微，则

$$
(uv)^\Delta(t)=u^\Delta(t)v(t)+u(\sigma(t))v^\Delta(t).
$$

右散时，拆开 $u(\sigma(t))v(\sigma(t))-u(t)v(t)$ 为 $[u(\sigma(t))-u(t)]v(t)+u(\sigma(t))[v(\sigma(t))-v(t)]$，再除以 $\mu(t)$。右稠密时 $\sigma(t)=t$，相对差商可以用同样的分项方式取极限，连续性保证乘积法则成立。

例如在上节的混合时间尺度上，$f(t)=t^2$ 的 $\Delta$ 导数，在 $0\le t<1$ 为 $2t$，在 $1$ 为 $3$，在 $2$ 为 $6$。一般的同一个公式是 $f^\Delta(t)=t+\sigma(t)$，可由乘积法则得到。

## 1.3 积分把空档赋给它的左端点

对实数 $x\in[a,b]$，令 $\ell_T(x)=\max(T\cap[a,x])$。这个最大值对每个 $x$ 都存在，$\ell_T$ 非降而且在 $T$ 上是恒等映射。若 $g:T\to\mathbb R$ 是有界 Borel 函数，就用 $g\circ\ell_T$ 定义其向整个实区间的延拓。它是有界 Borel 函数。对 $c,d\in T$ 且 $c\le d$，定义

$$
\int_c^d g(t)\,\Delta t=\int_c^d g(\ell_T(x))\,dx,
$$

右端使用 Lebesgue 积分。$c=d$ 时为零，$c>d$ 时按交换端点后取负号定义。这一积分自动有线性和区间可加性。

若 $d=\sigma(c)>c$，则整个 $[c,d)$ 都投到 $c$，故积分等于 $\mu(c)g(c)$。若 $T=[a,b]$，投影为恒等，积分就是通常的 Lebesgue 积分。若 $T=\{t_0,\ldots,t_m\}$ 且 $t_0<\cdots<t_m$，整个积分为 $\sum_{j=0}^{m-1}(t_{j+1}-t_j)g(t_j)$。最大点的函数值不影响积分，因为 $\ell_T^{-1}(\{b\})=\{b\}$。在 $[0,1]\cup\{2,4\}$ 上，$\int_0^4g\,\Delta t=\int_0^1g(x)\,dx+g(1)+2g(2)$，这把观察间隔的实际长度保留在了和式中。

## 1.4 从积分恢复变化率

**定理 1.2（本册的微积分基本定理）。** 设 $g:T\to\mathbb R$ 有界 Borel，并且在 $T^\kappa$ 中的每个右稠密点相对 $T$ 连续。令 $G(t)=\int_a^t g(s)\,\Delta s$。则 $G$ 在 $T$ 上连续，对每个 $t\in T^\kappa$ 有 $G^\Delta(t)=g(t)$。任何在 $T$ 上连续、在 $T^\kappa$ 上具有同一 $\Delta$ 导数的函数与 $G$ 只差一个常数。特别地，若连续函数 $f$ 在 $T^\kappa$ 上 $\Delta$ 可微，且其导数可扩充为满足上述条件的 $g:T\to\mathbb R$，那么 $\int_c^d g(t)\,\Delta t=f(d)-f(c)$ 对 $c,d\in T$ 成立。

**证明。** 由有界性，$|G(t)-G(s)|\le\|g\|_\infty|t-s|$，所以 $G$ 连续。在右散点，$G(\sigma(t))-G(t)=\mu(t)g(t)$，由命题 1.1 得到导数。在右稠密点，取 $s\in T$ 且 $s\ne t$。当 $x$ 介于 $s,t$ 时，投影 $\ell_T(x)$ 也介于这两个时刻。因此

$$
\left|\frac{G(s)-G(t)}{s-t}-g(t)\right|
\le \sup\{|g(u)-g(t)|:u\in T,\ |u-t|\le|s-t|\}.
$$

由 $g$ 在 $t$ 的连续性，它趋于零。即使 $t=b$ 只剩左侧读数，估计也成立。

为证唯一性，设 $H$ 是 $T$ 上连续且 $H^\Delta=0$ 的函数。每个开空档 $(u,v)$ 的端点满足 $v=\sigma(u)$，故 $H(u)=H(v)$。延拓 $\widetilde H=H\circ\ell_T$ 因而在空档的两个端点及中间都取同一值。它在整段 $[a,b]$ 连续。具体地，若 $x\in T$ 且 $y\ge x$，有 $\ell_T(y)\in[x,y]$。若 $y<x$，改读不小于 $y$ 的第一个时间点 $r_T(y)=\min(T\cap[y,b])\in[y,x]$，由两端等值知 $H(r_T(y))=\widetilde H(y)$。这两种读法都让 $y\to x$ 时所选点趋向 $x$。

对任意 $x<b$，$\widetilde H$ 的右导数为零。在空档内部或右散点，它在右边一个小区间内为常数。在右稠密点 $x$，给 $h>0$ 小到 $x+h\le b$，令 $u=\ell_T(x+h)\in[x,x+h]$。若 $u=x$，差商为零，否则

$$
\left|\frac{\widetilde H(x+h)-\widetilde H(x)}{h}\right|
\le\left|\frac{H(u)-H(x)}{u-x}\right|\longrightarrow0.
$$

连续函数若在所有 $x<b$ 的右导数为零，就在 $[a,b]$ 恒定。若它在某一子区间 $[c,d]$ 右端值大于左端值，减去足够小的正斜率一次项后仍有此关系。新的函数在 $[c,d]$ 取得最小值的点可以选在 $d$ 之前，但它的右导数严格为负，故该点右侧存在更小的值，矛盾。把原函数取负可排除右端值小于左端值。于是 $\widetilde H$ 恒定，$H$ 也恒定。把这一结论用在两个原函数的差上，得到唯一性与端点公式。$\square$

连续性假设在稠密点发挥作用。若 $T=[0,1]$ 且 $g=\mathbf1_{\{0\}}$，积分原函数恒为零，故它在 $0$ 的右导数为零，而 $g(0)=1$。下一章的积分因子将只在稠密点要求这项连续性，在跳跃处直接利用该点的积分权重。

## 习题

<div data-mb-exercise="timescale-01-forward-square">

**1.1　混合时间尺度上的平方读数。** 令 $T=\{0\}\cup[1,2]\cup\{4\}$。写出 $\sigma,\mu$ 与 $T^\kappa$，并求 $t\mapsto t^2$ 在每种定义点的 $\Delta$ 导数。

</div>

<div data-mb-exercise="timescale-01-integration-by-parts">

**1.2　带前跳因子的分部积分。** 设 $f,g$ 在 $T$ 上连续并在 $T^\kappa$ 上 $\Delta$ 可微，且两者导数各可扩充为 $T$ 上有界 Borel 函数，在 $T^\kappa$ 的右稠密点连续。对 $c,d\in T$，求 $\int_c^d f(\sigma(t))g^\Delta(t)\,\Delta t$ 的分部积分式。

</div>

<div data-mb-exercise="timescale-01-mixed-integral">

**1.3　空档留下多大权重。** 取 $T=[0,1]\cup[2,3]$，$g(t)=t$，$G(t)=\int_0^t g(s)\,\Delta s$。求 $G(1),G(2),G(3)$ 和 $G^\Delta(1)$，并比较 $G(3)$ 与通常的 $\int_0^3 t\,dt$。

</div>

<div data-mb-exercise="timescale-01-accumulating-grid">

**1.4　时间点在零处积聚。** 取 $T=\{0\}\cup\{1/n:n=1,2,\ldots\}$ 与 $g(t)=t$。计算 $\int_{1/3}^{1}g(t)\,\Delta t$。令 $G(t)=\int_0^t g(s)\,\Delta s$，用 $0\le G(t)\le t^2$ 直接检验 $G^\Delta(0)$。

</div>

<div data-mb-exercise="timescale-01-point-mass-difference">

**1.5　改变一个点的读数。** 在 $T_1=[0,2]$ 和 $T_2=\{0\}\cup[1,2]$ 上分别令 $g(t)=\mathbf1_{\{0\}}(t)$。计算 $\int_0^2g(t)\,\Delta t$ 和积分原函数在 $0$ 的 $\Delta$ 导数，说明这个点在两种积分中获得了怎样的权重。

</div>
