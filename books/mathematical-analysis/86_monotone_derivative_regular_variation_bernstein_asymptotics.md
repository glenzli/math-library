# 第八十六章　单调导数与 Bernstein 函数的高阶导数渐近

一般函数的渐近关系不能直接微分，即使较小的函数余项，其导数也可能主导渐近行为。Bernstein 函数的导数具有完全单调性，因此可利用单调差商估计，将正则变化首项传递至各固定阶导数。本章分别研究内部指数及零、一两个边界指数，并给出一般单调函数的反例。

## 86.1　单调导数的差商夹逼

设 $H$ 在某指定端点的邻域内为正且连续可微，在指定端点（$x\to\infty$ 或 $x\downarrow0$）具有指数 $\gamma\in\mathbb R$ 的正则变化，即 $H(\lambda x)/H(x)\to\lambda^\gamma$ 对每个 $\lambda>0$ 成立。若 $H'$ 在该邻域非增，取固定的 $\lambda>1$，并令 $x$ 充分靠近指定端点，使 $[x/\lambda,\lambda x]$ 包含于该邻域，由被积导数的单调性，

$$
\frac{H(\lambda x)-H(x)}{(\lambda-1)x}\le H'(x)
\le\frac{H(x)-H(x/\lambda)}{(1-1/\lambda)x}.
$$

若 $H'$ 非减，则两差商的上下界角色互换。这些不等式不要求 $H'$ 为正：它可能在整个区间为负。

在 $H'$ 非增的情形，两侧乘 $x/H(x)>0$ 并取所选端点的下、上极限，得到

$$
\frac{\lambda^\gamma-1}{\lambda-1}
\le\liminf\frac{xH'(x)}{H(x)}
\le\limsup\frac{xH'(x)}{H(x)}
\le\frac{1-\lambda^{-\gamma}}{1-1/\lambda}.
$$

当 $\lambda\downarrow1$，两端都趋于 $\gamma$。若 $H'$ 非减，则归一化后，左侧差商作为上界、右侧差商作为下界，而两者在 $\lambda\downarrow1$ 都趋于 $\gamma$，故所得极限相同。因此

$$
\boxed{\frac{xH'(x)}{H(x)}\longrightarrow\gamma.}
$$

如果 $\gamma\ne0$，最终有 $H'(x)\sim\gamma H(x)/x$，导数的符号确定，且 $|H'|$ 具有指数 $\gamma-1$ 的正则变化。若 $\gamma=0$，只得到 $xH'(x)=o(H(x))$，并没有得到任意统一的进一步非零首项。该结论依赖 $H'$ 单调，而仅有 $H$ 单调不足以得到关于点态导数的夹逼不等式。

## 86.2　内部指数的高阶导数渐近

设 $F$ 为第69章定义的非零 Bernstein 函数，因而 $F\ge0$、$F'\ge0$ 且 $F'$ 完全单调。$F$ 非零保证它在正轴上严格正（可从 Lévy 表示直接看出）。若 $F$ 在某一端点以指数 $\alpha\in(0,1)$ 正则变化，由 $F'$ 非增及 86.1，

$$
F'(x)\sim \alpha F(x)/x.
$$

因此 $F'$ 最终严格正，且以指数 $\alpha-1<0$ 正则变化。完全单调性说明 $F''$ 非减，因为 $F'''\ge0$；再将第86.1节的结论应用于 $F'$，得到 $-F''(x)\sim(1-\alpha)F'(x)/x$。

一般地，记 $H_k(x)=(-1)^{k-1}F^{(k)}(x)$，$k\ge1$。它是非负完全单调函数，$H_k'=-H_{k+1}$ 非减且非正（因为 $H_{k+1}$ 非增且非负）。若已经知道 $H_k$ 的指数为 $\alpha-k<0$，则差商引理给 $H_{k+1}(x)\sim(k-\alpha)H_k(x)/x$，且其指数为 $\alpha-k-1$。归纳得到

$$
\boxed{(-1)^{k-1}F^{(k)}(x)\sim
\alpha(1-\alpha)(2-\alpha)\cdots(k-1-\alpha)\frac{F(x)}{x^k},\quad k\ge1.}
$$

$k=1$ 时约定空积为一，故系数为 $\alpha$。两个端点的证明相同，且不要求 $F$ 为完全 Bernstein 函数；一般 Bernstein 函数的导数完全单调已足够。

由函数的正则变化首项可确定各固定阶导数的渐近首项。相应系数与幂函数 $x^\alpha$ 的导数系数一致；上述论证以完全单调性为依据，并未直接微分原渐近关系。

## 86.3　边界指数的高阶小量关系

如果 $F$ 在所选端点慢变（$\alpha=0$），86.1 给 $xF'(x)/F(x)\to0$。对任意 $k\ge1$，由于 $H_{k+1}$ 非负非增，

$$
H_k(x/2)-H_k(x)
=\int_{x/2}^x H_{k+1}(t)dt
\ge\frac{x}{2}H_{k+1}(x).
$$

从而 $H_{k+1}(x)\le 2H_k(x/2)/x$。若 $H_k(x)=o(F(x)/x^k)$，由固定尺度的正则变化关系 $F(x/2)/F(x)\to1$（或任意指数下趋于常数），代入即得 $H_{k+1}(x)=o(F(x)/x^{k+1})$。由 $k=1$ 的起点归纳，

$$
\frac{x^k(-1)^{k-1}F^{(k)}(x)}{F(x)}\longrightarrow0
\qquad(k\ge1,\ \alpha=0).
$$

若 $\alpha=1$，第86.1节给出 $F'(x)\sim F(x)/x$，所以 $F'$ 最终正且慢变。对 $F'$ 再应用 86.1，得 $-F''(x)=o(F'(x)/x)=o(F(x)/x^2)$；再应用上述单调估计递推，

$$
\frac{xF'(x)}{F(x)}\longrightarrow1,\qquad
\frac{x^k(-1)^{k-1}F^{(k)}(x)}{F(x)}\longrightarrow0\quad(k\ge2,\ \alpha=1).
$$

两端点边界情形的高阶归一化导数不再具有内部指数的严格正极限。例如慢变中的常值函数的高阶导数全零，而对数增长函数的导数却非零。上述小量关系不能写成与零系数的首项渐近等价。

## 86.4　显式导数与反例

若 $F(x)=x^\alpha$、$0<\alpha<1$，直接微分给内部系数精确成立。若 $F(x)=\log(1+x)$，它是 Bernstein 函数，在无穷端慢变，而

$$
(-1)^{k-1}F^{(k)}(x)=\frac{(k-1)!}{(1+x)^k}.
$$

于是 $x^kH_k(x)/F(x)\sim (k-1)!/\log x\to0$，与边界零指数一致。在零端 $F(x)\sim x$，同样由显式式子验证一阶导数归一化趋一、$k\ge2$ 时比值趋零。

为说明差商引理的单调导数条件不可省略，取 $0<\alpha<1$，在 $x\ge1$ 上令

$$
g(x)=\alpha x^{\alpha-1}\left(1+\tfrac12\sin x\right),\qquad
H(x)=1+\int_1^x g(t)dt.
$$

函数 $H$ 为正且严格递增。分部积分表明 $\int_1^x t^{\alpha-1}\sin t\,dt$ 有有限极限：边界项有界并收敛，剩余积分因 $t^{\alpha-2}$ 可积。因此 $H(x)=x^\alpha+O(1)\sim x^\alpha$，因而在无穷端以指数 $\alpha$ 正则变化，但

$$
\frac{xH'(x)}{H(x)}=\frac{\alpha x^\alpha}{H(x)}(1+\tfrac12\sin x)
$$

沿 $x_n=\pi/2+2\pi n$ 和 $y_n=3\pi/2+2\pi n$分别趋于 $3\alpha/2$ 与 $\alpha/2$，没有极限。该函数本身单调，而对数斜率没有极限，故原函数单调不能代替导数单调。

## 86.5 习题

<div data-mb-exercise="ch86-ex01">

**习题 86.1（单调导数的夹逼）。** 证明导数单调时的固定倍数差商夹逼，分别处理 $H'$ 非增及非减，并推出两个端点的 $xH'/H\to\gamma$。

</div>

<div data-mb-exercise="ch86-ex02">

**习题 86.2（内部指数的高阶导数）。** 利用 Bernstein 函数导数完全单调，证明内部指数 $0<\alpha<1$ 的全部固定阶导数渐近公式，明确归纳中的指数。

</div>

<div data-mb-exercise="ch86-ex03">

**习题 86.3（边界指数的高阶小量）。** 证明边界指数零与一时各个归一化导数的小项结论，解释为何高阶小项可以通过积分单调估计逐阶传播。

</div>

<div data-mb-exercise="ch86-ex04">

**习题 86.4（幂函数与对数函数的导数）。** 直接对 $F(x)=x^\alpha$ 与 $F(x)=\log(1+x)$ 求所有高阶导数，并核对内部指数及两个边界结论。

</div>

<div data-mb-exercise="ch86-ex05">

**习题 86.5（单调函数的导数反例）。** 对 86.4 末尾构造的正单调 $H$，用分部积分严格证明其正则变化指数为 $\alpha$，而一阶对数导数不存在极限，说明原函数单调不能替代导数单调。

</div>

[本章习题解答](SOLUTIONS.md#第八十六章)
