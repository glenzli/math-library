# 第六十九章　Bernstein 函数与 Lévy 型积分表示

本章将 Bernstein–Widder 定理推广到零点处未必有有限极限的完全单调函数，允许表示测度具有无穷总质量，但要求每个正参数的 Laplace 积分有限。进一步对导数完全单调的非负光滑函数积分，建立 Bernstein 函数的 Lévy 型积分表示及其唯一性、逆向判据与加权可积条件。

## 69.1　一般 Bernstein–Widder 表示定理

设 $g$ 在 $(0,\infty)$ 完全单调，不再要求 $g(0+)$ 有限。对每个 $a>0$，平移后的函数 $g_a(t)=g(t+a)$ 完全单调，并连续延拓至 $t=0$。由第68章，存在唯一有限正测度 $\nu_a$ 于 $[0,\infty)$ 使

$$
g(t+a)=\int e^{-ts}\,d\nu_a(s)\quad(t\ge0).
$$

若 $b>a$，利用 $g(t+b)=g((t+b-a)+a)$，有

$$
g(t+b)=\int e^{-ts}e^{-(b-a)s}\,d\nu_a(s).
$$

由于 $b-a>0$，右端为有限正测度的 Laplace 变换。由唯一性

$$
\nu_b(ds)=e^{-(b-a)s}\nu_a(ds).
$$

于是测度 $\sigma(ds)=e^{as}\nu_a(ds)$ 不依赖于 $a>0$ 的选取。它在每个有限闭区间上的质量有限，因为 $e^{as}$ 在该区间有界，所以 $\sigma$ 为局部有限的正 Borel 测度；因 $[0,\infty)=\bigcup_{n\ge1}[0,n]$，它是 $\sigma$-有限测度，而总质量未必有限。给定 $t>0$ 取 $0<a<t$，由表示可得

$$
g(t)=\int_{[0,\infty)}e^{-ts}\,d\sigma(s),
$$

故此积分在每个正参数有限。若另一正测度也有这个表示，对任意固定 $a>0$，用 $e^{-as}$ 对两测度加权后都是有限正测度，并有相同的平移函数 Laplace 变换，所以加权后相等，再乘以 $e^{as}$，得到原测度相等。

反之，若 $\sigma$ 是 $[0,\infty)$ 上的正 Borel 测度，且每个正参数下 $\int e^{-ts}\,d\sigma(s)<\infty$，则 $\sigma([0,R])\le e^R\int e^{-s}\,d\sigma(s)<\infty$，故该测度局部有限且 $\sigma$-有限。再固定任意紧区间 $[c,C]\subset(0,\infty)$，有 $s^k e^{-ts}\le C_{c,k}e^{-cs/2}$，由假设后者可积。故可逐阶在积分号下求导，并得到完全单调性。例如 $g(t)=t^{-1}$ 的表示测度是半轴上的 Lebesgue 测度，虽然总质量无穷，但每个正参数下的 Laplace 积分有限。

## 69.2　Bernstein 函数的积分表示

称 $f\in C^\infty(0,\infty)$ 为 Bernstein 函数，若 $f\ge0$ 且 $f'$ 完全单调。因为 $f'\ge0$，$f$ 单调不减，且对 $0<t\le1$ 有 $0\le f(t)\le f(1)<\infty$，故有限极限 $a=f(0+)\ge0$ 存在。对 $g=f'$ 应用 69.1，得正测度 $\sigma$。记 $b=\sigma(\{0\})\ge0$，并在 $(0,\infty)$ 上定义 $\nu(ds)=s^{-1}\sigma(ds)$。这里 $b$ 有限，因为 $\sigma$ 局部有限；$\nu$ 为正 Borel 测度，在每个 $[1/n,n]$ 上有限（因该区间上 $s^{-1}\le n$），因而 $\sigma$-有限。

对 $0<\epsilon<t$，由微积分基本定理及 Tonelli 定理，

$$
f(t)-f(\epsilon)=\int_\epsilon^t f'(u)\,du
=b(t-\epsilon)+\int_{(0,\infty)}
\frac{e^{-\epsilon s}-e^{-ts}}{s}\,d\sigma(s).
$$

令 $\epsilon\downarrow0$，右端被积函数非负且单调增加，由单调收敛定理得到

$$
f(t)=a+bt+\int_{(0,\infty)}(1-e^{-ts})\,d\nu(s).
$$

取 $t=1$，由于 $f(1)$ 有限，最后一个积分有限。注意对 $s>0$ 恒有

$$
(1-e^{-1})\min\{1,s\}\le 1-e^{-s}\le\min\{1,s\}.
$$

在 $0<s\le1$，下界由函数 $1-e^{-s}$ 的凹性及两端点连线得到，在 $s\ge1$ 由单调性得到；上界来自 $1-e^{-s}\le s$ 和核函数小于一。因此必有

$$
\int_{(0,\infty)}\min\{1,s\}\,d\nu(s)<\infty.
$$

这就是 Lévy 型积分表示的加权可积性条件。该条件不要求 $\nu$ 总质量有限；在原点附近仅要求关于权函数 $s$ 的积分有限。

![Lévy 核一减指数在分段线性权函数上下界之间的比较](figures/69_levy_kernel_comparison.svg)

**图 69.1**　$t=1$ 时的核函数比较（绘制 $0\le s\le4$ 的部分）。函数 $1-e^{-s}$ 始终介于两条分段线性界之间；在 $s=1$ 处达到下界。由于上下界仅差一个正的常数因子，对正测度积分的有限性等价于权函数 $\min\{1,s\}$ 的可积性。

## 69.3　逆向判据、唯一性及端点极限

设 $a,b\ge0$、$\nu$ 为 $(0,\infty)$ 上的正 Borel 测度，且满足上述加权可积性，由 69.2 的积分式定义 $f$。因 $0\le1-e^{-ts}\le\min\{ts,1\}$，且对固定 $t$ 该上界不超过 $\max\{1,t\}\min\{s,1\}$，故积分有限。令 $t\downarrow0$，对 $0<t\le1$ 使用 $\min\{s,1\}$ 作为可积支配函数，得到 $f(0+)=a$。

在任何紧子区间 $t\ge c>0$ 内，对 $k\ge1$ 的导数核 $s^k e^{-ts}$，当 $s\le1$ 时不超过 $s$，当 $s>1$ 时被有限常数 $C_{c,k}$ 控制。由加权可积性可逐阶在积分号下求导。具体有

$$
f'(t)=b+\int_{(0,\infty)} s e^{-ts}\,d\nu(s),\qquad
(-1)^k(f')^{(k)}(t)\ge0\quad(k\ge0).
$$

故 $f$ 是 Bernstein 函数。$a=f(0+)$ 唯一；导数的 Laplace 表示测度是 $b\delta_0+s\nu(ds)$，由 69.1 唯一。从而 $b$ 与 $\nu$ 也唯一（在 $(0,\infty)$ 上可除以 $s$）。此外 $f'(t)\to b$ 当 $t\to\infty$：对 $t\ge1$，$s e^{-ts}$ 被 $s e^{-s}$ 控制，而它相对于 $\nu$ 可积，且点态趋零。常数项和线性项因此分别由函数及其导数在相应端点的极限确定。

## 69.4　对数函数与分数幂的表示

对 $f(t)=\log(1+t)$，$f'(t)=1/(1+t)$，由第68章，其导数测度为 $e^{-s}ds$。所以 $a=b=0$、$\nu(ds)=e^{-s}ds/s$，表示为

$$
\log(1+t)=\int_0^\infty(1-e^{-ts})\frac{e^{-s}}s\,ds.
$$

该测度在原点任意邻域内的质量均为无穷，但乘以权函数 $s$ 后在原点附近可积，且无穷远指数衰减。

对 $f(t)=t^\alpha$，$0<\alpha<1$，由 Gamma 积分

$$
f'(t)=\alpha t^{\alpha-1}
=\frac{\alpha}{\Gamma(1-\alpha)}\int_0^\infty e^{-ts}s^{-\alpha}\,ds.
$$

故 $a=b=0$、$\nu(ds)=\alpha s^{-1-\alpha}ds/\Gamma(1-\alpha)$，且

$$
t^\alpha=\frac{\alpha}{\Gamma(1-\alpha)}
\int_0^\infty(1-e^{-ts})s^{-1-\alpha}\,ds.
$$

其加权可积性条件等价于零点的 $\int_0^1 s^{-\alpha}ds<\infty$ 和无穷远的 $\int_1^\infty s^{-1-\alpha}ds<\infty$。两个端点条件对应 $0<\alpha<1$；$\alpha=1$ 的线性函数则属于单独的 $bt$ 项，不适用上述密度公式。

## 69.5 习题

<div data-mb-exercise="ch69-ex01">

**习题 69.1（平移测度与一般表示唯一性）。** 通过平移函数的有限测度表示，证明 $\nu_b(ds)=e^{-(b-a)s}\nu_a(ds)$（$b>a>0$），再证明未平移的表示测度唯一。

</div>

<div data-mb-exercise="ch69-ex02">

**习题 69.2（负幂完全单调函数的表示）。** 证明 $g(t)=t^{-\gamma}$ 对 $t>0$、$\gamma>0$ 完全单调，并求表示测度。说明该测度为什么不能是有限测度。

</div>

<div data-mb-exercise="ch69-ex03">

**习题 69.3（Lévy 表示及加权可积性）。** 从 Bernstein 函数一阶导数的 Laplace 表示重新推导 Lévy 型积分式，证明 $\nu$ 的加权可积性条件，并验证它足以保证每个 $t>0$ 下积分有限。

</div>

<div data-mb-exercise="ch69-ex04">

**习题 69.4（有限 Lévy 测度的例子）。** 对 $f(t)=2+3t+5(1-e^{-4t})$，计算积分表示中的 $a,b,\nu$ 并验证定义。由 $t\downarrow0$ 与 $t\to\infty$ 的相应极限核对 $a,b$。

</div>

<div data-mb-exercise="ch69-ex05">

**习题 69.5（分数幂表示常数及可积条件）。** 对 $0<\alpha<1$，直接通过分部积分计算 $\int_0^\infty (1-e^{-ts})s^{-1-\alpha}ds$，与 69.4 的表示常数比较。说明两端的可积性为何恰需指定的指数范围。

</div>

[本章习题解答](SOLUTIONS.md#第六十九章)
