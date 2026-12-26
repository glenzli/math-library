# 第一章　降低输出指数，逐点线性化才有统一的余项

在 $[0,1]$ 上取 $h_\varepsilon=\pi 1_{(0,\varepsilon)}$。它在 $L^p$（$p<\infty$）中的范数为 $\pi\varepsilon^{1/p}$，却始终在非零处取同一个值 $\pi$。若把逐点函数 $\sin$ 在零处线性化为恒等函数，那么两者之差在这个小区间内仍有高度 $\pi$。以 $L^q$ 衡量余项，再除以输入的 $L^p$ 范数，得到 $\varepsilon^{1/q-1/p}$。指数差为正时，这种高而窄的扰动失去影响；指数差为零时，它始终造成比例为一的误差。

## 候选导数是一个乘法算子

设 $(\Omega,\Sigma,\mu)$ 为有限正测度空间，质量 $m=\mu(\Omega)$ 满足 $0<m<\infty$。以下 $L^p$ 都是实可测函数按几乎处处相等取商后得到的 Banach 空间。若 $g:\mathbb R\to\mathbb R$ 为 $C^1$ 函数且 $\|g'\|_\infty\le M<\infty$，定义逐点算子
$$
\mathcal N_g(u)(x)=g(u(x)).
$$
改变 $u$ 的代表不改变输出的等价类。由 $|g(t)|\le |g(0)|+M|t|$ 和有限测度上的 Hölder 不等式，对 $1\le q\le p<\infty$，$\mathcal N_g$ 从 $L^p$ 到 $L^q$ 有定义，且
$$
\|\mathcal N_g(u)-\mathcal N_g(v)\|_q
\le M m^{1/q-1/p}\|u-v\|_p.
$$

若有 Fréchet 导数，标量求导提示它应为 $h\mapsto g'(u)h$。先精确计算这种乘子作为 $L^p\to L^q$ 算子的范数。

**命题 1.1（降指数乘子的范数）。** 设 $1\le q<p<\infty$ 且 $1/r=1/q-1/p$。若 $b\in L^r$，则 $M_bh=bh$ 定义有界线性算子 $L^p\to L^q$，其范数为 $\|b\|_r$。

**证明。** 用指数 $r/q$ 和 $p/q$ 对 $\int|b|^q|h|^q$ 作 Hölder 估计，得上界。若 $b\ne 0$（在 $L^r$ 中），取 $h=|b|^{r/p}$。则 $\|h\|_p=(\int|b|^r)^{1/p}$，且 $q(1+r/p)=r$，所以 $\|bh\|_q=(\int|b|^r)^{1/q}$。比值正是 $\|b\|_r$。若 $b=0$，两边皆为零。$\square$

## 小幅值和小测度要分别用

假设 $g'$ 还一致连续。记
$$
\omega(\delta)=\sup\{|g'(s)-g'(t)|:s,t\in\mathbb R,\ |s-t|\le\delta\}.
$$
它不超过 $2M$，且 $\delta\downarrow0$ 时 $\omega(\delta)\to0$。由一元积分公式，
$$
g(s+t)-g(s)-g'(s)t
=t\int_0^1 \big(g'(s+\theta t)-g'(s)\big)\,d\theta .
$$
于是 $|t|\le\delta$ 时余项不超过 $\omega(\delta)|t|$，所有 $t$ 上不超过 $2M|t|$。前一个界负责较小幅值处，后一个界须和 $L^p$ 对尾部测度的控制一起用。

**定理 1.2（降指数的连续 Fréchet 微分）。** 在上述条件下，若 $1\le q<p<\infty$，$\mathcal N_g:L^p\to L^q$ 为 $C^1$ 映射，且
$$
D\mathcal N_g(u)h=g'(u)h.
$$

**证明。** 候选导数由命题 1.1 有界，因为 $g'(u)$ 有界且测度有限。令 $R=g(u+h)-g(u)-g'(u)h$。在 $|h|\le\delta$ 上用小幅值界；在 $|h|>\delta$ 上，因 $q-p<0$，
$$
\int_{\{|h|>\delta\}} |h|^q\,d\mu \le \delta^{q-p}\|h\|_p^p.
$$
故
$$
\|R\|_q\le \omega(\delta)m^{1/q-1/p}\|h\|_p
       +2M\delta^{1-p/q}\|h\|_p^{p/q}.
$$
对 $h\ne0$ 除以 $\|h\|_p$。固定 $\delta>0$ 后让 $\|h\|_p\to0$，第二项趋零，因为 $p/q>1$；再让 $\delta\downarrow0$ 使第一项的系数趋零。由 Fréchet 导数定义得结论。

为证导数连续，用前命题把差的算子范数写为 $\|g'(u)-g'(v)\|_r$。在 $|u-v|\le\delta$ 上差的绝对值至多 $\omega(\delta)$，其余处至多 $2M$；后者集合的测度不超过 $\delta^{-p}\|u-v\|_p^p$。因此差范数不超过
$$
\omega(\delta)m^{1/r}+2M\delta^{-p/r}\|u-v\|_p^{p/r}.
$$
先固定 $\delta$ 让 $v\to u$，再取 $\delta\downarrow0$，即得连续性。$\square$

## 余项的幂次还能不能提高

**推论 1.3（Lipschitz 导数与两个幂次）。** 若定理 1.2 的 $g'$ 另为 Lipschitz，令 $\theta=\min\{2,p/q\}$，则存在与 $u,h$ 无关的常数 $C$ 使
$$
\|\mathcal N_g(u+h)-\mathcal N_g(u)-D\mathcal N_g(u)h\|_q
\le C m^{1/q-\theta/p}\|h\|_p^\theta.
$$

**证明。** 若 $g'$ 的 Lipschitz 常数为 $L$，积分余项同时受 $L|h|^2/2$ 和 $2M|h|$ 控制。对 $|h|\le1$ 取前者，对 $|h|>1$ 取后者，得到 $C|h|^\theta$，其中 $1<\theta\le2$、$C=\max\{L/2,2M\}$。由于 $\theta q\le p$，有限测度上的 Hölder 估计给出所求范数界。$\square$

在 $[0,1]$ 上用 $g(t)=1-\cos t$ 检验这个界。基点 $u=0$ 的导数为零。若 $p<2q$，取 $h=\pi 1_{(0,\varepsilon)}$，余项范数是 $2\varepsilon^{1/q}=2\pi^{-p/q}\|h\|_p^{p/q}$。任何更高幂次都在 $\varepsilon\downarrow0$ 时失效。若 $p\ge2q$，取恒定的 $h=t$，那么余项为 $1-\cos t$，与 $t^2$ 之比趋于 $1/2$，同样不能提高二次幂。两种扰动中的前一种依靠支撑的收缩，后一种仅仅缩小幅值；输出指数决定了哪个限制更早出现。

## 习题

<div data-mb-exercise="superposition-multiplier-extremizer">

**1.1** 在 $[0,1]$ 上取 $p=4,q=2$ 和 $b(x)=x$。求 $M_b:L^4\to L^2$ 的范数，并给出一个非零的极大输入。

</div>

<div data-mb-exercise="superposition-sin-l4-l2">

**1.2** 对 $F:L^4([0,1])\to L^2([0,1])$、$F(u)=\sin u$，证明
$$
\|DF(u)-DF(v)\|\le\|u-v\|_4,\qquad
\|F(u+h)-F(u)-DF(u)h\|_2\le\tfrac12\|h\|_4^2.
$$

</div>

<div data-mb-exercise="superposition-square-map">

**1.3** 令 $2\le p<\infty$，$F:L^p\to L^{p/2}$ 定义为 $F(u)=u^2$。不用假设标量导数有界，直接证明 $F$ 为 $C^1$ 并求导数。

</div>

<div data-mb-exercise="superposition-absolute-value">

**1.4** 在 $[0,1]$ 上，$N(u)=|u|$ 从 $L^p$ 到 $L^q$（$1\le q<p<\infty$）是 Lipschitz。证明它在零处不是 Fréchet 可微，且在非零常值函数处为 Fréchet 可微，给出导数。后一个结论可对越过零点的集合做尾部估计。

</div>

<div data-mb-exercise="superposition-subsequence-continuity">

**1.5** 保留定理 1.2 的 $g\in C^1$、$\|g'\|_\infty\le M$，但不再要求 $g'$ 在全实线上一致连续。固定 $u\in L^p$，分出 $\{|u|>R\}$，在剩余处使用紧区间上一致连续性，证明 $\mathcal N_g$ 仍在 $u$ 处 Fréchet 可微，并有相同导数公式。这里只要求该点的可微性。

</div>
