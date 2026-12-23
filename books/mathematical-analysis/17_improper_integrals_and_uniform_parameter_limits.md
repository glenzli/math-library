# 第十七章　把积分上限推到无穷，参数还能一起动吗

对每个 $t>0$，$\int_0^\infty t e^{-tx}\,dx=1$，但令 $t$ 降到零以后，被积函数在每个固定位置都变成了零。少掉的积分没有在某个点突然消失，而是跑到越来越远的地方。本章先用尾积分判定收敛，再找到可以同时控制多个参数的尾界。这样才知道什么时候能交换取极限、求导和积分。

## 17.1　收不收敛，问远处任意一截

设 $u$ 在 $[a,\infty)$ 上局部 Riemann 可积。记 $\int_a^\infty u$ 为 $\int_a^R u$ 在 $R\to\infty$ 时的有限极限，若此极限存在。有限端点处的反常积分见[第六章](06_fundamental_theorem_of_calculus.md)；若有多个坏端点，先把区间分开，要求每段各自收敛，不能在无穷远或奇点两侧靠互相抵消来代替收敛。

**命题 17.1（尾段 Cauchy 判据）。** $\int_a^\infty u$ 收敛，当且仅当对每个 $\varepsilon>0$，存在 $A_0$，使得 $B\ge A\ge A_0$ 时都成立
$$
\left|\int_A^B u(x)\,dx\right|<\varepsilon.
\tag{17.1}
$$
若 $\int_a^\infty|u|<\infty$，则 $\int_a^\infty u$ 收敛；反之不一定。

**证明。** $\int_A^B u=\int_a^B u-\int_a^A u$，故 (17.1) 正是截断积分满足实数的 Cauchy 条件。对非负 $|u|$，截断积分的有界性使其单调收敛；再用 $|\int_A^B u|\le\int_A^B|u|$ 得绝对收敛蕴涵收敛。定积分比较也能搬到无穷远：若 $|u|\le v$ 且非负 $v$ 的积分有限，右边的尾段可用 $v$ 的尾部控制。

**定理 17.2（有振荡的尾界）。** 设 $h:[a,\infty)\to\mathbb R$ 连续，有一个满足 $|H|\le M$ 的原函数；设 $g$ 为非负、单调不增的 $C^1$ 函数，且 $g(x)\to0$。则 $\int_a^\infty g(x)h(x)\,dx$ 收敛；对任意 $B\ge A\ge a$，有
$$
\left|\int_A^B gh\,dx\right|\le2M g(A).
\tag{17.2}
$$

**证明。** 在截断段令 $H_A(x)=H(x)-H(A)$，则 $H_A(A)=0$，且 $|H_A|\le2M$。分部积分后，
$$
\left|\int_A^B gh\,dx\right|
\le2M g(B)+2M\int_A^B(-g'(x))\,dx=2M g(A).
$$
关键在于分部积分让远处峰谷的来回摆动进入有界的 $H_A$，不再把每个峰的模直接相加。令 $A\to\infty$，(17.1) 给出收敛。

例如 $\int_1^\infty \sin x/x^\alpha\,dx$ 对所有 $\alpha>0$ 收敛，截断尾误差不超过 $2A^{-\alpha}$。不过在 $[2k\pi+\pi/6,2k\pi+5\pi/6]$ 上，$|\sin x|\ge1/2$；每段对绝对值积分的贡献至少是 $c_\alpha k^{-\alpha}$（$k\ge1$）。因此 $0<\alpha\le1$ 时只是条件收敛；当 $\alpha>1$ 时由 $\int_1^\infty x^{-\alpha}dx<\infty$ 得绝对收敛。

## 17.2　对参数一致的尾界，能做两件不同的事

设 $J=[t_-,t_+]$，$u(t,x)$ 在 $J\times[a,\infty)$ 上连续。写 $F_R(t)=\int_a^R u(t,x)\,dx$。如果尾段条件 (17.1) 中的 $A_0$ 可以**同时**适用于所有 $t\in J$，就称尾积分一致小。

**命题 17.3（一致尾界与连续性）。** 若尾积分一致小，则 $F_R$ 一致收敛到 $F(t)=\int_a^\infty u(t,x)\,dx$，并且 $F$ 连续。

**证明。** 每个固定 $t$ 用 (17.1) 得到 $F(t)$。取 $A=R\ge A_0$ 并令 $B\to\infty$，尾界给 $|F(t)-F_R(t)|\le\varepsilon$，而这个 $\varepsilon$ 与 $t$ 无关。在每个有限矩形 $J\times[a,R]$，$u$ 的一致连续性保证 $F_R$ 连续。连续函数的一致极限仍连续，可见[第九章](09_uniform_convergence_of_functions.md)。如果只关心某个参数点，只需在它的一段邻域上保证一致。非负可积上界 $|u(t,x)|\le v(x)$ 是一种办法；也可用 (17.2) 对条件收敛统一控制。

**定理 17.4（反常积分号下求导）。** 进一步设 $\partial_t u$ 连续。若在某个 $t_0\in J$，$\int_a^\infty u(t_0,x)\,dx$ 收敛，且 $\partial_t u$ 的尾积分在 $J$ 上一致小，则所有 $t\in J$ 的 $F(t)$ 存在，在 $J$ 的内部
$$
F'(t)=\int_a^\infty \partial_tu(t,x)\,dx .
\tag{17.3}
$$

**证明。** 对有限 $R$，连续的 $\partial_tu$ 使 $F_R'(t)=G_R(t):=\int_a^R\partial_tu(t,x)\,dx$。例如把差商写成 $\partial_tu$ 在一段参数区间上的平均，再用紧矩形上一致连续性，让差商一致收敛。由命题 17.3，$G_R$ 一致收敛到连续的 $G$，即 (17.3) 右侧。微积分基本定理给
$$
F_R(t)=F_R(t_0)+\int_{t_0}^t G_R(s)\,ds .
$$
首项依假设收敛，第二项的误差不超过 $|J|\sup_J|G_R-G|$，也一致趋零。令 $R\to\infty$，得 $F(t)=F(t_0)+\int_{t_0}^t G(s)\,ds$；再由微积分基本定理求导即得 (17.3)。这说明不需要事先猜出原积分统一收敛：一个锚点的收敛和全区间导数的统一尾界足够。

## 17.3　先加阻尼算值，再证明阻尼能拿掉

记
$$
I(t)=\int_0^\infty e^{-tx}\frac{\sin x}{x}\,dx,\qquad t\ge0,
$$
在 $x=0$ 处把 $\sin x/x$ 延拓为 $1$。对 $t>0$，可在任何紧参数区间 $t\ge\eta>0$ 上用 $e^{-\eta x}$ 支配 $\partial_tu=-e^{-tx}\sin x$，故 (17.3) 及直接计算指数正弦的截断积分给出
$$
I'(t)=-\int_0^\infty e^{-tx}\sin x\,dx=-\frac1{1+t^2}.
$$
在截断段可用实原函数 $-e^{-tx}(t\sin x+\cos x)/(1+t^2)$，无穷远的项因 $t>0$ 而消失。又 $|I(t)|\le\int_0^\infty e^{-tx}dx=1/t$，所以由 $I(+\infty)=0$ 得 $I(t)=\int_t^\infty(1+s^2)^{-1}ds=\pi/2-\arctan t$。

必须另外判断 $t=0$：若硬把 $t=0$ 代入导数积分，就遇到不收敛的 $\int_0^\infty\sin x\,dx$。但要令**原积分**里的 $t$ 降到零，只需在 $x\ge A>0$ 用定理 17.2。函数 $g_t(x)=e^{-tx}/x$ 对所有 $t\ge0$ 都下降到零，且 $g_t(A)\le1/A$；所以原积分的尾界 $2/A$ 一致适用。命题 17.3 于是给出 $I(0)=\lim_{t\downarrow0}I(t)=\pi/2$。连续性和求导用的是两种不同的尾界，不能彼此代替。

## 习题

<div data-mb-exercise="ch17-ex01">

**习题 17.1。** 判定 $\int_2^\infty\sin x/(x\log x)\,dx$ 是绝对收敛、条件收敛还是发散，并给出尾部误差上界。

</div>

<div data-mb-exercise="ch17-ex02">

**习题 17.2。** 对 $u(t,x)=t e^{-tx}$、$t\in[0,1]$、$x\ge0$，求出 $F(t)=\int_0^\infty u(t,x)\,dx$。计算 $\sup_{t\in[0,1]}|F(t)-F_R(t)|$，解释为什么截断函数连续，极限却可以不连续。

</div>

<div data-mb-exercise="ch17-ex03">

**习题 17.3。** 从 $\int_0^\infty e^{-tx}dx=1/t$（$t>0$）出发，连续两次在积分号下求导，计算 $\int_0^\infty x^2 e^{-tx}dx$。明确指出两次求导的统一可积上界。

</div>

<div data-mb-exercise="ch17-ex04">

**习题 17.4。** 对 $a,b>0$ 证明
$$
\int_0^\infty\frac{e^{-ax}-e^{-bx}}{x}\,dx=\log\frac ba .
$$
处理零点和无穷远两个端点，再以 $b$ 为参数求导并利用 $b=a$ 的值。

</div>

<div data-mb-exercise="ch17-ex05">

**习题 17.5。** 对 $a,b>0$，用阻尼 $e^{-tx}$ 先算 $t>0$ 时 $\int_0^\infty e^{-tx}(\cos(ax)-\cos(bx))\,dx/x$，再证明可令 $t\downarrow0$；求未加阻尼时的积分值。提示：把 $b$ 当参数时，导数中会出现 $\sin(bx)$。

</div>

[本章习题解答](SOLUTIONS.md#第十七章)
