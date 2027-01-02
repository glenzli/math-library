# 第十七章　反常积分与含参积分的一致收敛

对每个 $t>0$，$\int_0^\infty t e^{-tx}\,dx=1$，但当 $t\downarrow0$ 时，被积函数在每个固定点逐点趋于零。该例表明，对无穷区间上的含参积分，仅凭逐点收敛不能交换极限与积分。本章由反常积分的柯西判据出发，建立一致尾积分估计，并讨论积分与极限、积分与求导的交换条件。

## 17.1　反常积分收敛的柯西判据

设 $u$ 在 $[a,\infty)$ 上局部黎曼可积。记 $\int_a^\infty u$ 为 $\int_a^R u$ 在 $R\to\infty$ 时的有限极限，若此极限存在。有限端点处的反常积分见[第六章](06_fundamental_theorem_of_calculus.md)；若有多个奇异端点或区间内的奇点，应适当分割区间，要求各段反常积分分别收敛，不能以不同端点处的发散项相互抵消来代替收敛。

**命题 17.1（反常积分的柯西判据）。** $\int_a^\infty u$ 收敛，当且仅当对每个 $\varepsilon>0$，存在 $A_0\ge a$，使得对所有实数 $B\ge A\ge A_0$ 都成立
$$
\left|\int_A^B u(x)\,dx\right|<\varepsilon.
\tag{17.1}
$$
若 $\int_a^\infty|u|<\infty$，则 $\int_a^\infty u$ 收敛；反之不一定。

**证明。** 记 $S(R)=\int_a^R u(x)\,dx$。由区间可加性，$S(B)-S(A)=\int_A^B u(x)\,dx$。若 $S(R)$ 在 $R\to\infty$ 时有有限极限，由三角不等式立即得到 (17.1)。反之，若 (17.1) 成立，实数列 $S(a+n)$ 满足柯西条件，故由实数完备性收敛于某个 $L$。任给 $\varepsilon>0$，用 $\varepsilon/2$ 取 $A_0$，再取足够大的整数 $n$，使 $a+n\ge A_0$ 且 $|S(a+n)-L|<\varepsilon/2$。对任意 $R\ge a+n$，有 $|S(R)-S(a+n)|<\varepsilon/2$，故 $|S(R)-L|<\varepsilon$，即 $S(R)\to L$。对非负 $|u|$，截断积分的有界性使其单调收敛；再用 $|\int_A^B u|\le\int_A^B|u|$ 得绝对收敛蕴涵收敛。相应的比较估计也适用于反常积分：若 $|u|\le v$ 且非负 $v$ 的积分有限，右边的尾段可用 $v$ 的尾部控制。

**定理 17.2（反常积分的狄利克雷判据）。** 设 $h:[a,\infty)\to\mathbb R$ 连续，有一个满足 $|H|\le M$ 的原函数；设 $g$ 为非负、单调不增的 $C^1$ 函数，且 $g(x)\to0$。则 $\int_a^\infty g(x)h(x)\,dx$ 收敛；对任意 $B\ge A\ge a$，有
$$
\left|\int_A^B gh\,dx\right|\le2M g(A).
\tag{17.2}
$$

**证明。** 在截断段令 $H_A(x)=H(x)-H(A)$，则 $H_A(A)=0$，且 $|H_A|\le2M$。分部积分后，
$$
\left|\int_A^B gh\,dx\right|
\le2M g(B)+2M\int_A^B(-g'(x))\,dx=2M g(A).
$$
分部积分利用原函数 $H_A$ 的一致界估计振荡积分，而不需要控制 $h$ 的绝对值积分。令 $A\to\infty$，(17.1) 给出收敛。

例如 $\int_1^\infty \sin x/x^\alpha\,dx$ 对所有 $\alpha>0$ 收敛，截断尾误差不超过 $2A^{-\alpha}$。不过在 $[2k\pi+\pi/6,2k\pi+5\pi/6]$ 上，$|\sin x|\ge1/2$；每段对绝对值积分的贡献至少是 $c_\alpha k^{-\alpha}$（$k\ge1$）。因 $0<\alpha\le1$ 时 $k^{-\alpha}\ge k^{-1}$，由第八章例题 8.5 的调和级数发散可知原积分并非绝对收敛，故为条件收敛；当 $\alpha>1$ 时由 $\int_1^\infty x^{-\alpha}dx<\infty$ 得绝对收敛。

## 17.2　含参反常积分的一致收敛与求导

设 $J=[t_-,t_+]$，$u(t,x)$ 在 $J\times[a,\infty)$ 上连续。写 $F_R(t)=\int_a^R u(t,x)\,dx$。若对任意 $\varepsilon>0$，存在 $A_0\ge a$，使对每个 $t\in J$、所有实数 $B\ge A\ge A_0$ 都有
$$
\left|\int_A^B u(t,x)\,dx\right|<\varepsilon,
$$
则称该含参积分满足一致柯西条件。

**命题 17.3（一致柯西条件与连续性）。** 若含参积分满足一致柯西条件，则 $F_R$ 一致收敛到 $F(t)=\int_a^\infty u(t,x)\,dx$，并且 $F$ 连续。

**证明。** 每个固定 $t$ 用 (17.1) 得到 $F(t)$。对给定 $\varepsilon>0$，在一致柯西条件中使用 $\varepsilon/2$ 并取相应的 $A_0$。取 $A=R\ge A_0$，令 $B\to\infty$，得 $|F(t)-F_R(t)|\le\varepsilon/2<\varepsilon$，其中 $A_0$ 与 $t$ 无关。在每个有限矩形 $J\times[a,R]$，$u$ 的一致连续性保证 $F_R$ 连续。连续函数的一致极限仍连续，可见[第九章](09_uniform_convergence_of_functions.md)。研究某一参数点的连续性时，只需在其相对于参数域的邻域内满足一致条件。一种充分条件是存在非负可积函数 $v$，使 $|u(t,x)|\le v(x)$ 对所有参数成立；也可利用 (17.2) 获得条件收敛情形的一致尾部估计。

**定理 17.4（反常积分号下求导）。** 进一步设 $\partial_t u$ 连续。若在某个 $t_0\in J$，$\int_a^\infty u(t_0,x)\,dx$ 收敛，且参数导数 $\partial_tu$ 的反常积分在 $J$ 上满足一致柯西条件，则所有 $t\in J$ 的 $F(t)$ 存在，在 $J$ 的内部
$$
F'(t)=\int_a^\infty \partial_tu(t,x)\,dx .
\tag{17.3}
$$

**证明。** 对有限 $R$，连续的 $\partial_tu$ 使 $F_R'(t)=G_R(t):=\int_a^R\partial_tu(t,x)\,dx$。具体地，对内部参数 $t$ 和充分小的非零 $h$，将 $[u(t+h,x)-u(t,x)]/h$ 与 $\partial_tu(t,x)$ 的差写成 $\partial_tu(s,x)-\partial_tu(t,x)$ 在有向区间 $[t,t+h]$ 上的平均；由一致连续性，后者的绝对值对 $x\in[a,R]$ 一致趋于零。积分后的误差再乘以 $R-a$，即得所述求导公式。由命题 17.3，$G_R$ 一致收敛到连续的 $G$，即 (17.3) 右侧。微积分基本定理给
$$
F_R(t)=F_R(t_0)+\int_{t_0}^t G_R(s)\,ds .
$$
首项依假设收敛，第二项的误差不超过 $|J|\sup_J|G_R-G|$，也一致趋零。令 $R\to\infty$，得 $F(t)=F(t_0)+\int_{t_0}^t G(s)\,ds$；再由微积分基本定理求导即得 (17.3)。因此，无须事先假设原积分一致收敛：只需原积分在某一参数点收敛，且参数导数的反常积分一致收敛。

## 17.3　指数因子辅助下的狄利克雷积分

考察以下反常积分，其收敛性将在下文确定：
$$
I(t)=\int_0^\infty e^{-tx}\frac{\sin x}{x}\,dx,\qquad t\ge0,
$$
在 $x=0$ 处把 $\sin x/x$ 连续延拓为 $1$。由中值定理和 $|\cos x|\le1$，有 $|\sin x/x|\le1$，所以对 $t>0$ 原积分绝对收敛。可在任何紧参数区间 $t\ge\eta>0$ 上用 $e^{-\eta x}$ 支配 $\partial_tu=-e^{-tx}\sin x$，故 (17.3) 及直接计算指数正弦的截断积分给出
$$
I'(t)=-\int_0^\infty e^{-tx}\sin x\,dx=-\frac1{1+t^2}.
$$
在截断段可用实原函数 $-e^{-tx}(t\sin x+\cos x)/(1+t^2)$，无穷远的项因 $t>0$ 而消失。又 $|I(t)|\le\int_0^\infty e^{-tx}dx=1/t$，故 $\lim_{t\to\infty}I(t)=0$。在 $[t,B]$ 上应用微积分基本定理，再令 $B\to\infty$，得 $I(t)=\int_t^\infty(1+s^2)^{-1}ds$。在 $(-\pi/2,\pi/2)$ 内，$\tan$ 的导数为 $1+\tan^2$ 且严格为正；由反函数求导法则，反正切函数的导数为 $(1+s^2)^{-1}$，并且 $\arctan s\to\pi/2$ 当 $s\to+\infty$。因此 $I(t)=\pi/2-\arctan t$。

须另外处理 $t=0$ 的情形：若将 $t=0$ 代入导数积分，得到发散的 $\int_0^\infty\sin x\,dx$。然而，要证明原积分在 $t=0$ 处连续，只需在 $x\ge A>0$ 应用定理 17.2。函数 $g_t(x)=e^{-tx}/x$ 对所有 $t\ge0$ 都下降到零，且 $g_t(A)\le1/A$；所以原积分的尾界 $2/A$ 一致适用。命题 17.3 于是给出 $I(0)=\lim_{t\downarrow0}I(t)=\pi/2$。这里用于连续性的尾部估计与用于积分号下求导的尾部估计分别针对原被积函数和参数导数，二者不能混同。

## 习题

本章的 $\log$ 表示自然对数。

<div data-mb-exercise="ch17-ex01">

**练习 17.1**　判定 $\int_2^\infty\sin x/(x\log x)\,dx$ 是绝对收敛、条件收敛还是发散，并给出尾部误差上界。

</div>

<div data-mb-exercise="ch17-ex02">

**练习 17.2**　对 $u(t,x)=t e^{-tx}$、$t\in[0,1]$、$x\ge0$，求出 $F(t)=\int_0^\infty u(t,x)\,dx$。计算 $\sup_{t\in[0,1]}|F(t)-F_R(t)|$，解释为什么截断函数连续，极限却可以不连续。

</div>

<div data-mb-exercise="ch17-ex03">

**练习 17.3**　从 $\int_0^\infty e^{-tx}dx=1/t$（$t>0$）出发，连续两次在积分号下求导，计算 $\int_0^\infty x^2 e^{-tx}dx$。明确指出两次求导的统一可积上界。

</div>

<div data-mb-exercise="ch17-ex04">

**练习 17.4**　对 $a,b>0$ 证明
$$
\int_0^\infty\frac{e^{-ax}-e^{-bx}}{x}\,dx=\log\frac ba .
$$
处理零点和无穷远两个端点，再以 $b$ 为参数求导并利用 $b=a$ 的值。

</div>

<div data-mb-exercise="ch17-ex05">

**练习 17.5**　对 $a,b>0$，用阻尼 $e^{-tx}$ 先算 $t>0$ 时 $\int_0^\infty e^{-tx}(\cos(ax)-\cos(bx))\,dx/x$，再证明可令 $t\downarrow0$；求未加阻尼时的积分值。提示：把 $b$ 当参数时，导数中会出现 $\sin(bx)$。

</div>

[本章习题解答](SOLUTIONS.md#第十七章)
