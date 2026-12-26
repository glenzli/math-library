# 第二章　扰动变窄而不变矮时，同指数导数会怎样

考虑 $g(t)=\sin t$。在 $L^p([0,1])$ 的每条固定方向上，零点处的导数都是恒等映射；但是取越来越窄的高度为 $\pi$ 的脉冲，线性化会漏掉整个脉冲。若把定义域换成带计数测度的 $\ell^p$，小 $\ell^p$ 范数却能直接保证所有坐标都小。区别出自输入的几何，而不是 $\sin$ 的某一阶导数失效。

## 固定方向并没有错

在本节令 $\Omega=[0,1]$ 取 Lebesgue 测度，$1\le p<\infty$，$g\in C^1(\mathbb R)$ 且 $|g'|\le M$。逐点算子 $\mathcal N_g:L^p\to L^p$ 有定义。对任意 $u,h\in L^p$，当实数 $t\to0$（$t\ne0$），
$$
\frac{g(u+th)-g(u)}{t}\longrightarrow g'(u)h\quad\text{于 }L^p.
$$
确实，商逐点收敛，且它与极限之差的绝对值至多 $2M|h|$，可以对差的 $p$ 次幂应用标量支配收敛。由此每条固定方向都得到相同的有界线性候选 $h\mapsto g'(u)h$。若 Fréchet 导数存在，只需令扰动取为 $th$ 并比较差商，便知它只能是这个候选。

然而 Fréchet 微分要求小余项对所有小范数扰动同时成立。接下来让支撑变化，而将高度固定为某一个常数。

## 无原子空间强迫标量函数是仿射的

**定理 2.1（在一点可微就强迫全局仿射）。** 在上述 $L^p([0,1])$ 上，若 $\mathcal N_g:L^p\to L^p$ 在某个 $u$ 处 Fréchet 可微，则存在 $A,B\in\mathbb R$ 使 $g(s)=As+B$ 对所有 $s\in\mathbb R$ 成立。反过来对任意这样的 $g$，逐点算子在每点均 Fréchet 可微。

**证明。** 固定非零有理数 $c$，考察
$$
R_c(x)=g(u(x)+c)-g(u(x))-g'(u(x))c .
$$
若 $R_c$ 非零的集合正测，则存在 $\eta>0$ 使 $A_c=\{|R_c|\ge\eta\}$ 正测。将 $[0,1]$ 划成长度不超过 $1/n$ 的有限个区间，至少一个区间与 $A_c$ 的交 $E_n$ 正测。故 $0<\mu(E_n)\le1/n$。取 $h_n=c1_{E_n}$，其 $L^p$ 范数趋零，而候选线性化的余项为 $1_{E_n}R_c$，因此
$$
\frac{\|\mathcal N_g(u+h_n)-\mathcal N_g(u)-g'(u)h_n\|_p}
{\|h_n\|_p}\ge \frac{\eta}{|c|}.
$$
这与可微性矛盾，所以对每个非零有理 $c$，$R_c=0$ 几乎处处。取这些零例外集的可数并，并去掉 $u$ 不取实值的零集，余下有全测度。任选其中一个点 $x_0$。连续性将
$$
g(u(x_0)+c)=g(u(x_0))+g'(u(x_0))c
$$
从有理数延拓至所有实 $c$，故 $g$ 是仿射函数。反向若 $g(s)=As+B$，则 $\mathcal N_g(u+h)-\mathcal N_g(u)=Ah$，余项恒为零。$\square$

这一证明在每个小集合中重复取同一个高度。它不要求 $u$ 本身取某个常值，也不要求 $u$ 的值域包含区间；选择一个满足全部有理高度恒等式的点，已经控制了整个标量函数。若同样的脉冲余项改用 $L^q$ 范数（$q<p$），这个例证只给出随集合缩小而趋零的比例，不再迫使 $R_c$ 消失。第一章的降指数微分因此与这里的刚性并不冲突。

## 当小范数真的意味着小幅值

**命题 2.2（计数测度与一致范数上的微分）。** 设 $g\in C^1(\mathbb R)$，其导数有界且一致连续。若 $g(0)=0$，则逐点算子 $\mathcal N_g:\ell^p(\mathbb N)\to\ell^p(\mathbb N)$ 对每个 $1\le p<\infty$ 为 $C^1$。在任意正测度空间的实 $L^\infty$ 上，不要求 $g(0)=0$，则 $\mathcal N_g:L^\infty\to L^\infty$ 为 $C^1$。两者的导数都为 $h\mapsto g'(u)h$。

**证明。** 对计数测度，$g(0)=0$ 和 $|g'|\le M$ 给出 $|g(u_n)|\le M|u_n|$。有界可测函数的像仍是有界可测函数，因此后一映射也有定义。两种情形的候选导数作为乘子，范数不超过 $M$。沿用第一章的一元余项公式；记这里的输入与输出共同范数为 $\|\cdot\|_X$，则
$$
\|g(u+h)-g(u)-g'(u)h\|_X\le
\omega(\|h\|_\infty)\|h\|_X \le \omega(\|h\|_X)\|h\|_X .
$$
计数测度的 $\ell^p$ 中，任何一个坐标的绝对值都不超过整列的 $p$ 范数；$L^\infty$ 中两者就是同一个范数。正因为有这个一致幅值控制，右侧除以 $\|h\|_X$ 后趋零。最后 $\|D\mathcal N_g(u)-D\mathcal N_g(v)\|\le\omega(\|u-v\|_\infty)\le\omega(\|u-v\|_X)$，给出导数连续性。$\square$

例如在计数测度下，$g=\tanh$ 给出非线性的 $\ell^p\to\ell^p$ 可微映射，其在零处的导数为恒等。若保留同一可数集合，却让第 $n$ 个单点只有 $2^{-n}$ 的质量，一个常高脉冲放到很远的原子上，$L^p$ 范数以 $2^{-n/p}$ 缩小，幅值却不缩小。原子性并不单独保证可微；单点能够拥有任意小的正质量，便又使集中扰动成为可能。

## 习题

<div data-mb-exercise="same-exponent-sine-spikes">

**2.1** 在 $[0,1]$ 的 $L^p$ 上取 $g(t)=\sin t$。计算零点的固定方向导数，构造比例余项恰为一的小范数扰动。

</div>

<div data-mb-exercise="same-exponent-smooth-not-affine">

**2.2** 令 $g(t)=\sqrt{1+t^2}$。证明 $\mathcal N_g:L^p([0,1])\to L^p([0,1])$ 为 Lipschitz 且每个基点、每个固定方向均有方向导数，却没有任何 Fréchet 可微点。

</div>

<div data-mb-exercise="same-exponent-counting-tanh">

**2.3** 令 $g(t)=\tanh t$。在计数测度的 $\ell^p$ 上，求逐点算子在零处的导数，并用一元积分给出一个显式三次范数余项界。

</div>

<div data-mb-exercise="same-exponent-finitely-many-atoms">

**2.4** 对有限集合 $\Omega=\{1,\ldots,N\}$，赋予严格正的原子质量 $\mu_i$，取加权 $L^p$ 范数。设 $g'$ 有界且一致连续。证明同指数逐点算子在所有点为 $C^1$，给出控制逐点幅值的常数，解释该常数如何依赖最小质量。

</div>

<div data-mb-exercise="same-exponent-vanishing-atom-weights">

**2.5** 在 $\mathbb N$ 上赋予第 $n$ 个单点质量 $2^{-n}$（$n\ge1$），设 $g\in C^1$、$|g'|\le M$ 且不仿射。证明 $\mathcal N_g:L^p\to L^p$ 在任意常值基点均无 Fréchet 导数。请指出推翻可微性的余项比例为何不依赖所选原子的质量。

</div>
