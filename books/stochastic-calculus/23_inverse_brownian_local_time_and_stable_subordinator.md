# 第二十三章　局部时走一格，现实中要等多久

布朗运动不会在零点停住一段正长度的时间，但它又反复回到零，于是零点局部时仍能累积。若给定要累积多少局部时，再问钟表上的时间过了多久，答案有一种很不同的形状：局部时的增量有连续路径，而它的反时钟却会跳；即使只要求积累固定的一格，等待的平均值也可能无穷。本章先把这个等待化成一个普通的首次到达时刻，再算它的独立增量及跳跃尺度。

## 23.1　用一条反射路径读出逆局部时

设 $B$ 是从零出发的布朗运动，$L_t=L_t^0(B)$ 采用[第十四章](14_brownian_local_time_and_tanaka.md)的对称归一化：
$$
|B_t|=S_t+L_t,\qquad S_t=\int_0^t\operatorname{sgn}(B_u)\,dB_u.
$$
$L$ 连续非减、只在 $B=0$ 时增长。对每个固定 $T$，由 Tonelli 和 $B_u$ 在 $u>0$ 的无原子性，$\int_0^T\mathbf1_{\{B_u=0\}}du=0$ 几乎处处；对整数 $T$ 取交便可同时使用。故 $S$ 的二次变差恰等于 $t$，由[上一章](22_continuous_martingale_quadratic_variation_clock.md)或第十五章的特征函数论证可知 $S$ 也是布朗运动。由[第十五章](15_skorokhod_reflection_and_neumann_boundary.md)定理 15.1 的反射唯一性，
$$
L_t=\sup_{0\le u\le t}(-S_u)^+.
\tag{23.1}
$$

置 $T_\ell=\inf\{t\ge0:L_t>\ell\}$，其中 $\ell\ge0$ 是局部时参数。对每个固定 $\ell>0$，$T_\ell$ 几乎处处等于 $S$ 首次到达 $-\ell$ 的时刻 $H_\ell$。确实，(23.1) 将 $T_\ell$ 写成首次严格低于 $-\ell$ 的下确界；第一次碰到后，按布朗强 Markov 性与反射原理，任何正时间区间内都几乎立刻再向下越过。这个比较是对每个**确定的** $\ell$ 成立的；不能把首次碰到和跑出同一平段的两端在所有随机水平上混为一谈。$T_0=0$ 几乎处处，且 $L$ 无界（布朗运动几乎必然到达任意固定的负水平）。连续非减无界函数的右反时钟是右连续、非减且有左极限的；在某一水平对应整个平段时，右端与左端的差正形成一跳。

## 23.2　逆时钟的增量是独立的

**定理 23.1（逆局部时的 Laplace 指数）。** $(T_\ell)_{\ell\ge0}$ 是一个非减的 Lévy 过程（subordinator，亦称从属过程），且
$$
\mathbb E e^{-\lambda T_\ell}=\exp(-\ell\sqrt{2\lambda}),
\qquad \lambda\ge0,\ \ell\ge0.
\tag{23.2}
$$
特别地，$T_\ell$ 同分布于 $\ell^2T_1$。对 $\ell>0$，其密度为
$$
f_\ell(t)=\frac{\ell}{\sqrt{2\pi}\,t^{3/2}}
           e^{-\ell^2/(2t)},\qquad t>0 .
\tag{23.3}
$$

**证明。** 每个 $T_\ell$ 是停止时刻（$L$ 连续适应），且 $L_{T_\ell}=\ell$。它之后任意短的区间都会遇到 $L$ 增加的时刻；$dL$ 支持在 $B=0$，故由连续性 $B_{T_\ell}=0$。从这个时刻起，布朗强 Markov 性给一个独立于当时过去的从零布朗过程，而 $L_{T_\ell+t}-L_{T_\ell}$ 正是这条新路径的局部时：将 Tanaka 公式在停止时刻前后相减，即得到新路径的同一分解。于是对任意固定 $a>0$，$T_{\ell+a}-T_\ell$ 的条件律同 $T_a$ 且不依赖 $\mathcal F_{T_\ell}$。逐段应用给平稳、独立增量。

对 $\lambda>0$，记 $\gamma=\sqrt{2\lambda}$。停止于 $H_\ell$ 的指数鞅
$$
\exp[-\gamma S_{t\wedge H_\ell}-\lambda(t\wedge H_\ell)]
$$
由 Itô 公式漂移项抵消，且一直不超过 $e^{\gamma\ell}$，所以期望为一。令 $t\to\infty$，在 $H_\ell$ 有限且 $S_{H_\ell}=-\ell$，由支配收敛得到 $1=e^{\gamma\ell}\mathbb E e^{-\lambda H_\ell}$，即 (23.2)；边界参数直接成立。由反射原理，$\Pr(H_\ell\le t)=2\Phi(-\ell/\sqrt t)$，其中 $\Phi$ 是标准正态分布函数，求导给 (23.3)。更换时间单位便得到 $T_\ell\overset d=\ell^2T_1$，从而 $T_a\to0$ 依概率当 $a\downarrow0$。结合独立平稳增量与右连续路径，即得次级过程断言。

## 23.3　用 Poisson 跳和读出稳定指数

**推论 23.2（跳幅测度）。** 逆局部时的路径分布等于以局部时为参数的纯跳累加
$$
\widetilde T_\ell=\int_{(0,\ell]\times(0,\infty)}s\,N(du,ds),
\qquad
N\text{ 的强度为 }du\,\nu(ds),\qquad
\nu(ds)=\frac{ds}{\sqrt{2\pi}\,s^{3/2}} .
\tag{23.4}
$$
这个 $\nu$ 给每单位局部时中跳幅落在指定范围的平均数。大的跳幅是原时钟里长的局部时平段，并不是说局部时本身有跳。

**证明。** 可按[第十八章](18_infinite_activity_levy_ito_construction.md)分层构造 Poisson 跳测度。$s>1$ 的跳次数在有限 $\ell$ 内有限，$s\le1$ 的跳和期望为 $\ell\int_0^1s\,\nu(ds)<\infty$，故全和几乎处处有限且不需要抵扣小跳。有限截断的 Poisson 指数公式和单调收敛给
$$
-\frac1\ell\log\mathbb E e^{-\lambda\widetilde T_\ell}
=\int_0^\infty(1-e^{-\lambda s})\frac{ds}{\sqrt{2\pi}\,s^{3/2}}
=\sqrt{2\lambda}.
$$
最后一个等号对 $\lambda>0$ 分部积分：边界项消失，留下
$2\lambda/\sqrt{2\pi}\int_0^\infty e^{-\lambda s}s^{-1/2}ds$；用高斯积分得结论。$\widetilde T$ 的增量由不相交的 Poisson 区间独立生成，故其增量律与 (23.2) 一致；在共同的有理局部时刻上有限维分布一致，右连续性把它扩展为同一路径分布。这也解释平方缩放对应指数 $1/2$ 的稳定律。

## 习题

[查看本章题解](SOLUTIONS.md#第二十三章)

<div data-mb-exercise="ch23-ex01">

**练习 23.1（有限等待，不等于有限平均）。** 写出 $T_2$ 的密度，说明它几乎处处有限，却没有有限均值。

</div>

<div data-mb-exercise="ch23-ex02">

**练习 23.2（跨两段局部时间）。** 求 $\mathbb E\exp[-aT_1-b(T_3-T_1)]$ 对 $a,b>0$ 的公式，并说明为什么两段分别以长度一、二计量，而不是用一、三。

</div>

<div data-mb-exercise="ch23-ex03">

**练习 23.3（哪些正阶矩存在）。** 取 $\ell>0$、$p>0$。用 (23.3) 判断 $\mathbb E T_\ell^p$ 何时有限，并在有限时用 $\Gamma$ 函数写出数值。

</div>

<div data-mb-exercise="ch23-ex04">

**练习 23.4（数长的平段）。** 用 (23.4) 求前 $\ell$ 单位局部时内逆时钟跳幅大于 $b>0$ 的次数分布，以及没有这样的跳的概率。这里的 $\ell$ 是不是实际经过的布朗时间？

</div>

<div data-mb-exercise="ch23-ex05">

**练习 23.5（相同边际，不是相同过程）。** 对固定 $t>0$，用 (23.1) 给 $L_t$ 的分布与均值。说明为何不能从 $L_t$ 与 $|B_t|$ 的同分布推断整个两个过程在路径上同分布。

</div>
