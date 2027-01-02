# 第一百六十二章 测度型 Prandtl–Ishlinskii 算子的逆与 Stieltjes 测度

有限 PI 模型的逆由变换后的阈值及累计斜率的倒数差构造。本章将正权 play 叠加推广至非负有限测度，并利用 Lebesgue–Stieltjes 测度表示构造逆算子。通过有限阈值离散的收敛性，证明非正测度确定的 PI 算子为原模型的全路径双向逆，并给出原算子和逆算子的一致误差估计。

## 162.1 正阈值测度模型与加载曲线

令 $\mu$ 为 $(0,A]$ 上的有限非负 Borel 测度，$A>0$、$M=\mu((0,A])$，$c>0$。在零初始值路径空间 $\mathcal X=\{x\in C([0,T]):x(0)=0\}$ 上使用零初始状态的 play 算子。定义

$$
(\Phi_\mu x)(t)=cx(t)+\int_{(0,A]}(P_a x)(t)\,d\mu(a).
$$

若非负原阈值测度 $\bar\mu$ 在零有原子质量 $d=\bar\mu(\{0\})$，则该原子对积分的贡献为 $dP_0x=dx$，可将其吸收到基准系数中（原基准系数正时新系数仍正）。以下令 $c$ 表示吸收后的系数、$\mu$ 表示限制于正阈值的测度。由第159章，对共同零初值有 $\|P_ax-P_bx\|_\infty\le|a-b|$，且 $\|P_ax\|_\infty\le\|x\|_\infty$，故 $a\mapsto P_ax$ 在可分 Banach 空间 $C([0,T];\mathbb R)$ 中连续有界、Bochner 可积（阈值测度有限）。时间求值泛函连续，故 Bochner 积分等于逐时刻积分所得路径；积分连同线性项保持零初始值。

由 play 稳定性及积分不等式得

$$
\|\Phi_\mu x-\Phi_\mu\tilde x\|_\infty
\le(c+M)\|x-\tilde x\|_\infty.
$$

初次加载曲线为

$$
F(t)=ct+\int_{(0,A]}(t-a)_+d\mu(a),\qquad t\ge0.
$$

该函数凸且严格递增，且对 $0\le s<t$ 有 $c(t-s)\le F(t)-F(s)\le(c+M)(t-s)$，因为正部函数的差属于区间 $[0,t-s]$。故 $F$ 从 $[0,\infty)$ 双射到自身，反函数 $G=F^{-1}$ 为凹、Lipschitz 函数。此处 $G$ 仅为初次加载曲线的反函数，尚须证明其确定一般反转路径的逆算子。

## 162.2 倒数累计斜率与逆 Stieltjes 测度

由差商及支配收敛，$F$ 的右导数为

$$
F'_+(t)=c+\mu((0,t]),\qquad t\ge0,
$$

当自变量超过 $A$ 时采用测度的零延拓。特别地 $F'_+(0)=c$。设 $s=F(t)$，当 $h\downarrow0$ 时，$G(s+h)-G(s)\downarrow0$，比值

$$
\frac{G(s+h)-G(s)}h
=\frac{G(s+h)-t}{F(G(s+h))-F(t)}
$$

可得 $G'_+(s)=1/F'_+(G(s))$。定义右连续的非增函数

$$
g(s)=G'_+(s)=\frac1{c+\mu((0,G(s)])}.
$$

它从 $g(0)=1/c$ 非增至 $1/(c+M)$，并在 $s\ge B=F(A)$ 后保持常数；由于 $\mu((0,t])\to0$ 当 $t\downarrow0$（有限测度的从上连续性），$g$ 在零点右连续。由有限变差的 Lebesgue–Stieltjes 测度构造，存在唯一有限非正 Borel 测度 $\nu$（定义在 $(0,B]$），使

$$
\nu((u,v])=g(v)-g(u)\quad(0\le u<v\le B).
$$

由定义 $\nu$ 是 $(0,B]$ 上的测度，向 $[0,B]$ 零延拓后有 $\nu(\{0\})=0$；这不排除其拓扑支撑包含零点。由于 $\nu$ 非正，其总变差为 $-\nu$，而 $\nu((0,B])=g(B)-g(0)$，故

$$
|\nu|((0,B])=\frac1c-\frac1{c+M}.
$$

若 $\mu$ 在 $a$ 处有原子质量 $\mu(\{a\})=\Delta>0$，在 $b=F(a)$ 处的逆测度的原子由相应左右极限确定

$$
\nu(\{b\})=
\frac1{c+\mu((0,a])}-\frac1{c+\mu((0,a))}
=-\frac{\Delta}{(c+\mu((0,a]))(c+\mu((0,a)))} .
$$

因此离散阈值情形与第161章的倒数斜率差一致；一般逆测度并非仅将原测度取负后沿 $F$ 作推前，因为每个阈值的系数与对应的累计质量有关。

由 $G$ Lipschitz 因而绝对连续，其经典导数几乎处处等于右导数，所以

$$
G(t)=\int_0^t g(s)\,ds
=\frac tc+\int_{(0,B]}(t-b)_+d\nu(b).
$$

由测度定义及零延拓，对于 $s\ge0$ 有 $g(s)=1/c+\int_{(0,B]}\mathbf1_{\{b\le s\}}d\nu(b)$（$s>B$ 时两端均为常值）。对 $s\in[0,t]$ 积分，指标函数对 $ds\otimes|\nu|$ 的积分不超过 $t|\nu|((0,B])<\infty$，故可交换有符号测度积分次序，且 $\int_0^t\mathbf1_{\{b\le s\}}ds=(t-b)_+$。由于 $G(0)=0$ 及其绝对连续性，上述表示成立。由此定义候选全路径逆算子

$$
\Psi_\nu y=\frac yc+\int_{(0,B]}P_b y\,d\nu(b).
$$

其 Lipschitz 常数上界为 $1/c+|\nu|((0,B])=2/c-1/(c+M)$，且仍取值于零首值路径空间。以下证明该算子为全路径双向逆，而非仅对单调加载路径成立。

## 162.3 阈值离散化与一致误差界

在区间 $(0,A]$ 上取网格 $0=t_0<t_1<\cdots<t_n=A$，使最大步长 $h_n\to0$；将各区间 $(t_{j-1},t_j]$ 的测度质量集中至右端点 $t_j$，得到有限离散非负测度 $\mu_n$。定义有限 PI 算子 $\Phi_n$ 及初次加载曲线 $F_n$。两者均保持基准系数 $c$，总阈值质量 $M$ 不变。由阈值稳定性 $\|P_ax-P_{t_j}x\|_\infty\le |a-t_j|\le h_n$，故对于任意输入路径，有以下与振幅无关的一致估计

$$
\|\Phi_\mu x-\Phi_nx\|_\infty\le Mh_n.
$$

初次加载曲线也满足 $\sup_{t\ge0}|F(t)-F_n(t)|\le Mh_n$，由 $(t-a)_+$ 关于 $a$ 的 Lipschitz 性。记逆曲线 $G_n=F_n^{-1}$，由于两曲线的共同斜率下界为 $c$，

$$
|G_n(s)-G(s)|
\le c^{-1}|F_n(G(s))-F_n(G_n(s))|
=c^{-1}|F_n(G(s))-F(G(s))|\le Mh_n/c.
$$

每个有限离散模型的系数为非负权重（零权重可去除），累计斜率均不小于 $c>0$，故由第161章具有全路径双向逆 $\Psi_n$。其逆测度 $\nu_n$ 由变换后的阈值 $F_n(t_j)$ 与相邻倒数斜率差构成，非正，总变差均为 $1/c-1/(c+M)$。若 $M=0$，各逆测度均为零，所有原、逆算子退化为乘 $c$ 与乘 $1/c$ 的线性算子；以下论证同样成立。由 $F_n(t_j)\le(c+M)t_j\le(c+M)A$，支撑均包含于共同紧区间 $[0,B_*]$，$B_*=(c+M)A$。

## 162.4 逆测度的弱收敛与算子极限

将 $\nu$ 与 $\nu_n$ 零延拓为 $[0,B_*]$ 上的有限测度。由总变差一致有界及连续函数空间的 Riesz 表示定理、Banach–Alaoglu 定理；由于 $C([0,B_*])$ 可分，在有界对偶球上弱星拓扑可度量，故上述测度序列相对序列紧。任一子序列皆有进一步弱星收敛的子列，设其极限为 $\tilde\nu$。

对任意 $t\ge0$，函数 $b\mapsto(t-b)_+$ 在共同紧区间连续，所以沿收敛子列取极限得

$$
\frac tc+\int_{[0,B_*]}(t-b)_+d\tilde\nu(b)
=\lim_n G_n(t)=G(t).
$$

该表示式唯一确定测度。对任意有限带符号测度 $\xi$ 取右导数，有

$$
\frac{d^+}{dt}\int_{[0,B_*]}(t-b)_+d\xi(b)=\xi([0,t])\quad(t\ge0),
$$

由于右差商绝对值不超过 1 且逐点趋于 $1_{\{b\le t\}}$，可对总变差测度应用支配收敛定理。于是函数唯一确定测度的累积分布，包含 $t=0$ 的可能原子以及支撑右端的原子。第2节已给 $\nu$ 的同一表示，故 $\tilde\nu=\nu$。由相对序列紧性及子列极限的唯一性，整列 $\nu_n$ 弱星收敛到 $\nu$。

固定路径 $y\in\mathcal X$。由159.2节，$b\mapsto P_by$ 从 $[0,B_*]$ 到连续函数空间在一致范数下为 1-Lipschitz 连续（对所有非负阈值均定义）。当 $(b_n,t_n)\to(b,t)$，有 $|(P_{b_n}y)(t_n)-(P_by)(t)|\le|b_n-b|+|(P_by)(t_n)-(P_by)(t)|\to0$，故两变量求值联合连续。定义 $k_t(b)=(P_by)(t)$，联合连续函数在紧区间乘积 $[0,B_*]\times[0,T]$ 上一致连续，故 $t\mapsto k_t$ 在 $C([0,B_*])$ 的一致范数下连续，其像 $\{k_t:0\le t\le T\}$ 为紧集。

记 $K_y=\{k_t:0\le t\le T\}$、$V=1/c-1/(c+M)$。对任意 $\epsilon>0$，取 $K_y$ 的有限 $\epsilon$-网 $\{k_{t_1},\ldots,k_{t_N}\}$（一致范数）。对任意 $k_t$ 选 $\|k_t-k_{t_j}\|_\infty\le\epsilon$，则 $|\int k_t\,d(\nu_n-\nu)|\le|\int k_{t_j}\,d(\nu_n-\nu)|+2V\epsilon$，因为两测度总变差均为 $V$。对 $t$ 取上确界并令 $n\to\infty$，有限网点的配对差均趋零，得 $\limsup_n\sup_t|\int k_t\,d(\nu_n-\nu)|\le 2V\epsilon$；令 $\epsilon\downarrow0$，可得

$$
\|\Psi_n y-\Psi_\nu y\|_\infty\longrightarrow0 .
$$

由此，测试函数族的紧性保证了测度配对关于时间的一致收敛。

## 162.5 全路径双向逆与统一离散误差

各 $\Phi_n$ 的 Lipschitz 常数至多 $c+M$，所有 $\Psi_n$ 的 Lipschitz 常数至多 $L=2/c-1/(c+M)$。对固定的 $x$，应用三角不等式得

$$
\begin{aligned}
\|\Psi_\nu(\Phi_\mu x)-x\|_\infty
&\le\|\Psi_\nu(\Phi_\mu x)-\Psi_n(\Phi_\mu x)\|_\infty\\
&\quad+L\|\Phi_\mu x-\Phi_nx\|_\infty .
\end{aligned}
$$

这里 $\Psi_n\Phi_nx=x$。第4节与离散误差上界保证右端趋于零，故 $\Psi_\nu\Phi_\mu=I$。为证明反向复合，利用 $\Phi_n\Psi_ny=y$，

$$
\|\Phi_\mu(\Psi_\nu y)-y\|_\infty
\le Mh_n+(c+M)\|\Psi_\nu y-\Psi_n y\|_\infty
\longrightarrow0 .
$$

因此候选算子是全路径双向逆，模型在零初值连续输入空间上构成双 Lipschitz 同构。

还可从双向逆得到逆算子的统一离散误差界。对于任意 $y$，

$$
\begin{aligned}
\|\Psi_n y-\Psi_\nu y\|_\infty
&=\|\Psi_n(\Phi_\mu\Psi_\nu y)-\Psi_n(\Phi_n\Psi_\nu y)\|_\infty\\
&\le L Mh_n .
\end{aligned}
$$

该误差界与输入振幅及反转次数无关，也适用于无有限变差的连续输入。该结论依赖正测度、正基准系数及共同零初始记忆：若每个阈值有任意不相容初值，不能直接应用上述逆公式。

## 162.6 均匀阈值测度的显式逆密度

取 $\mu(da)=m\,da$ 在 $(0,A]$ 上，其中 $m>0$。若 $0\le t\le A$，加载曲线为 $F(t)=ct+mt^2/2$；若 $t\ge A$，则 $F(t)=(c+mA)t-mA^2/2$。令 $B=cA+mA^2/2$，当 $0\le s\le B$，

$$
G(s)=\frac{\sqrt{c^2+2ms}-c}m,\qquad
g(s)=\frac1{\sqrt{c^2+2ms}}.
$$

当 $s\ge B$，有 $g(s)=1/(c+mA)$。两个分段表达式在 $B$ 处连续，因为 $\sqrt{c^2+2mB}=c+mA$。因此逆测度在零和 $B$ 处无原子，且在正阈值内部的密度为

$$
d\nu(s)=-\frac{m}{(c^2+2ms)^{3/2}}\,1_{(0,B)}(s)\,ds.
$$

积分其密度的绝对值得 $1/c-1/(c+mA)$，与一般总变差公式相符。故全路径逆为

$$
x=\frac yc-\int_0^B\frac{m}{(c^2+2ms)^{3/2}}P_s y\,ds .
$$

原测度虽具有常密度，逆测度密度仍随累计斜率的变化而变化。此差异体现了逆 Stieltjes 测度与原测度之间的非线性关系。

## 习题

<div data-mb-exercise="ch162-ex01">

推导测度 PI 加载曲线的双 Lipschitz 界及右导数，证明逆函数的右导数是原曲线对应右导数的倒数。

</div>

<div data-mb-exercise="ch162-ex02">

构造逆 Stieltjes 测度，求其总变差及在变换阈值处的原子，并证明其加载曲线表示。

</div>

<div data-mb-exercise="ch162-ex03">

证明将阈值量化至右端点后原算子的一致误差估计，以及加载曲线和相应反函数的一致误差估计。

</div>

<div data-mb-exercise="ch162-ex04">

证明有限逆测度的弱星收敛、各固定路径上的一致范数收敛，从而建立双向逆及对所有输入的一致离散逆误差界。

</div>

<div data-mb-exercise="ch162-ex05">

在 $\mu(da)=m\,da$ 的均匀正阈值分布情况下，计算原加载曲线、逆加载曲线和逆测度密度，核对逆 Lipschitz 常数。

</div>

[本章习题解答](SOLUTIONS.md#第一百六十二章)
