# 第一百一十一章 Airy 初值逐点恢复与锐频率波包

上一章的全时间极大估计允许把光滑初值的逐点连续性推广到临界 Sobolev 类。但尺度必要性使用了全空间，是否可以只在固定的空间区间、只看趋于零的时间，从而降低初值的正则要求？本章首先完成临界收敛证明，再构造带宽为 $\sqrt N$ 的波包说明即使固定观察区间也不能降低统一极大估计的导数阶数。

## 111.1 临界初值的连续时间点态代表

设
$$
H^{1/4}(\mathbb R)=\left\{f\in L^2:\int(1+\xi^2)^{1/4}|\widehat f(\xi)|^2d\xi<\infty\right\}.
$$
$U(t)$ 在 $L^2$ 上由单位模 Fourier 乘子定义，具有强连续性；这本身不保证对每个固定的 $x$ 可同时定义所有时间的值。取 Schwartz 函数 $f_j$ 满足 $\|f_j-f\|_{H^{1/4}}\le2^{-j}$，令 $w_j=f_{j+1}-f_j$。上一章给
$$
\sum_{j\ge1}\left\|\sup_{t\in\mathbb R}|U(t)w_j|\right\|_4
\le C\sum_{j\ge1}\|w_j\|_{\dot H^{1/4}}<\infty .
$$
因此非负函数的级数 $\sum_j\mathcal M_Aw_j(x)$ 在 $L^4$ 有有限范数，几乎处处有限。这是由部分和的 Minkowski 不等式与单调收敛得到的，不要求所有点都收敛。

对每个级数有限的 $x$，函数序列 $t\mapsto U(t)f_j(x)$ 在整条时间线上一致 Cauchy。于是其极限 $u(t,x)$ 对时间连续，且所有时间可用同一空间零测集之外的代表定义。其可测性可从光滑函数点态极限及该公共集合推出。在每个固定时间 $t$，$U(t)f_j\to U(t)f$ 于 $L^2$，取子列几乎处处收敛即知 $u(t,\cdot)$ 是该 $L^2$ 等价类的代表。在 $t=0$ 同理 $u(0,x)=f(x)$ 几乎处处，所以
$$
\lim_{t\to0}u(t,x)=f(x)\quad\text{对几乎处处的 }x .
$$

事实上，对于每个固定 $j$，同样的极大界和 Fatou 给
$$
\left\|\sup_{t\in\mathbb R}|u(t,\cdot)-U(t)f_j|\right\|_4
\le C\|f-f_j\|_{\dot H^{1/4}},
$$
因为光滑近似差在公共集合上对所有时间一致收敛。若选择另一套光滑近似，两个所得时间连续代表在每个固定有理时间一致几乎处处；取可数零测集的并再使用时间连续性，可知二者在公共全测集上对全部实时间一致。故此处的逐点收敛具有代表无关的实质内容。

## 111.2 固定空间区间内的高频波包

为展示局部化仍不能降低阶数，固定一个非负、非零的 $\psi\in C_c^\infty((0,1))$ 且 $\|\psi\|_2=1$。取 $0<c\le1/10$、$W=c\sqrt N$，定义
$$
\widehat f_N(\xi)=W^{-1/2}\psi\left(\frac{\xi-N}{W}\right)\quad (N\ge1).
$$
于是 $\|f_N\|_2=1$，支撑在 $[N,N+W]$，并且每个固定实 $s$ 有 $\|f_N\|_{H^s}\asymp_s N^s$；这来自 $N\le|\xi|\le2N$。在固定空间带 $-2\le x\le-1$ 选择正时间
$$
t_N(x)=-\frac{x}{3N^2}.
$$
当 $N$ 足够大，它落在任何预先指定的 $(0,\delta)$ 中。设 $\xi=N+h$，展开相位得到精确恒等式
$$
x\xi+t_N(x)\xi^3
=\frac23xN-\frac{x}{N}h^2-\frac{x}{3N^2}h^3 .
$$
线性 $h$ 项完全消失。这是群速度的作用：在对应的时间，整个频带在观察点保持较好的相位同步。因为 $0\le h\le W$，
$$
\left|\frac{x}{N}h^2+\frac{x}{3N^2}h^3\right|
\le 2c^2+\frac{2c^3}{3\sqrt N}<\frac14 .
$$
乘去相位 $e^{2ixN/3}$ 后，波幅积分的实部至少是
$$
\frac{\cos(1/4)}{\sqrt{2\pi}}\int\widehat f_N(\xi)d\xi
=\frac{\cos(1/4)}{\sqrt{2\pi}}\sqrt W\int_0^1\psi(r)dr
\ge c_\psi N^{1/4}.
$$
这里 $c$ 已固定为正常数，故 $c_\psi>0$ 与 $N,x$ 无关。于是
$$
\sup_{0<t<\delta}|U(t)f_N(x)|\ge c_\psi N^{1/4},\qquad -2\le x\le-1 .
$$
对该单位长度区间上的任何 $L^p$ 范数，$1\le p\le\infty$，同样有下界数量级 $N^{1/4}$。若某个 $s<1/4$ 存在对一切 Schwartz 初值成立的局部 $L^p$ 极大估计，以 $H^s$ 范数为右端，代入波包便产生矛盾。相同下界也排除了该区间固定阈值的统一弱型估计。

由第110章强 $L^4$ 极大估计及有限区间上的 Hölder 不等式，局部 $1\le p\le4$ 在 $s=1/4$ 确实成立。两者合在一起精确确定这个范围内统一局部强极大估计的最小阶数。注意，构造的是一列不同的光滑初值，并不直接给出一个固定的低正则初值在正测度集上不收敛；后者需要额外论证，不能把估计失败当作已经完成的逐点发散证明。

## 111.3 带调制的逐点时间极大估计

第109章的调制分解，同样适用于时间极大函数。对时空频谱 $\widehat u(\tau,\xi)$ 定义
$$
\|u\|_{X^{s,b}}^2=\iint\langle\xi\rangle^{2s}
\langle\tau-\xi^3\rangle^{2b}|\widehat u(\tau,\xi)|^2d\tau d\xi.
$$
取 $\widehat f_\lambda(\xi)=\widehat u(\xi^3+\lambda,\xi)$，先在光滑紧频谱上有
$$
u(t,x)=\frac1{\sqrt{2\pi}}\int e^{it\lambda}U(t)f_\lambda(x)d\lambda .
$$
由三角不等式，逐点时间取上确界时模为一的时间调制不贡献增长；再由 Minkowski 和上一章的极大界，
$$
\begin{aligned}
\left\|\sup_t|u(t,\cdot)|\right\|_4
&\le (2\pi)^{-1/2}\int\|\mathcal M_A f_\lambda\|_4d\lambda\\
&\le C\int\|f_\lambda\|_{H^{1/4}}d\lambda
\le C C_b\|u\|_{X^{1/4,b}},
\end{aligned}
$$
其中 $C_b^2=\int\langle\lambda\rangle^{-2b}d\lambda$，在 $b>1/2$ 时有限。用紧光滑频谱逼近并选择误差可求和的子序列，如第1节构造在几乎每个空间点全时间连续的代表；逼近亦给 $L^2_{t,x}$ 收敛（因 $s,b>0$），故所得代表与原分布相符。

临界时间调制指数也存在真正障碍。取固定非零 Schwartz 初值 $f$，其频谱光滑紧支撑。对 $L\ge4$ 选光滑 $0\le\chi_L\le1$，支撑于 $[1,2L]$ 且在 $[2,L]$ 为一。令
$$
\widehat\theta_L(\lambda)=\frac{\chi_L(\lambda)}{\lambda\sqrt{\log L}},
\qquad u_L(t,x)=\theta_L(t)U(t)f(x).
$$
其时空频谱恰好是 $\widehat\theta_L(\tau-\xi^3)\widehat f(\xi)$，故 $\|u_L\|_{X^{1/4,1/2}}=\|\theta_L\|_{H^{1/2}}\|f\|_{H^{1/4}}\le C_f$，而
$$
|\theta_L(0)|\ge(2\pi)^{-1/2}\frac{\log(L/2)}{\sqrt{\log L}}\ge c\sqrt{\log L}.
$$
由于极大值包含零时刻，左侧至少 $|\theta_L(0)|\|f\|_4$，无界。因此不能把转移界的 $b>1/2$ 改成 $b=1/2$；更小的 $b$ 对输入范数只有进一步减小。有限调制带 $|\tau-\xi^3|\le L$ 时，Cauchy–Schwarz 仍给因子 $O(\sqrt{\log L})$，上面支撑在 $[1,2L]$ 的例子证明该因子最优。与上一章空间导数阶的必要性结合，这显示空间与调制两种正则要求来源不同，不能用一种尺度分析混同。

## 习题

<div data-mb-exercise="ch111-ex01">

证明用可求和 Schwartz 近似构造的临界初值点态代表在同一全测集上对所有时间连续，并证明其与另一套近似所得连续时间代表一致。

</div>
<div data-mb-exercise="ch111-ex02">

给出波包归一化、$H^s$ 的精确数量阶和相位 Taylor 展开的全式；说明为什么时间选择可消掉一阶项。

</div>
<div data-mb-exercise="ch111-ex03">

用波包证明在 $[-2,-1]$、$0<t<\delta$ 内，$s<1/4$ 时不存在任意固定 $p\in[1,\infty]$ 的统一强极大估计；对 $p\le4$ 说明临界阶足够。

</div>
<div data-mb-exercise="ch111-ex04">

证明 $X^{1/4,b}$ 到 $L_x^4L_t^\infty$ 的转移界，补足时间连续代表的稠密性论证。

</div>
<div data-mb-exercise="ch111-ex05">

构造 $b=1/2$ 的时间调制反例，证明有限调制带的 $\sqrt{\log L}$ 损失在数量级上最优。

</div>

[本章习题解答](SOLUTIONS.md#第一百一十一章)
