# 第二百二十章　树墙的仿射余循环、群 Fourier 导子与闭能量形式

上一章通过树墙距离构造了花环积群的完全正紧逼近半群。本章从这个距离中提取其微分结构。首先证明任何左不变的 Hilbert 平方距离都能产生与群乘法相容的仿射等距作用，距离嵌入所给出的位移满足一个精确余循环恒等式。利用该恒等式，我们在群 von Neumann 代数的一个 Hilbert 双模上构造导子，并直接验证乘积法则。再通过 Fourier 系数的对角分解，确定导子的闭包、定义域、闭能量形式和生成算子的精确加权平方可和条件。这将前面的完全正逼近与非交换 Dirichlet 形式的具体模型连接起来。

## 220.1　由不变平方距离得到余循环

令 $W=(\mathbb Z/2\mathbb Z)\wr F_2$，沿用第 219 章的距离 $d$、长度 $\ell(g)=d(1_W,g)$ 及实 Hilbert 向量族 $(z_g)$，其中 $z_{1_W}=0$，并有 $\|z_g-z_h\|^2=d(g,h)$。令 $H_{\mathbb R}$ 为全部 $z_g$ 的闭实线性张成。

**命题 220.1（不变距离的线性部分）。** 对每个 $s\in W$，存在唯一正交算子 $\pi(s)$ 于 $H_{\mathbb R}$，满足
$$
\pi(s)z_g=z_{sg}-z_s \qquad(g\in W).
\tag{220.1}
$$
这些算子组成群表示。

**证明。** 固定 $s$，位移向量 $z_{sg}-z_s$ 的平方范数为 $d(sg,s)=d(g,1_W)=\|z_g\|^2$。两位移向量的差的平方范数为 $d(sg,sh)=d(g,h)=\|z_g-z_h\|^2$。实内积由这三项平方范数极化决定，所以对任意 $g,h$，
$$
\langle z_{sg}-z_s,z_{sh}-z_s\rangle
=\langle z_g,z_h\rangle.
$$
因此将前者规定为后者各张成向量的像，保持任意有限实线性组合的平方范数；若一个组合在原空间为零，像组合范数亦为零，故规定与表达方式无关。它在稠密线性张成上给等距线性映射，唯一连续延拓到整个 $H_{\mathbb R}$。

对任意 $s,t,g$，
$$
\pi(s)\pi(t)z_g=\pi(s)(z_{tg}-z_t)
=z_{stg}-z_{st}=\pi(st)z_g,
$$
所以在稠密张成上，继而在全空间上，$\pi(s)\pi(t)=\pi(st)$。此外 $\pi(1_W)=I$，故 $\pi(s^{-1})$ 为 $\pi(s)$ 的双侧逆。所得等距映射满射，因此为正交算子。证毕。

**推论 220.2（余循环与仿射作用）。** 定义 $b(g)=z_g$，则
$$
b(gh)=b(g)+\pi(g)b(h),\qquad
b(g^{-1})=-\pi(g^{-1})b(g),\qquad
\|b(g)\|^2=\ell(g).
\tag{220.2}
$$
仿射映射 $\alpha_g(v)=\pi(g)v+b(g)$ 构成等距群作用。

**证明。** 第一式即 (220.1) 的移项；令 $h=g^{-1}$ 且 $b(1_W)=0$ 得第二式。第三式来自距离实现。因 $\pi(g)$ 正交，每个仿射映射等距，而第一式使 $\alpha_g\alpha_h=\alpha_{gh}$，且逆存在，得到群作用。证毕。

称第一式为群表示 $\pi$ 的一个一阶余循环（1-cocycle）。这里位移平方恰是上一章的距离长度，并且长度球有限，故该仿射作用的单位点轨道具有适当性。

## 220.2　由余循环构造群代数 Hilbert 双模

将 $H_{\mathbb R}$ 复化为复 Hilbert 空间 $H$，正交表示复线性延拓为酉表示（仍记为 $\pi$）。设 $N=L(W)$，其迹平方空间识别为 $\ell^2(W)$。取 Hilbert 空间 $\mathcal K=H\otimes\ell^2(W)$，为群酉元定义左右作用
$$
\lambda_g\cdot(\eta\otimes\delta_h)=\pi(g)\eta\otimes\delta_{gh},\qquad
(\eta\otimes\delta_h)\cdot\lambda_k=\eta\otimes\delta_{hk}.
\tag{220.3}
$$

**命题 220.3（左右作用延拓至正规双模）。** 式 (220.3) 给相互交换的正规左、右 $N$ 作用，从而 $\mathcal K$ 是 $N$ 的 Hilbert 双模（右作用等价于从 $N^{\mathrm{op}}$ 出发的表示）。

**证明。** 在群酉元上左乘的乘法关系由 $\pi$ 表示律和群乘法成立；按右作用次序有 $(\xi\cdot\lambda_j)\cdot\lambda_k=\xi\cdot\lambda_{jk}$，也由群乘法直接得，且每个生成作用为酉。对任意单张量 $\eta\otimes\delta_h$，先左乘再右乘与反序的结果均为 $\pi(g)\eta\otimes\delta_{ghk}$，所以二者交换。

为证明左作用不仅定义于群代数的代数部分，定义酉算子
$$
Q(\eta\otimes\delta_h)=\pi(h)^{-1}\eta\otimes\delta_h.
$$
这是按群坐标施加酉算子的直和，故为酉。对基坐标计算，
$$
Q(\pi(g)\otimes\lambda_g)Q^*(\eta\otimes\delta_h)
=\eta\otimes\delta_{gh}.
$$
因而左作用是 $1_H\otimes\lambda_g$ 的酉共轭，延拓为 $N$ 的正规星表示。右作用是标准右正规作用在第二张量因子上的放大，等价于 $N^{\mathrm{op}}$ 的正规表示：例如复线性对合转置可通过反酉映射 $J\delta_h=\delta_{h^{-1}}$（坐标系数取共轭）实现右乘 $x$ 为 $Jx^*J$。取各自的弱闭生成，原有交换关系由位于闭交换子代数中得到保持。故为正规 Hilbert 双模。证毕。

## 220.3　群 Fourier 导子的乘积法则

在群多项式代数 $\mathbb C[W]$（有限群酉元线性组合）上定义线性算子
$$
\partial_0(\lambda_g)=b(g)\otimes\delta_g,\qquad
\partial_0\left(\sum_g c_g\lambda_g\right)=\sum_g c_g b(g)\otimes\delta_g .
\tag{220.4}
$$

**定理 220.4（双模导子公式）。** 对任意群多项式 $x,y$，
$$
\partial_0(xy)=x\cdot\partial_0(y)+\partial_0(x)\cdot y.
\tag{220.5}
$$
并且 $\partial_0(1)=0$。

**证明。** 对单个群酉元，利用 (220.3) 计算
$$
\begin{aligned}
\lambda_g\cdot\partial_0(\lambda_h)
+\partial_0(\lambda_g)\cdot\lambda_h
&=\pi(g)b(h)\otimes\delta_{gh}+b(g)\otimes\delta_{gh}\\
&=b(gh)\otimes\delta_{gh}\\
&=\partial_0(\lambda_g\lambda_h),
\end{aligned}
$$
第二步正是余循环式 (220.2)。两边对 $x,y$ 都双线性，故推广到有限和。$b(1_W)=0$ 给最后一式。证毕。

**命题 220.5（反向群字的导子关系）。** 定义 $\mathcal K$ 上的反线性等距对合
$$
\mathcal J(\eta\otimes\delta_g)=\pi(g^{-1})\overline{\eta}\otimes\delta_{g^{-1}},
\tag{220.6}
$$
其中共轭取自 $H_{\mathbb R}$ 的复化。对任意群多项式 $x$，
$$
\partial_0(x^*)=-\mathcal J\partial_0(x).
\tag{220.7}
$$

**证明。** 群指标的反向为双射，$\pi(g^{-1})$ 为酉且与复化共轭交换，所以 (220.6) 按定义为反线性等距。对单张量应用两次得到 $\pi(g)\pi(g^{-1})\eta\otimes\delta_g=\eta\otimes\delta_g$，故为对合。对群酉元，由 (220.2)，
$$
\partial_0(\lambda_{g^{-1}})
=b(g^{-1})\otimes\delta_{g^{-1}}
=-\pi(g^{-1})b(g)\otimes\delta_{g^{-1}},
$$
而 $b(g)$ 为实向量，这正等于 $-\mathcal J\partial_0(\lambda_g)$。对有限复线性组合，取伴随和 $\mathcal J$ 都是反线性的，所以得到 (220.7)。证毕。

## 220.4　闭包、能量及生成算子

对 $\xi\in L^2(N,\tau)$，写其 Fourier 系数为 $(c_g)_{g\in W}\in\ell^2(W)$。定义
$$
\operatorname{Dom}(\partial)=
\left\{\xi:\sum_g \ell(g)|c_g|^2<\infty\right\},
\qquad
\partial\xi=\sum_g c_g b(g)\otimes\delta_g .
\tag{220.8}
$$
求和在 $\mathcal K$ 中收敛，因不同群坐标正交、$\|b(g)\|^2=\ell(g)$。

**定理 220.6（导子的闭性及生成算子）。** (220.8) 为稠密定义的闭算子，是 $\partial_0$ 的闭包。设 $L=\partial^*\partial$，则
$$
\operatorname{Dom}(L)=
\left\{\xi:\sum_g\ell(g)^2|c_g|^2<\infty\right\},
\qquad
(L\xi)_g=\ell(g)c_g .
\tag{220.9}
$$
闭二次能量形式及其定义域为
$$
\mathcal E(\xi)=\|\partial\xi\|_{\mathcal K}^2
=\sum_g\ell(g)|c_g|^2,\qquad
\operatorname{Dom}(\mathcal E)=\operatorname{Dom}(\partial).
\tag{220.10}
$$

**证明。** 首先有限群多项式位于定义域且稠密。若 $\xi_n\to\xi$ 在 $L^2$，且 $\partial\xi_n\to\eta$ 在 $\mathcal K$，则对每个 $g$，$c_g^{(n)}\to c_g$；而 $\partial\xi_n$ 的第 $g$ 个 Hilbert 向量坐标趋于 $\eta_g$。所以 $\eta_g=c_g b(g)$。由 $\eta\in\mathcal K$，其坐标范数平方和有限，即 $\sum_g\ell(g)|c_g|^2<\infty$，且 $\eta=\partial\xi$。这证明闭性。有限 Fourier 截断在 $L^2$ 范数及导子范数中同时逼近定义域中的任意元素（相应两个可和尾部趋零）。因此有限群多项式为图范数核，$\partial$ 正是 $\partial_0$ 的闭包。

用内积在第二变量线性的约定，对任意 $\zeta=(\zeta_g)_g\in\mathcal K$，在有限多项式上
$$
\langle\partial\xi,\zeta\rangle_{\mathcal K}
=\sum_g\overline{c_g}\langle b(g),\zeta_g\rangle_H .
$$
故 $\zeta$ 属于 $\partial^*$ 的定义域，当且仅当标量族 $(\langle b(g),\zeta_g\rangle)_g$ 平方可和，其值就是该族。充分性由任意定义域元素的有限截断推广，必要性由有限多项式测试及 Riesz 表示得到。对 $\zeta=\partial\xi$，有标量族 $\ell(g)c_g$。因此 $\partial^*\partial$ 的定义域除 (220.8) 外还要求后一族平方可和；因 $\ell\ge0$，$\ell\le1+\ell^2$，后一条件加上 $\xi\in L^2$ 已蕴含 (220.8)，所以得到精确的 (220.9)。最后直接计算导子范数给 (220.10)；其图范数平方为 $\|\xi\|_2^2+\mathcal E(\xi)$，由闭性该空间完备，所以能量形式闭。证毕。

生成算子 $L$ 为正自伴对角算子，其平方根的 Fourier 乘数为 $\sqrt{\ell(g)}$。因而 (220.10) 也可写成 $\|L^{1/2}\xi\|_2^2$，而不要求 $\xi$ 已属于 $L$ 自身的定义域。下一章将把此能量与 Markov 紧逼近半群的短时间变化和变分收缩律对应起来。

## 习题

[查看本章题解](SOLUTIONS.md#第二百二十章)

<div data-mb-exercise="ch220-ex01">

**练习 220.1（余循环取逆）。** 利用 (220.2) 证明 $\|b(g^{-1})\|=\|b(g)\|$，并说明 $b(gh)$ 与 $b(g)$ 的差的范数等于 $\|b(h)\|$。

</div>

<div data-mb-exercise="ch220-ex02">

**练习 220.2（单灯翻转的导子）。** 令 $s=(\{e\},e)\in W$。已知 $\ell(s)=1$ 且 $s^2=1_W$，求 $\pi(s)b(s)$，核对导子乘积法则应用于 $\lambda_s^2$ 两项相消。

</div>

<div data-mb-exercise="ch220-ex03">

**练习 220.3（群 Fourier 能量）。** 取 $p=(\varnothing,a)$、$q=(\{a\},e)$，令 $x=2\,1+\lambda_p+3\lambda_q$。由 (219.2) 求 $\ell(p),\ell(q)$，再计算 $\mathcal E(x)$ 及 $\|Lx\|_2^2$。

</div>

<div data-mb-exercise="ch220-ex04">

**练习 220.4（两种定义域的区别）。** 取 $g_n=(\varnothing,a^n)$（$n\ge1$）。令 Fourier 系数在 $g_n$ 上为 $c_{g_n}=n^{-3/2}$，其余为零。证明对应的 $\xi$ 属于 $\operatorname{Dom}(\partial)$，却不属于 $\operatorname{Dom}(L)$。

</div>

<div data-mb-exercise="ch220-ex05">

**练习 220.5（有限截断的图范数）。** 对已有 $\xi\in\operatorname{Dom}(\partial)$，令 $\xi_N$ 为仅保留 $\ell(g)\le N$ 的 Fourier 截断。证明 $\xi_N$ 是群多项式且 $\|\xi-\xi_N\|_2^2+\|\partial(\xi-\xi_N)\|^2\to0$。

</div>
