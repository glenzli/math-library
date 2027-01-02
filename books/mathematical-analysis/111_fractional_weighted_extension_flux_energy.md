# 第一百一十一章　分数 Laplace 算子的加权半空间延拓

本章通过增加法向变量，将边界上的分数 Laplace 算子表示为半空间中加权椭圆方程的边界通量。利用热半群显式构造延拓核，推导切向 Fourier 变换后的法向常微分方程，并计算带权边界通量和半空间 Dirichlet 能量的精确常数。

## 111.1　热延拓与 Poisson 型概率核

固定 $d\ge1$、$0<s<1$，$u$ 为 $\mathbb R^d$ 上 Schwartz 函数，$y>0$ 为法向变量。用上章的普通热半群 $P_t$ 定义
$$
U(x,y)=\frac{y^{2s}}{4^s\Gamma(s)}
\int_0^\infty e^{-y^2/(4t)}P_tu(x)\frac{dt}{t^{1+s}}.
$$
令 $r=y^2/(4t)$，这等于
$$
U(x,y)=\frac1{\Gamma(s)}\int_0^\infty e^{-r}r^{s-1}P_{y^2/(4r)}u(x)dr .
$$
这里$\Gamma(s)^{-1}e^{-r}r^{s-1}dr$ 为概率测度，故积分在 $L^2$ 中存在，$\|U(\cdot,y)\|_2\le\|u\|_2$。由普通热半群的强连续性（可由 Fourier 变换与支配收敛定理得到），对固定 $r>0$，$P_{y^2/(4r)}u\to u$ 于 $L^2$ 当 $y\downarrow0$；再以差范数的一致上界 $2\|u\|_2$ 为支配，对概率积分应用支配收敛定理，得 $U(\cdot,y)\to u$ 于 $L^2$。

将高斯热核代入原积分，交换空间与时间积分（先对绝对值使用热核正性及 $u$ 有界、时间权的积分为一），置 $r=(y^2+|z|^2)/(4t)$ 计算时间积分，
$$
\boxed{U(x,y)=\int_{\mathbb R^d}P_y^{(s)}(z)u(x-z)dz,\quad
P_y^{(s)}(z)=\frac{\Gamma(d/2+s)}{\pi^{d/2}\Gamma(s)}
\frac{y^{2s}}{(y^2+|z|^2)^{d/2+s}}.}
$$
由原热表示及 Tonelli，$P_y^{(s)}$ 非负且全空间积分一。因此有界实值初始函数的上下界在延拓中保持。该核在 $y>0$ 时光滑；关于空间变量 $z$ 具有幂次衰减，而不同于高斯热核的指数衰减。

## 111.2　切向 Fourier 变换与法向方程

对切向 $x$ Fourier 变换，定义 $a=y|\xi|$ 和函数
$$
\phi_s(a)=\frac1{\Gamma(s)}\int_0^\infty r^{s-1}e^{-r-a^2/(4r)}dr,\qquad
\widehat U(\xi,y)=\phi_s(y|\xi|)\widehat u(\xi).
$$
显然 $0<\phi_s(a)\le1$，且 $\phi_s(0)=1$；由支配收敛定理知该函数在 $a=0$ 连续。当 $a>0$，可在积分内求导，因为两端指数因子充分衰减，且在 $a$ 的任意正紧区间上一致控制。计算
$$
\phi_s'(a)=-\frac{a}{2\Gamma(s)}\int r^{s-2}e^{-r-a^2/(4r)}dr,\quad
\phi_s''(a)=-\frac1{2\Gamma(s)}\int r^{s-2}e^{-r-a^2/(4r)}dr+
\frac{a^2}{4\Gamma(s)}\int r^{s-3}e^{-r-a^2/(4r)}dr .
$$
另一方面 $r^{s-1}e^{-r-a^2/(4r)}$ 在两端均趋零，故积分其导数得到
$$
\int\left((s-1)r^{s-2}-r^{s-1}+\frac{a^2}{4}r^{s-3}\right)e^{-r-a^2/(4r)}dr=0.
$$
合并上式，得到
$$
\boxed{\phi_s''+\frac{1-2s}{a}\phi_s'-\phi_s=0\quad(a>0).}
$$
将 $a=y|\xi|$ 代入，得到 $\partial_{yy}\widehat U+(1-2s)y^{-1}\partial_y\widehat U-|\xi|^2\widehat U=0$，即
$$
\boxed{\operatorname{div}_{x,y}(y^{1-2s}\nabla_{x,y}U)=0\qquad(y>0).}
$$
在 Fourier 零频 $\widehat U(0,y)=\widehat u(0)$ 对 $y$ 恒定，故原变换方程同样成立，不需要在 $a=0$ 处计算含 $a^{-1}$ 的 ODE。由热延拓公式可知，在任意 $y$ 的正紧区间上，切向有限阶导数均可移至 $u$，而法向导数可移至原始热表示的 $y^{2s}e^{-y^2/(4t)}$：当 $t\downarrow0$ 时，由正 $y$ 保证指数衰减；当 $t\to\infty$ 时，由 $t^{-1-s}$ 乘有界系数控制，因此方程在经典意义下成立。仅在边界 $y=0$ 权 $y^{1-2s}$ 可能为零或无穷，须保留方程的加权结构。

## 111.3　带权边界通量及归一化常数

由 $\phi_s'$ 可计算
$$
-a^{1-2s}\phi_s'(a)
=\frac{a^{2-2s}}{2\Gamma(s)}\int_0^\infty r^{s-2}e^{-r-a^2/(4r)}dr .
$$
令 $v=a^2/(4r)$ 换元后得到
$$
-a^{1-2s}\phi_s'(a)
=\frac{2^{1-2s}}{\Gamma(s)}
\int_0^\infty v^{-s}e^{-v-a^2/(4v)}dv.
$$
因 $0<s<1$，$v^{-s}e^{-v}$ 可积。支配收敛给
$$
\lim_{a\downarrow0}[-a^{1-2s}\phi_s'(a)]=
d_s:=2^{1-2s}\frac{\Gamma(1-s)}{\Gamma(s)}>0,
$$
且括号内函数对所有 $a>0$ 介于零与 $d_s$ 之间。切向 Fourier 上
$$
-y^{1-2s}\partial_y\widehat U(\xi,y)=
|\xi|^{2s}\big[-a^{1-2s}\phi_s'(a)\big]\widehat u(\xi),\qquad a=y|\xi|.
$$
上述通量乘子公式用于 $\xi\ne0$；当 $\xi=0$ 时，法向导数为零，乘子取零。因此 $y\downarrow0$ 时，借助 $\widehat u$ 的 Schwartz 衰减和统一上界 $d_s$，在 Fourier 频域应用 $L^2$ 支配收敛，得到
$$
\boxed{-\lim_{y\downarrow0} y^{1-2s}\partial_y U(\cdot,y)=d_s(-\Delta)^s u
\quad\text{于 }L^2(\mathbb R^d).}
$$
半空间下边界的外法向为法向坐标的负方向，所以负号和上一章非负分数 Laplace 的规范相容。边界通量由带权法向导数的极限定义，不要求通常的法向导数在边界存在。

## 111.4　半空间加权能量恒等式

法向 ODE 写为 $(a^{1-2s}\phi_s')'=a^{1-2s}\phi_s$。乘 $\phi_s$ 并整理，
$$
(a^{1-2s}\phi_s\phi_s')'=a^{1-2s}((\phi_s')^2+\phi_s^2).
$$
零端极限由前节及 $\phi_s(0)=1$ 为 $-d_s$。无穷远处的极限为零：对 $a\ge1$，$r+a^2/(4r)\ge a$，将指数的一半用来提取 $e^{-a/2}$，余下 $e^{-r/2-a^2/(8r)}\le e^{-r/2-1/(8r)}$ 保证其余加权积分在两端均收敛。故 $\phi_s(a)=O(e^{-a/2})$、$\phi_s'(a)=O(ae^{-a/2})$，所需边界项趋零。因此积分该微分恒等式给
$$
\int_0^\infty a^{1-2s}((\phi_s')^2+\phi_s^2)da=d_s.
$$
用 Plancherel 对切向变量积分，再对非负能量应用 Tonelli 定理，在每个 $\xi\ne0$ 的法向积分置 $a=y|\xi|$，得
$$
\begin{aligned}
\int_0^\infty\int_{\mathbb R^d} y^{1-2s}|\nabla U(x,y)|^2dx\,dy
&=\int |\widehat u(\xi)|^2|\xi|^{2s}d\xi
\int_0^\infty a^{1-2s}((\phi_s')^2+\phi_s^2)da\\
&=d_s\int |\xi|^{2s}|\widehat u|^2d\xi
=\frac{d_s}{C_{d,s}}[u]_{s,2}^2 .
\end{aligned}
$$
零频为零测点，不影响积分。这样半空间的局部加权 Dirichlet 能量与边界非局部 Gagliardo 能量建立精确等式。取 $s=1/2$，权为一，$\phi_{1/2}$ 方程退化为 $\phi''-\phi=0$，由原点处的值为一及无穷远处的衰减得到 $\phi=e^{-a}$；$d_{1/2}=1$，延拓成为普通 Poisson 半群，通量是 $(-\Delta)^{1/2}$。注意第109章取 $s=1$ 的全空间非齐次 $H^1$ 最小延拓，而这里取分数阶数 $s=1/2$ 的半空间齐次 Dirichlet 能量；二者均有指数形式，但法向衰减率分别为 $\sqrt{1+|\xi|^2}$ 与 $|\xi|$，能量亦分别按两个半空间和一个半空间计算。因此不能把非齐次的边界能量或因子二直接移入本章的齐次通量公式。

![非齐次全空间与齐次半空间的法向频率延拓因子](figures/111_full_halfspace_modal_decay.svg)

图中取切向频率模 $k=|\xi|=0,1,2$，比较第109.3节全空间非齐次最小延拓的乘子 $e^{-\sqrt{1+k^2}|y|}$ 与本节半阶 Poisson 延拓的乘子 $e^{-ky}$（$y\ge0$）。左图的零频乘子也衰减，右图的零频乘子恒为一；这仅是频率乘子的比较，并非把常量函数作为全空间 $L^2$ 函数。左图两侧的非齐次能量与右图单侧的齐次能量不使用同一个范数。

## 111.5　习题

<div data-mb-exercise="ch111-ex01">

**习题 111.1（热延拓核及边界收敛）。** 从热延拓积分求出 Poisson 型核，证明其质量一与边界 $L^2$ 收敛。

</div>
<div data-mb-exercise="ch111-ex02">

**习题 111.2（法向常微分方程）。** 推导 Fourier 法向函数的二阶 ODE，并说明它如何给局部带权椭圆方程。

</div>
<div data-mb-exercise="ch111-ex03">

**习题 111.3（边界通量及其极限）。** 通过变量代换证明边界通量的精确常数 $d_s$ 及 $L^2$ 收敛。

</div>
<div data-mb-exercise="ch111-ex04">

**习题 111.4（加权能量恒等式）。** 由法向 ODE 积分得到能量常数，明确无穷端边界项为何趋零，再推出半空间能量恒等式。

</div>
<div data-mb-exercise="ch111-ex05">

**习题 111.5（半阶 Poisson 延拓）。** 在 $s=1/2$ 时求 $\phi_{1/2}$、$d_{1/2}$ 和 $d=1$ 的 Poisson 核，并确定齐次边界算子。

</div>

[本章习题解答](SOLUTIONS.md#第一百一十一章)
