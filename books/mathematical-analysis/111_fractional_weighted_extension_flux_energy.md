# 第一百一十一章 分数 Laplace 的加权局部延拓、边界通量与能量恒等式

上一章为分数 Laplace 算子建立空间非局部积分及普通热半群积分两种等价表达。还有一种重要的做法是增加一个正的法向变量，在高一维半空间中求解一个带权的局部椭圆方程，原来的分数算子便成为这个延拓沿边界的加权通量。本章直接由热半群构造延拓核，推导其 Fourier 法向微分方程、边界通量的精确常数以及全半空间加权能量公式，而不预先借助特殊函数方程或未证明的边界正则性。

## 111.1 热延拓及正概率核

固定 $0<s<1$，$u$ 为 $\mathbb R^d$ 上 Schwartz 函数，$y>0$ 为法向变量。用上章的普通热半群 $P_t$ 定义
$$
U(x,y)=\frac{y^{2s}}{4^s\Gamma(s)}
\int_0^\infty e^{-y^2/(4t)}P_tu(x)\frac{dt}{t^{1+s}}.
$$
令 $r=y^2/(4t)$，这等于
$$
U(x,y)=\frac1{\Gamma(s)}\int_0^\infty e^{-r}r^{s-1}P_{y^2/(4r)}u(x)dr .
$$
这里权重 $\Gamma(s)^{-1}e^{-r}r^{s-1}dr$ 是概率，故积分在 $L^2$ 中存在，$\|U(\cdot,y)\|_2\le\|u\|_2$。由于普通热半群强连续（由 Fourier 支配收敛），对固定 $r>0$，$P_{y^2/(4r)}u\to u$ 于 $L^2$ 当 $y\downarrow0$；再用统一界 $2\|u\|_2$ 与概率积分支配，便有 $U(\cdot,y)\to u$ 于 $L^2$。

将 Gaussian 写入原始积分，交换空间与时间积分（先对绝对值使用热核正性及 $u$ 有界、积分权质量一），置 $r=(y^2+|z|^2)/(4t)$ 计算时间积分，
$$
\boxed{U(x,y)=\int_{\mathbb R^d}P_y^{(s)}(z)u(x-z)dz,\quad
P_y^{(s)}(z)=\frac{\Gamma(d/2+s)}{\pi^{d/2}\Gamma(s)}
\frac{y^{2s}}{(y^2+|z|^2)^{d/2+s}}.}
$$
由原热表示及 Tonelli，$P_y^{(s)}$ 非负且全空间积分一。特别对有界实初值，延拓不超出其上下界。该核在 $y>0$ 处光滑，且形状表明它代替通常指数衰减 Gaussian 的是带有幂次尾的跨边界传播核。

## 111.2 法向 Fourier 方程

对切向 $x$ Fourier 变换，定义 $a=y|\xi|$ 和函数
$$
\phi_s(a)=\frac1{\Gamma(s)}\int_0^\infty r^{s-1}e^{-r-a^2/(4r)}dr,\qquad
\widehat U(\xi,y)=\phi_s(y|\xi|)\widehat u(\xi).
$$
显然 $0<\phi_s(a)\le1$，且 $\phi_s(0)=1$；支配收敛给连续到零。当 $a>0$，可在积分内求导，因为两端指数因子充分衰减，且对 $a$ 的任意正紧区间统一控制。计算
$$
\phi_s'(a)=-\frac{a}{2\Gamma(s)}\int r^{s-2}e^{-r-a^2/(4r)}dr,\quad
\phi_s''(a)=-\frac1{2\Gamma(s)}\int r^{s-2}e^{-r-a^2/(4r)}dr+
\frac{a^2}{4\Gamma(s)}\int r^{s-3}e^{-r-a^2/(4r)}dr .
$$
另一方面 $r^{s-1}e^{-r-a^2/(4r)}$ 在两端均趋零，故积分其导数得到
$$
\int\left((s-1)r^{s-2}-r^{s-1}+\frac{a^2}{4}r^{s-3}\right)e^{-r-a^2/(4r)}dr=0.
$$
合并即
$$
\boxed{\phi_s''+\frac{1-2s}{a}\phi_s'-\phi_s=0\quad(a>0).}
$$
将 $a=y|\xi|$ 代入，得到 $\partial_{yy}\widehat U+(1-2s)y^{-1}\partial_y\widehat U-|\xi|^2\widehat U=0$，即
$$
\boxed{\operatorname{div}_{x,y}(y^{1-2s}\nabla_{x,y}U)=0\qquad(y>0).}
$$
在 Fourier 零频 $\phi_s(0)$ 为常数，方程同样成立。从热表示可见对任意 $y$ 的正紧区间，切向有限阶导数均可移至 $u$，而法向导数可移至原始热表示的 $y^{2s}e^{-y^2/(4t)}$：其小 $t$ 尾因正 $y$ 指数衰减，大 $t$ 尾由 $t^{-1-s}$ 乘有界系数控制，故方程可在经典意义理解。仅在边界 $y=0$ 权 $y^{1-2s}$ 可能为零或无穷，不能把它当成普通无权椭圆方程。

## 111.3 精确边界通量常数

从 $\phi_s'$ 可计算
$$
-a^{1-2s}\phi_s'(a)
=\frac{a^{2-2s}}{2\Gamma(s)}\int_0^\infty r^{s-2}e^{-r-a^2/(4r)}dr .
$$
令 $v=a^2/(4r)$ 后变成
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
因此 $y\downarrow0$ 时，借助 $\widehat u$ 的 Schwartz 衰减和统一上界 $d_s$，在 Fourier $L^2$ 中支配收敛，得到
$$
\boxed{-\lim_{y\downarrow0} y^{1-2s}\partial_y U(\cdot,y)=d_s(-\Delta)^s u
\quad\text{于 }L^2(\mathbb R^d).}
$$
外法向在半空间下边界方向为 $-y$，所以负号和上一章非负分数 Laplace 的规范相容。这里的边界通量不是先假设存在普通法向导数，而是显式证明带权导数的极限。

## 111.4 局部加权能量与原分数能量

法向 ODE 写为 $(a^{1-2s}\phi_s')'=a^{1-2s}\phi_s$。乘 $\phi_s$ 并整理，
$$
(a^{1-2s}\phi_s\phi_s')'=a^{1-2s}((\phi_s')^2+\phi_s^2).
$$
零端边界值由前节及 $\phi_s(0)=1$ 为 $-d_s$。无穷端为零：对 $a\ge1$，$r+a^2/(4r)\ge a$，将指数的一半用来产生 $e^{-a/2}$，余下 $e^{-r/2-a^2/(8r)}\le e^{-r/2-1/(8r)}$ 同时保证积分两端可积。故 $\phi_s(a)=O(e^{-a/2})$、$\phi_s'(a)=O(ae^{-a/2})$，所需边界项趋零。因此积分该微分恒等式给
$$
\int_0^\infty a^{1-2s}((\phi_s')^2+\phi_s^2)da=d_s.
$$
用 Plancherel 对切向变量积分，再 Tonelli 于非负能量，在每个 $\xi\ne0$ 的法向积分置 $a=y|\xi|$，得
$$
\begin{aligned}
\int_0^\infty\int_{\mathbb R^d} y^{1-2s}|\nabla U(x,y)|^2dx\,dy
&=\int |\widehat u(\xi)|^2|\xi|^{2s}d\xi
\int_0^\infty a^{1-2s}((\phi_s')^2+\phi_s^2)da\\
&=d_s\int |\xi|^{2s}|\widehat u|^2d\xi
=\frac{d_s}{C_{d,s}}[u]_{s,2}^2 .
\end{aligned}
$$
零频为零测点，无需额外定义换元。这样半空间的局部加权 Dirichlet 能量与边界非局部 Gagliardo 能量精确连接。取 $s=1/2$，权重为一，$\phi_{1/2}$ 方程退化为 $\phi''-\phi=0$，由零值一及无穷衰减得到 $\phi=e^{-a}$；$d_{1/2}=1$，延拓成为普通 Poisson 半群，通量是 $(-\Delta)^{1/2}$。这与第109章的无权全空间迹最小延拓形式相近，但本章是半空间的齐次能量，边界频率为 $|\xi|$ 而非 $\sqrt{1+|\xi|^2}$，且没有上下两半空间共同贡献的因子二。

## 习题

<div data-mb-exercise="ch111-ex01">

从热延拓积分推导明确 Poisson 型核，证明其质量一与边界 $L^2$ 收敛。

</div>
<div data-mb-exercise="ch111-ex02">

推导 Fourier 法向函数的二阶 ODE，并说明它如何给局部带权椭圆方程。

</div>
<div data-mb-exercise="ch111-ex03">

通过变量代换证明边界通量的精确常数 $d_s$ 及 $L^2$ 收敛。

</div>
<div data-mb-exercise="ch111-ex04">

由法向 ODE 积分得到能量常数，明确无穷端边界项为何趋零，再推出半空间能量恒等式。

</div>
<div data-mb-exercise="ch111-ex05">

在 $s=1/2$ 时求 $\phi_{1/2}$、$d_{1/2}$ 和 $d=1$ 的 Poisson 核，并辨认齐次边界算子。

</div>

[本章习题解答](SOLUTIONS.md#第一百一十一章)
