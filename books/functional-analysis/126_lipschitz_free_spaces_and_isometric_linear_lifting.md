# 第一百二十六章 Lipschitz 自由空间、线性化泛性质及等距提升

上一章将定义域可分的局部 Lipschitz 截面线性化。本章进一步构造由度量空间本身决定的 Banach 空间，使得定义在原度量空间上且将基点映为零的 Lipschitz 映射均可唯一线性化。这个 Lipschitz 自由空间可用于研究非线性提升与线性提升的关系，并在实直线的情形给出与 $L^1$ 空间相对应的具体模型。

## 126.1 Lipschitz 自由空间的构造

设 $(M,d,o)$ 为带指定基点 $o$ 的度量空间。记

$$
\operatorname{Lip}_0(M)=\{f:M\to\mathbb R:f(o)=0,\ \|f\|_{\rm Lip}<\infty\},\qquad
\|f\|_{\rm Lip}=\sup_{x\ne y}\frac{|f(x)-f(y)|}{d(x,y)} .
$$

若 $M=\{o\}$，约定 Lipschitz 常数为零，则 $\operatorname{Lip}_0(M)=\{0\}$，结论直接成立。以下设 $M$ 至少有两点。由三角不等式及函数在基点取零值，所定义表达式为范数（范数为零时函数常值而在基点为零）。若 $(f_n)$ 是 Lipschitz 范数的 Cauchy 序列，则 $|f_n(x)-f_m(x)|\le\|f_n-f_m\|_{\rm Lip}d(x,o)$，故逐点存在极限 $f$ 且 $f(o)=0$。给定 $\varepsilon>0$，当 $n,m\ge N$ 时，对所有 $x,y$ 有 $|(f_n-f_m)(x)-(f_n-f_m)(y)|\le\varepsilon d(x,y)$。固定 $n\ge N$ 并令 $m\to\infty$，得 $\|f_n-f\|_{\rm Lip}\le\varepsilon$。又 $\|f\|_{\rm Lip}\le\|f_n\|_{\rm Lip}+\varepsilon<\infty$，故 $f$ 属于该空间且为范数极限。因此 $\operatorname{Lip}_0(M)$ 完备。

对 $x\in M$ 定义点评价 $\delta_x(f)=f(x)$，这是 $\operatorname{Lip}_0(M)^*$ 中的有界线性泛函。特别 $\delta_o=0$。设

$$
\mathcal F(M)=\overline{\operatorname{span}}\{\delta_x:x\in M\}
\subset\operatorname{Lip}_0(M)^*
$$

为闭线性张成，称为带基点度量空间的 Lipschitz 自由空间（也称 Arens–Eells 空间）。由对偶空间的完备性知该闭子空间亦完备。

**命题（典范等距嵌入）。** 映射 $\delta:M\to\mathcal F(M)$，$x\mapsto\delta_x$，保持距离且映基点为零。

**证明。** 对任意 $\|f\|_{\rm Lip}\le1$，有 $|\delta_x(f)-\delta_y(f)|\le d(x,y)$，故 $\|\delta_x-\delta_y\|\le d(x,y)$。反之，取 $f(z)=d(z,x)-d(o,x)$，该函数为在基点取零的 $1$-Lipschitz 函数，且 $|f(x)-f(y)|=d(x,y)$。故反向不等式成立。

嵌入一般不是线性的，即使 $M$ 本身有线性结构。这一嵌入保持原度量，下面在自由空间的有限点评价线性组合上构造线性化。

## 126.2 Lipschitz 映射的线性化泛性质

**定理（自由空间的线性化）。** 给定实 Banach 空间 $X$，任意满足 $g(o)=0$ 的 Lipschitz 映射 $g:M\to X$，存在唯一有界线性算子 $\widehat g:\mathcal F(M)\to X$，满足 $\widehat g\delta_x=g(x)$ 且 $\|\widehat g\|=\operatorname{Lip}(g)$。

首先对有限点评价线性组合拟定义 $\widehat g(\sum_{i=1}^n a_i\delta_{x_i})=\sum_{i=1}^na_i g(x_i)$，其中 $a_i$ 为实数。须验证定义与表示无关。对任意 $x^*\in X^*$，因 $g(o)=0$ 有 $(x^*\circ g)(o)=0$，且 $|x^*(g(x))-x^*(g(y))|\le\|x^*\|\operatorname{Lip}(g)d(x,y)$，故 $x^*\circ g\in\operatorname{Lip}_0(M)$，其 Lipschitz 范数不超过 $\|x^*\|\operatorname{Lip}(g)$。因此

$$
\left|x^*\left(\sum_i a_i g(x_i)\right)\right|
=\left|\left(\sum_i a_i\delta_{x_i}\right)(x^*\circ g)\right|
\le\left\|\sum_i a_i\delta_{x_i}\right\|\|x^*\|\operatorname{Lip}(g).
$$

由 Hahn–Banach 的范数刻画，在 $\|x^*\|\le1$ 上取上确界得

$$
\left\|\sum_i a_i g(x_i)\right\|\le
\operatorname{Lip}(g)\left\|\sum_i a_i\delta_{x_i}\right\|.
$$

若输入的点评价线性组合为零，由上述估计知相应输出必为零。若两个表示给出同一输入，取其差即知输出差为零，故定义无歧义；线性性由有限组合的公式得到。由估计知算子有界，范数至多 $\operatorname{Lip}(g)$。由有限点评价线性张成的稠密性及 $X$ 完备性，存在唯一有界线性延拓 $\widehat g$ 至 $\mathcal F(M)$，保持范数界。反之，对不同点 $x,y$，

$$
\|g(x)-g(y)\|=\|\widehat g(\delta_x-\delta_y)\|
\le\|\widehat g\|d(x,y).
$$

故 $\operatorname{Lip}(g)\le\|\widehat g\|$，故范数等式成立。

特别地，取 $X=\mathbb R$，得到 $\mathcal F(M)^*\cong\operatorname{Lip}_0(M)$ 的等距线性同构：把 $\Phi\in\mathcal F(M)^*$ 映到 $f(x)=\Phi(\delta_x)$，其满足 $f(o)=0$、$\operatorname{Lip}(f)\le\|\Phi\|$。反向每个 $f$ 的线性化 $\widehat f$ 是连续线性泛函，且 $\|\widehat f\|=\operatorname{Lip}(f)$。由唯一性，两映射互逆，且由各自定义均为线性。对单点空间两空间均为零。

## 126.3 Banach 空间的重心映射与可分等距提升

令 $M=Y$ 为实 Banach 空间，基点为零，度量由范数得到。若 $Y=\{0\}$，重心算子和其截面均为零映射。以下设 $Y\ne\{0\}$，恒等映射 $Y\to Y$ 的 Lipschitz 常数恰为一，故存在重心算子

$$
\beta_Y:\mathcal F(Y)\to Y,\qquad
\beta_Y(\delta_y)=y,\quad \|\beta_Y\|=1 .
$$

每个 $y$ 都有原像 $\delta_y$，其范数由等距性为 $\|y\|$，故重心算子满射。另一方面，若 $\beta_Yu=y$，由于 $\|\beta_Y\|=1$ 有 $\|u\|\ge\|y\|$。故 $\inf_{\beta_Yu=y}\|u\|=\|y\|$，且下确界由 $\delta_y$ 达到。换言之，$\beta_Y$ 诱导的 $\mathcal F(Y)/\ker\beta_Y$ 到 $Y$ 的线性同构等距。

**定理（可分 Banach 空间的自由空间等距线性提升）。** 对每个非零可分实 Banach 空间 $Y$，存在有界线性 $J:Y\to\mathcal F(Y)$ 满足 $\beta_Y J=I_Y$，且 $J$ 等距，并且 $J(Y)$ 是 $\mathcal F(Y)$ 中范数一互补子空间。

**证明。** $y\mapsto\delta_y$ 是重心算子的全局 $1$-Lipschitz 截面。由第125章的可分目标 Lipschitz 线性化定理得 $\beta_Y J=I_Y,\|J\|\le1$。又 $\|y\|=\|\beta_Y Jy\|\le\|Jy\|$，故 $J$ 等距。令 $P=J\beta_Y$，则 $P^2=J\beta_YJ\beta_Y=P$，值域为 $J(Y)$，且 $\|P\|\le1$。非零投影的范数不小于一，故等号成立。

这为原来的提升方法提供了一个独立视角：若实 Banach 空间间的有界线性满射 $T:X\to Y$ 有全局 Lipschitz 截面 $R$（可减去 $R(0)\in\ker T$ 使其在零点为零），则由泛性质得 $\widehat R:\mathcal F(Y)\to X$，并有 $T\widehat R=\beta_Y$（在稠密的点评价张成上验证）。对可分 $Y$，合成 $\widehat R J$ 遂成为原映射的线性右逆，范数不超过 $\operatorname{Lip}(R)$。局部截面情形则由上一章直接的立方平均已解决，无需擅自延拓局部 Lipschitz 映射至全空间。

## 126.4 实直线自由空间的 L¹ 模型

**命题（实直线自由空间的辨认）。** 以零为基点，$\mathcal F(\mathbb R)$ 与实 $L^1(\mathbb R)$ 等距同构。

**证明。** 定义对 $t\in\mathbb R$ 的有向区间函数

$$
g_t(x)=\begin{cases}
\mathbf1_{(0,t]}(x),&t\ge0,\\
-\mathbf1_{(t,0]}(x),&t<0.
\end{cases}
$$

对有限点评价线性组合 $u=\sum_i a_i\delta_{t_i}$，考虑 $h=\sum_i a_i g_{t_i}\in L^1$。若 $f\in\operatorname{Lip}_0(\mathbb R)$ 且 $\|f\|_{\rm Lip}\le1$，实变量 Lipschitz 函数在每个紧区间绝对连续，几乎处处导数满足 $|f'|\le1$，应用绝对连续函数的微积分基本定理

$$
u(f)=\sum_i a_i f(t_i)=\int_{\mathbb R}h(x)f'(x)dx.
$$

故 $\|u\|\le\|h\|_1$。反之，令 $f_0(t)=\int_0^t\operatorname{sgn}(h(x))dx$（负向端点使用有向积分），它是在零点取零值的 $1$-Lipschitz 函数，且 $u(f_0)=\int |h|=\|h\|_1$。于是

$$
\left\|\sum_i a_i\delta_{t_i}\right\|
=\left\|\sum_i a_i g_{t_i}\right\|_1 .
$$

由范数等式，当原点评价线性组合为零时右侧的 $L^1$ 等价类为零，故映射 $u\mapsto h$ 与表示无关，且线性等距。由完备性唯一延拓至 $\mathcal F(\mathbb R)$，值域闭。对任意实数 $a<b$，有 $\mathbf1_{(a,b]}=g_b-g_a$ 几乎处处（分别考虑 $0\le a<b$、$a<b\le0$、$a<0<b$ 即可逐项验证），故值域包含所有有界区间指标函数的有限线性组合。此类阶梯函数在 Lebesgue $L^1(\mathbb R)$ 中稠密（可由有限测度可测集的区间并近似及简单函数逼近得到）。因此值域为整个 $L^1(\mathbb R)$，所构造映射为等距同构。

该模型还给出实轴上的累计质量公式。设 $\lambda=\sum_i a_i\delta_{t_i}^{\rm Dirac}$ 为有限支撑有符号测度，$\sum_i a_i=0$；这里 Dirac 质量与自由空间中的点评价不同。令 $u=\sum_i a_i\delta_{t_i}$，$h=\sum_i a_i g_{t_i}$。对 $x<0$ 且 $x\notin\{t_i\}$，由有向区间定义 $h(x)=-\sum_{t_i<x}a_i$；对 $x>0$ 且不为端点，$h(x)=\sum_{t_i>x}a_i=-\sum_{t_i<x}a_i$，其中最后一步使用总质量零。因此几乎处处 $h(x)=-\lambda((-\infty,x])$，有 $\|u\|=\int_{\mathbb R}|\lambda((-\infty,x])|dx$。若 $\lambda=\mu-\nu$ 为有限支撑概率测度之差，该积分即由《测度与积分》册中的一维 $W_1(\mu,\nu)$ 公式所得。

## 习题

<div data-mb-exercise="ch126-ex01">

严格证明 $\operatorname{Lip}_0(M)$ 完备及点评价范数 $\|\delta_x\|=d(x,o)$，并说明为何 $\delta:M\to\mathcal F(M)$ 是等距嵌入。

</div>
<div data-mb-exercise="ch126-ex02">

证明有限点评价和的线性延拓定义不依赖表示，证明泛性质中的范数等式及唯一性。

</div>
<div data-mb-exercise="ch126-ex03">

设 $u=(\delta_2-2\delta_1+\delta_{-1})\in\mathcal F(\mathbb R)$，用有向区间模型计算其范数，并构造一个在零点取零值的 $1$-Lipschitz 函数达到该范数。

</div>
<div data-mb-exercise="ch126-ex04">

利用 $\mathcal F(Y)$ 的泛性质及重心映射，详细证明当实 Banach 空间 $Y$ 可分且有界线性满射 $T:X\to Y$ 有全局 $L$-Lipschitz 截面时，从自由空间等距提升可以得到范数至多 $L$ 的线性右逆。

</div>
<div data-mb-exercise="ch126-ex05">

若 $M$ 为可分度量空间，证明 $\mathcal F(M)$ 也是可分 Banach 空间。说明其对偶 $\operatorname{Lip}_0(M)$ 是否必须可分（可使用本章的实直线模型）。

</div>

[本章习题解答](SOLUTIONS.md#第一百二十六章)
