# 第一百二十六章 Lipschitz 自由空间、线性化泛性质及等距提升

上一章将定义域可分的局部 Lipschitz 截面线性化。现在进一步构造一个由度量空间本身决定的 Banach 空间，使定义在原度量空间上的所有基点为零的 Lipschitz 映射都可以唯一延拓为线性算子。这个 Lipschitz 自由空间不仅统一了非线性与线性提升的关系，在实直线上还可以用具体的 $L^1$ 空间来辨认。

## 126.1 从点评价构造自由空间

设 $(M,d,o)$ 为带指定基点 $o$ 的度量空间。记

$$
\operatorname{Lip}_0(M)=\{f:M\to\mathbb R:f(o)=0,\ \|f\|_{\rm Lip}<\infty\},\qquad
\|f\|_{\rm Lip}=\sup_{x\ne y}\frac{|f(x)-f(y)|}{d(x,y)} .
$$

若 $M=\{o\}$，该空间为零；以下可类似处理。由于函数在基点为零，该表达是范数。任意 Lipschitz 范数 Cauchy 序列 $(f_n)$ 对每个点逐点 Cauchy，因为 $|f_n(x)-f_m(x)|\le\|f_n-f_m\|_{\rm Lip}d(x,o)$。定义逐点极限 $f$，将 Lipschitz 范数的 Cauchy 不等式对每对点取极限，得 $f_n\to f$ 于该范数，且 $f(o)=0$。因此 $\operatorname{Lip}_0(M)$ 为 Banach 空间。

对 $x\in M$ 定义点评价 $\delta_x(f)=f(x)$，这是 $\operatorname{Lip}_0(M)^*$ 中的有界线性泛函。特别 $\delta_o=0$。设

$$
\mathcal F(M)=\overline{\operatorname{span}}\{\delta_x:x\in M\}
\subset\operatorname{Lip}_0(M)^*
$$

为闭线性张成，称为带基点度量空间的 Lipschitz 自由空间（也称 Arens–Eells 空间）。它因是对偶空间的闭子空间而完备。

**命题（典范等距嵌入）。** 映射 $\delta:M\to\mathcal F(M)$，$x\mapsto\delta_x$，保持距离且映基点为零。

**证明。** 对任意 $\|f\|_{\rm Lip}\le1$，有 $|\delta_x(f)-\delta_y(f)|\le d(x,y)$，故 $\|\delta_x-\delta_y\|\le d(x,y)$。反向取 $f(z)=d(z,x)-d(o,x)$，它为在基点为零的 $1$-Lipschitz 函数，且 $|f(x)-f(y)|=d(x,y)$。故反向不等式成立。

嵌入一般不是线性的，即使 $M$ 本身有线性结构。它所保存的是原度量，而线性延拓将在自由空间的有限评价和上定义。

## 126.2 Lipschitz 映射的线性化泛性质

**定理（自由空间的线性化）。** 给定实 Banach 空间 $X$，任意满足 $g(o)=0$ 的 Lipschitz 映射 $g:M\to X$，存在唯一有界线性算子 $\widehat g:\mathcal F(M)\to X$，满足 $\widehat g\delta_x=g(x)$ 且 $\|\widehat g\|=\operatorname{Lip}(g)$。

**证明。** 先在有限线性和中定义 $\widehat g(\sum_{i=1}^n a_i\delta_{x_i})=\sum_{i=1}^n a_i g(x_i)$。必须检查评价表示非唯一时定义不冲突。对任意 $x^*\in X^*$，函数 $x^*\circ g\in\operatorname{Lip}_0(M)$，其 Lipschitz 范数至多 $\|x^*\|\operatorname{Lip}(g)$。因此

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

若左侧输入评价和为零，其输出必为零，故定义良好、线性且有界。通过稠密性及 $X$ 完备性唯一连续延拓至 $\mathcal F(M)$；范数至多 $\operatorname{Lip}(g)$。反向，对于不同 $x,y$，

$$
\|g(x)-g(y)\|=\|\widehat g(\delta_x-\delta_y)\|
\le\|\widehat g\|d(x,y).
$$

故 $\operatorname{Lip}(g)\le\|\widehat g\|$，相等成立。

特别将 $X$ 取为实数，得到 $\mathcal F(M)^*$ 与 $\operatorname{Lip}_0(M)$ 等距对应：任意线性泛函 $\Phi$ 在点评价上限制为 $f(x)=\Phi(\delta_x)$，该函数 Lipschitz，且按上述唯一定理还原为同一个 $\Phi$。反之每个 $f$ 自然由线性评价给出该泛函。

## 126.3 Banach 空间的重心映射与可分等距提升

令 $M=Y$ 为实 Banach 空间，基点为零，度量由范数得到。恒等映射 $Y\to Y$ 是 $1$-Lipschitz（非零空间时 Lipschitz 常数恰一），故存在重心算子

$$
\beta_Y:\mathcal F(Y)\to Y,\qquad
\beta_Y(\delta_y)=y,\quad \|\beta_Y\|=1 .
$$

它显然满射。对每个 $y$，$\delta_y$ 是范数恰为 $\|y\|$ 的原像；另一方面任何 $\beta_Yu=y$ 的原像范数至少 $\|y\|$。因此 $\beta_Y$ 是等距商映射，即其诱导商范数与原 $Y$ 的范数完全相同。

**定理（可分 Banach 空间的自由空间等距线性提升）。** 对每个非零可分实 Banach 空间 $Y$，存在有界线性 $J:Y\to\mathcal F(Y)$ 满足 $\beta_Y J=I_Y$，且 $J$ 等距，并且 $J(Y)$ 是 $\mathcal F(Y)$ 中范数一互补子空间。

**证明。** $y\mapsto\delta_y$ 是重心算子的全局 $1$-Lipschitz 截面。应用上一章的可分目标 Lipschitz 线性化，得到 $\beta_Y J=I_Y,\|J\|\le1$。又 $\|y\|=\|\beta_Y Jy\|\le\|Jy\|$，故 $J$ 等距。令 $P=J\beta_Y$，则 $P^2=J\beta_YJ\beta_Y=P$，值域为 $J(Y)$，且 $\|P\|\le1$。非零投影范数至少一，故等号成立。

这为原来的提升方法提供了一个独立视角：若 $T:X\to Y$ 有全局 Lipschitz 截面 $R$（可减去 $R(0)\in\ker T$ 使其在零点为零），则由泛性质得 $\widehat R:\mathcal F(Y)\to X$，并有 $T\widehat R=\beta_Y$（在稠密的点评价张成上验证）。对可分 $Y$，合成 $\widehat R J$ 遂成为原映射的线性右逆，范数不超过 $\operatorname{Lip}(R)$。局部截面情形则由上一章直接的立方平均已解决，无需擅自延拓局部 Lipschitz 映射至全空间。

## 126.4 实直线上的具体自由空间

**命题（实直线自由空间的辨认）。** 以零为基点，$\mathcal F(\mathbb R)$ 与实 $L^1(\mathbb R)$ 等距同构。

**证明。** 定义对 $t\in\mathbb R$ 的有向区间函数

$$
g_t(x)=\begin{cases}
\mathbf1_{(0,t]}(x),&t\ge0,\\
-\mathbf1_{(t,0]}(x),&t<0.
\end{cases}
$$

对有限评价和 $u=\sum_i a_i\delta_{t_i}$，考虑 $h=\sum_i a_i g_{t_i}\in L^1$。若 $f\in\operatorname{Lip}_0(\mathbb R)$ 且 $\|f\|_{\rm Lip}\le1$，实变量 Lipschitz 函数在每个紧区间绝对连续，几乎处处导数满足 $|f'|\le1$，由微积分基本定理

$$
u(f)=\sum_i a_i f(t_i)=\int_{\mathbb R}h(x)f'(x)dx.
$$

故 $\|u\|\le\|h\|_1$。反向令 $f_0(t)=\int_0^t\operatorname{sgn}(h(x))dx$（负向端点使用有向积分），它是从零出发的 $1$-Lipschitz 函数，且 $u(f_0)=\int |h|=\|h\|_1$。于是

$$
\left\|\sum_i a_i\delta_{t_i}\right\|
=\left\|\sum_i a_i g_{t_i}\right\|_1 .
$$

由于原评价和为零时右侧为零，映射 $u\mapsto h$ 良定义、线性及等距，可延拓至全 $\mathcal F(\mathbb R)$。任意有界区间 $(a,b]$ 的指标函数等于 $g_b-g_a$（因为两者有向积分的差恰覆盖该区间），故值域含区间阶梯函数。这些在 Lebesgue $L^1(\mathbb R)$ 中稠密；加上等距像的完备性保证值域闭，便得到等距满射。

这一明确模型还描述质量运输范数：对有限支撑、总质量零的有符号测度 $\lambda=\sum_i a_i\delta_{t_i}^{\rm Dirac}$（这里写明为 Dirac 质量、区别于自由空间点评价），密度式 $h=\sum_i a_i g_{t_i}$ 在除有限端点外几乎处处等于 $-\lambda((-\infty,x])$。因此自由空间相应评价和的范数为实线累计质量的绝对值积分。若 $\lambda=\mu-\nu$ 是两个有限支撑概率测度之差，这恰是《测度与积分》册中的一维 $W_1(\mu,\nu)$ 公式。换言之自由空间的线性范数，在实轴上具体体现为累计质量偏差的 $L^1$ 成本。

## 习题

<div data-mb-exercise="ch126-ex01">

严格证明 $\operatorname{Lip}_0(M)$ 完备及点评价范数 $\|\delta_x\|=d(x,o)$，并说明为何 $\delta:M\to\mathcal F(M)$ 是等距嵌入。

</div>
<div data-mb-exercise="ch126-ex02">

验证有限点评价和的线性延拓定义不依赖表示，证明泛性质中的范数等式及唯一性。

</div>
<div data-mb-exercise="ch126-ex03">

设 $u=(\delta_2-2\delta_1+\delta_{-1})\in\mathcal F(\mathbb R)$，用有向区间模型计算其范数，并构造一个从零出发的 $1$-Lipschitz 函数达到该范数。

</div>
<div data-mb-exercise="ch126-ex04">

利用 $\mathcal F(Y)$ 的泛性质及重心映射，详细证明当 $Y$ 可分且 $T:X\to Y$ 有全局 $L$-Lipschitz 截面时，从自由空间等距提升可以得到范数至多 $L$ 的线性右逆。

</div>
<div data-mb-exercise="ch126-ex05">

若 $M$ 为可分度量空间，证明 $\mathcal F(M)$ 也是可分 Banach 空间。说明其对偶 $\operatorname{Lip}_0(M)$ 是否必须可分（可使用本章的实直线模型）。

</div>

[本章习题解答](SOLUTIONS.md#第一百二十六章)
