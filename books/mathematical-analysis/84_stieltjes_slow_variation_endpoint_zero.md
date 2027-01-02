# 第八十四章　Stieltjes 正则变化的零指数边界

第82、83章证明了内部指数的 Abel 型与 Tauber 型渐近关系。本章讨论边界指数零，即慢变情形，包括对数增长、趋于有限正值和缓慢衰减的函数。内部指数所用的归一化幂密度在指数趋于零时不能直接代入零；因此需另证慢变情形的等价关系和加权紧化概率的弱极限。

## 84.1 单调慢变函数的二进估计

设 $\rho$ 为 $(0,\infty)$ 上的非零正 Borel 测度，满足 $\int(1+s)^{-1}d\rho(s)<\infty$，定义

$$
I(x)=\int_{(0,\infty)}\frac{x}{x+s}\,d\rho(s),\qquad R(x)=\rho((0,x]).
$$

二者均非减且有限，$I(x)>0$。第82章已由正核积分推得

$$
I(x)=\int_0^\infty\frac{R(xu)}{(1+u)^2}\,du.
$$

假设 $R$ 于无穷端或零端最终严格正且慢变，即对任一固定 $u>0$，$R(xu)/R(x)\to1$。取 $0<\epsilon<1$。由 $R(2y)/R(y)\to1$，在足够靠近相应端点的尺度区域内，

$$
1\le R(2y)/R(y)\le2^\epsilon.
$$

对 $u\le1$，单调性直接给 $R(xu)/R(x)\le1$，无须使用带负指数的控制函数。若 $u>1$ 且相应二进尺度均位于有效区域，取 $j$ 满足 $2^j\le u<2^{j+1}$，由二进迭代，

$$
\frac{R(xu)}{R(x)}\le\frac{R(2^{j+1}x)}{R(x)}\le 2^{(j+1)\epsilon}\le 2^\epsilon u^\epsilon.
$$

在无穷端，$x$ 足够大便可对所有 $u>1$ 使用此上界。零端则选固定足够小的 $T>0$，使 $R(2y)/R(y)\le2^\epsilon$ 对一切 $0<y\le T$ 成立；当 $x<T$ 且 $xu\le T$，最后一次尺度比中的分母 $2^jx$ 也不超过 $T$，因此仍有效。

零端还需用到 $x/R(x)\to0$。选上述 $T$ 使 $R(T/2)>0$；当 $x<T/2$，令 $n$ 满足 $T/2<2^nx\le T$，则 $R(T/2)\le R(2^nx)\le2^{n\epsilon}R(x)$，所以 $R(x)\ge R(T/2)(x/T)^\epsilon$。从而 $x/R(x)\le C x^{1-\epsilon}\to0$。对本章的累积质量，$R(x)\downarrow0$ 当 $x\downarrow0$（由局部有限性及原点不属于测度空间），而在无穷端 $R$ 可能趋于有限正值。一般慢变的非减函数未必趋于零或无穷，故不能将严格正指数情形的端点结论不加区分地用于慢变函数。

## 84.2 Abel 方向与比例常数

**定理 84.1。** 若 $R$ 在任一端点慢变，则在同一端点 $I(x)\sim R(x)$，因此 $I$ 也慢变。

**证明。** 在无穷端，由第84.1节的单调与二进上界，$I(x)/R(x)$ 的被积函数被以下可积函数控制：

$$
\frac{\mathbf1_{\{0<u\le1\}}+2^\epsilon u^\epsilon\mathbf1_{\{u>1\}}}{(1+u)^2}.
$$

对每个固定 $u>0$，比值 $R(xu)/R(x)$ 趋于一，故支配收敛给极限 $\int_0^\infty(1+u)^{-2}du=1$。因此边界指数零的渐近比例常数为一。

对于零端，先只考虑 $xu\le T$ 的区域，同样的控制函数适用，且对每个固定 $u>0$ 此区域最终包含 $u$。其余积分经变量代换 $t=xu$ 后估计为

$$
\frac1{R(x)}\int_T^\infty\frac{x R(t)}{(x+t)^2}dt
\le\frac{x}{R(x)}\int_T^\infty\frac{R(t)}{t^2}dt.
$$

后一个积分有限，因为

$$
\int_T^\infty\frac{R(t)}{t^2}dt=\frac{R(T)}T+\int_{(T,\infty)}\frac{d\rho(s)}{s}
$$

由 Tonelli 直接计算，且 $s>T$ 区域 $1/s$ 由 $(1+s)^{-1}$ 的常数倍控制；第84.1节给 $x/R(x)\to0$。因此零端也有相同比例。

## 84.3 Tauber 方向：一个读数决定端点集中

反过来设 $I$ 在无穷端或零端慢变。采用第83章的加权紧化概率：令 $\nu_x$ 为把 $s$ 变为 $t=s/x$ 并将测度除以 $I(x)$ 的结果；再令 $\eta_x(dt)=(1+t)^{-1}d\nu_x(t)$，推送到 $y=1/(1+t)$ 得 $[0,1]$ 上概率 $\tau_x$。于是

$$
\frac{I(2x)}{I(x)}=\int_{[0,1]}\frac{2}{1+y}d\tau_x(y)\longrightarrow1.
$$

该测试核在 $[0,1]$ 上至少为一，且仅在 $y=1$ 时取等。因此

$$
\int(1-y)\,d\tau_x(y)\le2\int\left(\frac2{1+y}-1\right)d\tau_x(y)\longrightarrow0.
$$

对任意 $0<\delta\le1$，由 Markov 不等式 $\tau_x([0,1-\delta])\to0$；即 $\tau_x$ 的质量集中于 $y=1$。更具体地，由上式得 $\tau_x([0,1-\delta])\le (2/\delta)[I(2x)/I(x)-1]$，右侧非负且趋于零。若 $h$ 是 $[0,1]$ 上的连续函数，可以在靠近一的区域用连续性控制 $|h(y)-h(1)|$，剩余区域的概率趋零，所以 $\tau_x\Rightarrow\delta_1$。无需使用全部变换测试函数及多项式逼近，仅尺度比 $I(2x)/I(x)$ 即足以确定弱极限。

由第83章的恢复公式，

$$
\frac{R(x)}{I(x)}
=\int_{[0,1]}\frac{\mathbf1_{[1/2,1]}(y)}{y}\,d\tau_x(y).
$$

测试函数在 $y=0$ 处规定为零，全局有界且在 $y=1$ 连续，故同样由概率集中推出积分趋一。即 $R(x)\sim I(x)$，所以 $R$ 最终严格正并慢变。

综上：在任一端点，$R$ 慢变与 $I$ 慢变等价，且 $I\sim R$。与内部指数不同的是，此处紧化弱极限是 $\delta_1$，但每个原概率 $\tau_x$ 在端点 $y=1$ 的质量仍为零。将内部指数的幂密度 $t^{\alpha-1}$ 直接取 $\alpha=0$，其加权密度 $t^{-1}/(1+t)$ 在零附近不可积，不能作为证明。

## 84.4 常数极限与对数例子

若 $\rho((0,\infty))$ 有限且非零，则 $R(x)\to\rho((0,\infty))$ 在无穷端成立，$R$ 慢变；$I(x)$ 同样趋于这个总质量（单调收敛）。因此这里的慢变并不要求无穷增长。

若 $d\rho(s)=\mathbf1_{\{s\ge1\}}ds/s$，则 $R(x)=\log x$ 对 $x\ge1$ 成立，且

$$
I(x)=\int_1^\infty\frac{x}{s(x+s)}ds
=\int_1^\infty\left(\frac1s-\frac1{x+s}\right)ds=\log(1+x).
$$

于是 $I(x)\sim R(x)$ 在无穷端直接得到验证。

再考虑零端的例子

$$
d\rho(s)=\mathbf1_{\{0<s\le e^{-1}\}}\frac{ds}{s[\log(1/s)]^2}.
$$

作 $v=\log(1/s)$ 可知总质量有限且恰为一；对 $x\le e^{-1}$，$R(x)=1/\log(1/x)$，在零端慢变。因此 $I(x)\sim1/\log(1/x)$，趋于零，但比任意固定正幂 $x^\theta$ 慢。该例为零端慢变的情形，不适用内部指数的幂密度公式。

## 84.5 习题

<div data-mb-exercise="ch84-ex01">

由单调性及慢变定义推导二进上界，特别证明零端慢变的 $R$ 满足 $x/R(x)\to0$。

</div>

<div data-mb-exercise="ch84-ex02">

严格证明两个端点的零指数 Abel 方向。分别解释无穷端全域控制函数与零端剩余积分的估计。

</div>

<div data-mb-exercise="ch84-ex03">

利用 $\lambda=2$ 一个变换读数证明紧化概率收敛至 $\delta_1$，并从恢复公式推出零指数 Tauber 方向。

</div>

<div data-mb-exercise="ch84-ex04">

验证 $d\rho(s)=\mathbf1_{\{s\ge1\}}ds/s$ 的表示可积性及 $I(x)=\log(1+x)$，比较两个端点的渐近性质。

</div>

<div data-mb-exercise="ch84-ex05">

对零端对数密度例子求 $R$、验证慢变并求 $I$ 首项；对任意 $\theta>0$ 证明 $I(x)/x^\theta\to\infty$。解释有限正总质量的情况是否慢变。

</div>

[本章习题解答](SOLUTIONS.md#第八十四章)
