# 第八十四章　Stieltjes 正则变化的零指数边界

第82、83章已经证明，当增长指数严格介于零和一之间时，累积表示测度与 Stieltjes 型积分部分具有相同正则变化指数，并明确了比例常数。边界指数零也十分重要，它描述对数增长、趋于有限正值或缓慢衰减的情况。不能直接把之前的归一化幂测度代入指数零，因为该密度不再可积；本章证明边界等价关系，并明确此时尺度归一化测度的极限其实集中于端点。

## 84.1 单调慢变函数的二进估计

沿用非零正测度 $\rho$ 以及 $\int(1+s)^{-1}d\rho(s)<\infty$，定义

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

对 $u\le1$，单调性直接给 $R(xu)/R(x)\le1$，不需要负指数主控。若 $u>1$ 且相应二进尺度均位于有效区域，取 $j$ 满足 $2^j\le u<2^{j+1}$，由二进迭代，

$$
\frac{R(xu)}{R(x)}\le\frac{R(2^{j+1}x)}{R(x)}\le 2^{(j+1)\epsilon}\le 2^\epsilon u^\epsilon.
$$

在无穷端，$x$ 足够大便可对所有 $u>1$ 使用此上界。零端则选固定足够小的 $T>0$，使 $R(2y)/R(y)\le2^\epsilon$ 对一切 $0<y\le T$ 成立；当 $x<T$ 且 $xu\le T$，最高一步的分母 $2^jx$ 也不超过 $T$，因此仍有效。

零端还需用到 $x/R(x)\to0$。选上述 $T$ 使 $R(T/2)>0$；当 $x<T/2$，令 $n$ 满足 $T/2<2^nx\le T$，则 $R(T/2)\le R(2^nx)\le2^{n\epsilon}R(x)$，所以 $R(x)\ge R(T/2)(x/T)^\epsilon$。从而 $x/R(x)\le C x^{1-\epsilon}\to0$。一般来说，慢变的非减函数未必趋近于零或无穷，因此这里不乱用严格正指数时的结论。

## 84.2 Abel 方向与比例常数

**定理 84.1。** 若 $R$ 在任一端点慢变，则在同一端点 $I(x)\sim R(x)$，因此 $I$ 也慢变。

**证明。** 在无穷端，由第84.1节的单调与二进上界，$I(x)/R(x)$ 的被积函数被以下可积函数控制：

$$
\frac{\mathbf1_{\{0<u\le1\}}+2^\epsilon u^\epsilon\mathbf1_{\{u>1\}}}{(1+u)^2}.
$$

对每个固定 $u>0$，比值 $R(xu)/R(x)$ 趋于一，故支配收敛给极限 $\int_0^\infty(1+u)^{-2}du=1$。这就是边界指数零的实际比例常数。

对于零端，先只考虑 $xu\le T$ 的区域，同样的主控适用，且对每个固定 $u>0$ 此区域最终包含 $u$。其余积分以 $t=xu$ 表示可估为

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

反过来设 $I$ 在无穷端或零端慢变。沿用第83章的加权紧化概率：令 $\nu_x$ 为把 $s$ 变为 $t=s/x$ 并将测度除以 $I(x)$ 的结果；再令 $\eta_x(dt)=(1+t)^{-1}d\nu_x(t)$，推送到 $y=1/(1+t)$ 得 $[0,1]$ 上概率 $\tau_x$。于是

$$
\frac{I(2x)}{I(x)}=\int_{[0,1]}\frac{2}{1+y}d\tau_x(y)\longrightarrow1.
$$

该测试核在 $[0,1]$ 上至少为一，且仅在 $y=1$ 时取等。因此

$$
\int(1-y)\,d\tau_x(y)\le2\int\left(\frac2{1+y}-1\right)d\tau_x(y)\longrightarrow0.
$$

对任意 $\delta>0$，由 Markov 不等式 $\tau_x([0,1-\delta])\to0$；即 $\tau_x$ 的质量集中于 $y=1$。若 $h$ 是 $[0,1]$ 上的连续函数，可以在靠近一的区域用连续性控制 $|h(y)-h(1)|$，剩余区域的概率趋零，所以 $\tau_x\Rightarrow\delta_1$。这一次无须用全部变换读数及多项式逼近，单独尺度二就足以确定弱极限。

由第83章的恢复公式，

$$
\frac{R(x)}{I(x)}
=\int_{[0,1]}\frac{\mathbf1_{[1/2,1]}(y)}{y}\,d\tau_x(y).
$$

测试函数在 $y=0$ 处规定为零，全局有界且在 $y=1$ 连续，故同样由概率集中推出积分趋一。即 $R(x)\sim I(x)$，所以 $R$ 最终严格正并慢变。

综上：在任一端点，$R$ 慢变与 $I$ 慢变等价，且 $I\sim R$。与内部指数不同的是，这里紧化弱极限确实在端点有原子。把内部指数的极限密度 $t^{\alpha-1}$ 直接令 $\alpha=0$ 会产生不可积的尺度密度，不能作为证明。

## 84.4 常数极限与对数例子

若 $\rho((0,\infty))$ 有限且非零，则 $R(x)\to\rho((0,\infty))$ 在无穷端成立，$R$ 慢变；$I(x)$ 同样趋于这个总质量（单调收敛）。因此这里的慢变并不要求无穷增长。

若 $d\rho(s)=\mathbf1_{\{s\ge1\}}ds/s$，则 $R(x)=\log x$ 对 $x\ge1$ 成立，且

$$
I(x)=\int_1^\infty\frac{x}{s(x+s)}ds
=\int_1^\infty\left(\frac1s-\frac1{x+s}\right)ds=\log(1+x).
$$

于是 $I(x)\sim R(x)$ 在无穷端直接核对成功。

零端的一个不同例子是

$$
d\rho(s)=\mathbf1_{\{0<s\le e^{-1}\}}\frac{ds}{s[\log(1/s)]^2}.
$$

作 $v=\log(1/s)$ 可知总质量有限且恰为一；对 $x\le e^{-1}$，$R(x)=1/\log(1/x)$，在零端慢变。因此 $I(x)\sim1/\log(1/x)$，确实趋向零但比任意固定正幂 $x^\theta$ 慢。此处 $I(x)$ 有该首项，却没有内部指数的幂密度比例公式。

## 84.5 习题

<div data-mb-exercise="ch84-ex01">

由单调性及慢变定义推导二进上界，特别证明零端慢变的 $R$ 满足 $x/R(x)\to0$。

</div>

<div data-mb-exercise="ch84-ex02">

严格证明两个端点的零指数 Abel 方向。分别解释无穷端全域主控与零端剩余积分的估计。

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
