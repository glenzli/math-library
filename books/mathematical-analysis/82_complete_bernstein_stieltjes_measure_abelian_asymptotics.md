# 第八十二章　完全 Bernstein 的 Stieltjes 表示与正则变化 Abel 方向

前两章从边界相位的指数表示获得完全 Bernstein 函数的幂增长及其对数修正。本章研究同一类函数的有理核积分表示，建立另一种可检验的渐近条件：当 Stieltjes 表示测度的累积质量以介于零和一之间的指数正则变化时，函数的积分部分具有相同指数，且比例常数恰为一个 Beta 积分。证明同时覆盖无穷端与零端，并指出各自不同的尾部控制。

## 82.1 累积质量的正核公式

沿用第73章有理核表示，设

$$
F(x)=a+bx+I(x),\qquad
I(x)=\int_{(0,\infty)}\frac{x}{x+s}\,d\rho(s),
$$

其中 $a,b\ge0$，$\rho$ 为正测度且 $\int(1+s)^{-1}d\rho(s)<\infty$。记其累积质量 $R(t)=\rho((0,t])$，对每个有限 $t$ 此质量有限，且 $R$ 非减。由

$$
\frac{x}{x+s}=\int_s^\infty\frac{x}{(x+t)^2}\,dt
$$

以及 Tonelli 定理，

$$
I(x)=\int_0^\infty\frac{xR(t)}{(x+t)^2}\,dt
=\int_0^\infty \frac{R(xu)}{(1+u)^2}\,du .
$$

特别，若 $R(x)>0$，便可将积分除以 $R(x)$，转化成比值在固定正核下的平均。

这里零端没有额外集中原子，因为有理核表示中的 $\rho$ 只定义在 $(0,\infty)$；常数和漂移已单独写为 $a,bx$。同一表示通过分布函数的正核公式，可以避免分部积分中未经核查的端点项。

## 82.2 两端的二进幂控制

固定 $0<\alpha<1$，假设 $R$ 在无穷或零端正则变化，指数为 $\alpha$，这里要求在相应端点附近为严格正且

$$
\frac{R(xu)}{R(x)}\longrightarrow u^\alpha\qquad(u>0)
$$

当 $x$ 沿指定方向趋近端点。我们使用第48章类似的单调二进控制。任给 $\epsilon>0$，选足够靠近相应端点的整段区域，使区间内相邻二进尺度满足

$$
2^{\alpha-\epsilon}\le R(2y)/R(y)\le2^{\alpha+\epsilon}.
$$

在此区域内，若 $x$、$xu$ 均处于充分靠近端点的部分（留出一倍二进尺度余量），则由 $R$ 非减与迭代该不等式，

$$
\frac{R(xu)}{R(x)}
\le C\begin{cases}
u^{\alpha-\epsilon},&0<u\le1,\\
u^{\alpha+\epsilon},&u\ge1.
\end{cases}
$$

例如 $u\ge1$ 时以 $2^j\le u<2^{j+1}$ 夹住，使用单调性和 $j+1$ 次上界；$u\le1$ 时以 $2^{-j-1}<u\le2^{-j}$ 夹住，用单调性和 $j$ 次相反方向的下界。无穷端可选择阈值大于原尺度界的两倍，零端可选择阈值小于其一半，确保所需多一步的二进点仍处于有效范围。

同一二进迭代还给出增长或衰减的定性事实：无穷端 $R(x)\to\infty$ 且 $R(x)/x\to0$；零端 $R(x)\to0$ 且 $x/R(x)\to0$。例如选择 $\epsilon<\min(\alpha,1-\alpha)$，在无穷端固定一个起始尺度 $y_0$，比较 $R(x)$ 与 $R(y_0)$ 的二进幂得 $C_1x^{\alpha-\epsilon}\le R(x)\le C_2x^{\alpha+\epsilon}$；在零端反向比较同一起始尺度可得 $C_1x^{\alpha+\epsilon}\le R(x)\le C_2x^{\alpha-\epsilon}$。常数可随起始尺度改变。

## 82.3 无穷端的 Abel 渐近公式

**定理 82.1。** 若 $R$ 在无穷端以指数 $\alpha\in(0,1)$ 正则变化，则

$$
\boxed{I(x)\sim C_\alpha\,R(x),\qquad
C_\alpha=\Gamma(1+\alpha)\Gamma(1-\alpha).}
$$

**证明。** 用第82.1节的公式，将 $I(x)$ 除以 $R(x)$；对固定 $u>0$，被积函数趋于 $u^\alpha/(1+u)^2$。固定充分大的适用尺度阈值 $T$。在 $xu\ge T$ 时使用 82.2 的二进上界，选 $\epsilon<\min(\alpha,1-\alpha)$，则可用函数

$$
C\,\frac{u^{\alpha-\epsilon}\mathbf1_{(0,1]}(u)+
u^{\alpha+\epsilon}\mathbf1_{(1,\infty)}(u)}{(1+u)^2}
$$

作为可积主控，零端指数大于负一、无穷端衰减指数小于负一。对剩余 $xu<T$ 的部分，由累积质量非减，其贡献不超过 $(T/x)R(T)/R(x)\to0$（$xR(x)\to\infty$）。所以支配收敛得

$$
\lim_{x\to\infty}\frac{I(x)}{R(x)}
=\int_0^\infty\frac{u^\alpha}{(1+u)^2}du
=\mathrm B(1+\alpha,1-\alpha)
=\Gamma(1+\alpha)\Gamma(1-\alpha).
$$

最后一个 Beta 恒等式中的两个参数均正、和为二，$\Gamma(2)=1$。

## 82.4 零端的 Abel 渐近公式

若 $R$ 在零端而非无穷端正则变化，指数仍为 $\alpha\in(0,1)$，则相同公式成立于 $x\downarrow0$。证明中固定充分小的阈值 $T>0$，对 $xu\le T$ 的部分使用零端二进控制，仍得相同的可积主控与点态极限。对剩余部分 $t=xu>T$，积分误差为

$$
\frac1{R(x)}\int_T^\infty\frac{xR(t)}{(x+t)^2}dt
\le \frac{x}{R(x)}\int_T^\infty\frac{R(t)}{t^2}dt .
$$

其中后一个积分有限：由 Tonelli，

$$
\int_T^\infty\frac{R(t)}{t^2}dt
=\frac{R(T)}T+\int_{(T,\infty)}\frac{1}{s}\,d\rho(s)<\infty.
$$

$T>0$ 时 $1/s$ 在这一区域由常数倍 $(1+s)^{-1}$ 控制，故有理核积分假设足够。又 $x/R(x)\to0$ 由 82.2，所以余项消失。主项的 Beta 积分与无穷端完全相同。

在无穷端 $I(x)$ 的增长比常数项 $a$ 快、比线性项 $bx$ 慢。因此当 $b=0$（无论 $a$ 是否为零）时，$F(x)\sim I(x)$。在零端 $I(x)$ 比 $bx$ 衰减慢且本身趋零，所以若 $a=0$，也有 $F(x)\sim I(x)$。若目标是整个 $F$ 而不是积分部分，必须先检查对应端点的这两个条件。

## 82.5 习题

<div data-mb-exercise="ch82-ex01">

从有理核表示积分出累积质量公式，说明为什么可以使用 Tonelli 定理而不必处理端点分部积分。

</div>

<div data-mb-exercise="ch82-ex02">

利用累积质量的单调性证明 82.2 的二进幂上界，并推出两端的增长与衰减比较。

</div>

<div data-mb-exercise="ch82-ex03">

证明无穷端 $I(x)\sim C_\alpha R(x)$ 的 Abel 方向，包括小尺度余项与 Beta 常数的推导。

</div>

<div data-mb-exercise="ch82-ex04">

证明零端的同一渐近公式，核对远端 $\int_T^\infty R(t)t^{-2}dt$ 的计算，并说明何时整个 $F$ 有同一首项。

</div>

<div data-mb-exercise="ch82-ex05">

取 $d\rho(t)=\alpha t^{\alpha-1}dt$，$0<\alpha<1$。验证积分可积性，计算 $R(x)$ 与 $I(x)$，再在无穷端与零端核对两条 Abel 公式。

</div>

[本章习题解答](SOLUTIONS.md#第八十二章)
