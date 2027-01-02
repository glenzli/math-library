# 第八十二章　完全 Bernstein 函数的 Stieltjes 表示与 Abel 型渐近定理

本章研究完全 Bernstein 函数的有理核积分表示。当表示测度的累积质量具有严格介于零和一之间的正则变化指数时，证明其积分部分具有相同的指数，并以 Beta 积分确定渐近比例常数。分别讨论无穷远处与零点附近的积分余项估计。

## 82.1　累积质量的正核积分公式

采用第73章的有理核表示，设

$$
F(x)=a+bx+I(x),\qquad
I(x)=\int_{(0,\infty)}\frac{x}{x+s}\,d\rho(s),
$$

其中 $a,b\ge0$，$\rho$ 为 $(0,\infty)$ 上的正 Borel 测度且 $\int(1+s)^{-1}d\rho(s)<\infty$。记其累积质量 $R(t)=\rho((0,t])$，对 $0<t<\infty$，有 $R(t)\le(1+t)\int(1+s)^{-1}d\rho(s)<\infty$，且 $R$ 非减。因此 $\rho$ 是 $\sigma$-有限测度。由

$$
\frac{x}{x+s}=\int_s^\infty\frac{x}{(x+t)^2}\,dt
$$

以及 Tonelli 定理，

$$
I(x)=\int_0^\infty\frac{xR(t)}{(x+t)^2}\,dt
=\int_0^\infty \frac{R(xu)}{(1+u)^2}\,du .
$$

特别，若 $R(x)>0$，便可将积分除以 $R(x)$，将其写成累积质量比值在固定正核下的积分。

此表示不包含原点原子，因为有理核表示中的 $\rho$ 只定义在 $(0,\infty)$；常数和漂移已单独写为 $a,bx$。利用分布函数的正核积分恒等式，无须对一般测度直接分部积分。

## 82.2　两端的二进尺度估计

固定 $0<\alpha<1$，假设 $R$ 在无穷或零端正则变化，指数为 $\alpha$，这里要求在相应端点附近为严格正且

$$
\frac{R(xu)}{R(x)}\longrightarrow u^\alpha\qquad(u>0)
$$

当 $x$ 沿指定方向趋近端点。采用第48章的单调二进尺度估计。任给 $0<\epsilon<\min(\alpha,1-\alpha)$，在相应端点充分靠近该端点的尺度区域内，相邻二进尺度满足

$$
2^{\alpha-\epsilon}\le R(2y)/R(y)\le2^{\alpha+\epsilon}.
$$

在此区域内，若 $x$、$xu$ 均处于充分靠近端点的部分（预留一个二进尺度的余量），则由 $R$ 非减与迭代该不等式，

$$
\frac{R(xu)}{R(x)}
\le C\begin{cases}
u^{\alpha-\epsilon},&0<u\le1,\\
u^{\alpha+\epsilon},&u\ge1.
\end{cases}
$$

例如 $u\ge1$ 时以 $2^j\le u<2^{j+1}$ 确定相邻二进尺度，使用单调性和 $j+1$ 次上界；$u\le1$ 时以 $2^{-j-1}<u\le2^{-j}$ 确定相邻二进尺度，用单调性和 $j$ 次下界的反向迭代。由 $j+1\le 1+\log_2u$（$u\ge1$）及 $2^{-j}<2u$（$u\le1$），可取统一常数 $C=2^{\alpha+\epsilon}$。若原比值界在 $y\ge T_0$（或 $0<y\le T_0$）有效，则取 $x,xu\ge2T_0$（或 $x,xu\le T_0/2$），所有必要的分母尺度均在有效区域。

同一二进尺度估计还给出下列端点增长界：无穷端 $R(x)\to\infty$ 且 $R(x)/x\to0$；零端 $R(x)\to0$ 且 $x/R(x)\to0$。例如选择 $\epsilon<\min(\alpha,1-\alpha)$，在无穷端固定一个起始尺度 $y_0$，比较 $R(x)$ 与 $R(y_0)$ 的二进幂得 $C_1x^{\alpha-\epsilon}\le R(x)\le C_2x^{\alpha+\epsilon}$；在零端反向比较同一起始尺度可得 $C_1x^{\alpha+\epsilon}\le R(x)\le C_2x^{\alpha-\epsilon}$。常数可随起始尺度改变。

## 82.3　无穷端的 Abel 型渐近公式

**定理 82.1。** 若 $R$ 在无穷端以指数 $\alpha\in(0,1)$ 正则变化，则

$$
\boxed{I(x)\sim C_\alpha\,R(x),\qquad
C_\alpha=\Gamma(1+\alpha)\Gamma(1-\alpha).}
$$

**证明。** 用第82.1节的公式，将 $I(x)$ 除以 $R(x)$；对固定 $u>0$，被积函数趋于 $u^\alpha/(1+u)^2$。固定充分大的适用尺度阈值 $T$。取 $x\ge T$，在 $xu\ge T$ 时使用 82.2 的二进上界，选 $\epsilon<\min(\alpha,1-\alpha)$，则可用函数

$$
C\,\frac{u^{\alpha-\epsilon}\mathbf1_{(0,1]}(u)+
u^{\alpha+\epsilon}\mathbf1_{(1,\infty)}(u)}{(1+u)^2}
$$

作为可积控制函数，零端指数大于负一、无穷端衰减指数小于负一。对剩余 $xu<T$ 的部分，由累积质量的单调性，其贡献不超过 $(T/x)R(T)/R(x)\to0$（$xR(x)\to\infty$）。故由支配收敛定理得

$$
\lim_{x\to\infty}\frac{I(x)}{R(x)}
=\int_0^\infty\frac{u^\alpha}{(1+u)^2}du
=\mathrm B(1+\alpha,1-\alpha)
=\Gamma(1+\alpha)\Gamma(1-\alpha).
$$

最后一个 Beta 恒等式中的两个参数均正、和为二，$\Gamma(2)=1$。

## 82.4　零端的 Abel 型渐近公式

若 $R$ 在零端正则变化（无须对无穷端的正则变化作任何假设），指数仍为 $\alpha\in(0,1)$，则相同公式成立于 $x\downarrow0$。证明中固定充分小的阈值 $T>0$，当 $x\le T$ 时，对 $xu\le T$ 的部分使用零端二进控制，仍得相同的可积主控与点态极限。对剩余部分 $t=xu>T$，积分误差为

$$
\frac1{R(x)}\int_T^\infty\frac{xR(t)}{(x+t)^2}dt
\le \frac{x}{R(x)}\int_T^\infty\frac{R(t)}{t^2}dt .
$$

其中后一个积分有限：由 Tonelli，

$$
\int_T^\infty\frac{R(t)}{t^2}dt
=\frac{R(T)}T+\int_{(T,\infty)}\frac{1}{s}\,d\rho(s)<\infty.
$$

$T>0$ 时 $1/s$ 在这一区域由常数倍 $(1+s)^{-1}$ 控制，故有理核积分假设足够。又 $x/R(x)\to0$ 由 82.2，所以余项消失。极限 Beta 积分与无穷端相同。

在无穷端 $I(x)$ 的趋于无穷且为 $o(x)$。因此当 $b=0$（无论 $a$ 是否为零）时，$F(x)\sim I(x)$。在零端 $I(x)$ 趋于零且 $x=o(I(x))$，所以若 $a=0$，也有 $F(x)\sim I(x)$。若目标是整个 $F$ 而不是积分部分，必须先检查对应端点的这两个条件。

## 82.5 习题

<div data-mb-exercise="ch82-ex01">

**习题 82.1（累积质量的正核表示）。** 从有理核表示积分出累积质量公式，说明为什么可以使用 Tonelli 定理而不必处理端点分部积分。

</div>

<div data-mb-exercise="ch82-ex02">

**习题 82.2（二进尺度估计及端点比较）。** 利用累积质量的单调性证明 82.2 的二进幂上界，并推出两端的增长与衰减比较。

</div>

<div data-mb-exercise="ch82-ex03">

**习题 82.3（无穷端 Abel 型公式）。** 证明无穷端 $I(x)\sim C_\alpha R(x)$ 的 Abel 方向，包括小尺度余项与 Beta 常数的推导。

</div>

<div data-mb-exercise="ch82-ex04">

**习题 82.4（零端 Abel 型公式及余项）。** 证明零端的同一渐近公式，核对远端 $\int_T^\infty R(t)t^{-2}dt$ 的计算，并说明何时整个 $F$ 有同一首项。

</div>

<div data-mb-exercise="ch82-ex05">

**习题 82.5（幂密度的精确积分）。** 取 $d\rho(t)=\alpha t^{\alpha-1}dt$，$0<\alpha<1$。验证积分可积性，计算 $R(x)$ 与 $I(x)$，再在无穷端与零端核对两条 Abel 公式。

</div>

[本章习题解答](SOLUTIONS.md#第八十二章)
