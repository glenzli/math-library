# 第二十三章　两个渐近响应的卷积与 Laplace 变换常数

当一个响应会在以后继续积累，新的读数常不只是两个函数的同点乘积，而是对所有可能的分配时间进行卷积。上一章的复合律能算出逐级尺度的指数，却不直接决定这样的累积积分。本章在可检验的最终单调假设下，将固定倍率的正则变动推到积分运算；所得常数分别是 Beta 积分和 Gamma 积分。证明的关键仍是区分大尺度主贡献与积分两个端点，不把只在固定正倍率上的点态极限直接搬进整个积分。

## 23.1 正则变动响应的卷积

设 $F,G:(0,\infty)\to(0,\infty)$ 为可测正函数，均在包括初端零在内的任何有限区间可积，并最终单调。假设 $F\in R_\alpha$、$G\in R_\beta$，且

$$
\alpha>-1,\qquad \beta>-1.
$$

定义卷积

$$
H(x)=\int_0^x F(t)G(x-t)\,dt.
$$

在充分大尺度下它是有限的：选阈值 $X>0$ 使两函数在 $[X,\infty)$ 单调，取 $x>2X$，两个端点区域至多有一个因子处在小尺度，另一个在有限的大尺度区间内有界；在中间区间两者也都有界。

对于 $p,r>0$，记 Beta 积分为

$$
B(p,r)=\int_0^1 u^{p-1}(1-u)^{r-1}\,du.
$$

在本章参数范围内，两端指数均大于 $-1$，故积分为有限正数。

**定理 23.1（卷积的指数与常数）。** 在上述假设下，

$$
H(x)\sim B(\alpha+1,\beta+1)xF(x)G(x).
$$

特别地，$H\in R_{\alpha+\beta+1}$。

**证明。** 由第二十一章的定理及其证明，$xF(x)\to\infty$、$xG(x)\to\infty$。选 $\eta>0$ 使 $\alpha-\eta>-1$、$\beta-\eta>-1$，并将阈值 $X$ 取为两函数引理21.2 幂界同时成立的尺度。

先处理中间部分 $X\le t\le x-X$。换元 $u=t/x$，用 $xF(x)G(x)$ 归一化，得到

$$
\int_0^1\mathbf1_{\{X\le xu\le x-X\}}
\frac{F(xu)}{F(x)}
\frac{G(x(1-u))}{G(x)}\,du.
$$

对任意 $u\in(0,1)$，指示条件最终成立，被积式由比例律趋于 $u^\alpha(1-u)^\beta$。只在指示条件成立的地方应用幂界，可将它控制为

$$
C_FC_Gu^{\alpha-\eta}(1-u)^{\beta-\eta}.
$$

这是 $(0,1)$ 上的可积函数，因而支配收敛给出中间归一化部分的极限 $B(\alpha+1,\beta+1)$。

再处理初端 $0<t<X$。当 $x\ge2X$，$1-t/x\in[1/2,1]$，由紧倍率一致性，存在常数 $C$ 使 $G(x-t)/G(x)\le C$ 一致成立。于是这一段的归一化贡献不超过

$$
\frac C{xF(x)}\int_0^X F(t)\,dt\longrightarrow0.
$$

同理对 $x-X<t<x$，将小变量换为 $v=x-t$，使用 $F(x-v)/F(x)$ 一致有界和 $xG(x)\to\infty$，得另一端点贡献趋零。三个部分合并得到主项。

最后，正函数 $xF(x)G(x)$ 由逐项比例直接属于 $R_{\alpha+\beta+1}$。与它成固定正渐近倍数的 $H$ 具有相同指数：在比值 $H(cx)/H(x)$ 中加入对应的两个主项比例即可。这不要求卷积自身最终单调。$\square$

这里可以看出条件 $\alpha,\beta>-1$ 的用途。它们不仅保证 Beta 积分存在，也保证固定小尺度区域的相对贡献趋零。如果其中一个指数小于 $-1$，小端的有限质量可能主导总卷积。例如 $F(t)=(1+t)^{-2}$、$G(t)=1$，则 $H(x)=1-(1+x)^{-1}\to1$，而 $xF(x)G(x)\to0$。不能把定理中的 Beta 常数形式地代到不可积参数。

## 23.2 Beta 与 Gamma 的常数关系

对 $p>0$，记

$$
\Gamma(p)=\int_0^\infty e^{-s}s^{p-1}\,ds .
$$

此积分在零附近由 $p>0$ 保证收敛，远端由指数衰减保证收敛。对 $p,r>0$，对两个 Gamma 积分使用非负 Tonelli 定理，在第一象限换元 $v=s+t$、$u=s/(s+t)$。逆变换为 $s=vu$、$t=v(1-u)$，Jacobi 行列式绝对值为 $v$。得到

$$
\begin{aligned}
\Gamma(p)\Gamma(r)
&=\int_0^\infty\int_0^\infty e^{-(s+t)}s^{p-1}t^{r-1}\,ds\,dt\\
&=\int_0^\infty e^{-v}v^{p+r-1}\,dv
\int_0^1u^{p-1}(1-u)^{r-1}\,du\\
&=\Gamma(p+r)B(p,r).
\end{aligned}
$$

故

$$
B(p,r)=\frac{\Gamma(p)\Gamma(r)}{\Gamma(p+r)}.
$$

还可由分部积分得到 $\Gamma(p+1)=p\Gamma(p)$，因为当 $p>0$ 时边界量 $s^pe^{-s}$ 在零和无穷都趋零；$\Gamma(1)=1$。特别地，若 $n$ 是正整数，$\Gamma(n)=(n-1)!$。这些恒等式允许对许多卷积常数精确计算，而不是只写出未知比例。

## 23.3 Laplace 变换的低频 Abel 型定理

仍取正、局部可积、最终单调且 $F\in R_\alpha$ 的函数，但只要求 $\alpha>-1$。令 $z>0$ 为变换参数，定义

$$
\mathcal L F(z)=\int_0^\infty e^{-zt}F(t)\,dt.
$$

积分对任意 $z>0$ 都有限：由引理21.2 对大倍率的上界，以固定足够大的 $X$ 为基准，可以对 $t\ge X$ 取得 $F(t)\le C'(t/X)^{\alpha+\eta}$，所以指数权令远端可积；初端本来就局部可积。

**定理 23.2（正则变动的低频 Laplace 主项）。** 上述函数满足

$$
\mathcal L F(z)\sim
\Gamma(\alpha+1)\,\frac{F(1/z)}{z}
\qquad (z\downarrow0).
$$

**证明。** 将变换中的尺度改为 $x=1/z$，换元 $u=t/x$ 得

$$
\frac{\mathcal L F(1/x)}{xF(x)}
=\int_0^\infty e^{-u}\frac{F(xu)}{F(x)}\,du .
$$

取引理21.2 的阈值 $X$，先把 $xu<X$ 的部分剔除；其贡献不超过 $(xF(x))^{-1}\int_0^X F(t)dt$，由 $\alpha>-1$ 时的增长性趋零。

对其他部分，被积式乘上 $\mathbf1_{\{xu\ge X\}}$，在每个固定 $u>0$ 上趋于 $e^{-u}u^\alpha$。选择 $\eta>0$ 使 $\alpha-\eta>-1$；当 $0<u\le1$ 时可用 $C e^{-u}u^{\alpha-\eta}$ 控制，当 $u\ge1$ 时用 $C e^{-u}u^{\alpha+\eta}$ 控制。前者在零附近可积，后者在无穷远可积。支配收敛即给极限 $\int_0^\infty e^{-u}u^\alpha du=\Gamma(\alpha+1)$。$\square$

这称为 Abel 型方向：从原响应的大尺度比例得到变换的低频比例。不能仅把推导倒写便断言反向成立。反向的 Tauber 型结论需要附加结构并另作证明，因为积分平均可能隐藏原函数的快速振荡。

## 23.4 卷积和低频乘积的一致性

定理23.1 的卷积未必最终单调，但仍可独立算它的 Laplace 变换。由于被积函数非负，Tonelli 定理和变量 $v=x-t$ 的代换给出

$$
\begin{aligned}
\mathcal L H(z)
&=\int_0^\infty\int_0^x e^{-zx}F(t)G(x-t)\,dt\,dx\\
&=\int_0^\infty\int_0^\infty e^{-z(t+v)}F(t)G(v)\,dt\,dv\\
&=\mathcal L F(z)\mathcal L G(z).
\end{aligned}
$$

这也证明变换有限。由定理23.2，

$$
\mathcal L H(z)\sim
\Gamma(\alpha+1)\Gamma(\beta+1)
z^{-2}F(1/z)G(1/z).
$$

另一方面，用定理23.1 的主项计算低频时，卷积指数为 $\alpha+\beta+1>-1$，所得常数应是 $B(\alpha+1,\beta+1)\Gamma(\alpha+\beta+2)$；根据第23.2节，它等于前式的两个 Gamma 常数之积。

可以把后一核查完全建立在已证引理上，而不额外假定 $H$ 单调：令 $P(x)=xF(x)G(x)$，在大尺度上由两函数的幂界直接得到 $P(xu)/P(x)$ 类似的两段控制，指数为 $1+\alpha+\beta$，误差指数可取 $2\eta$ 足够小。$xP(x)=x^2F(x)G(x)\to\infty$，而用一个充分大阈值将 $H(x)/[B(\alpha+1,\beta+1)P(x)]$ 夹在 $1-\varepsilon$ 与 $1+\varepsilon$ 之间。对大尺度积分应用与定理23.2 相同的换元和支配收敛；对固定初始段，卷积的局部可积性来自 $\int_0^X H(x)dx\le(\int_0^X F(t)dt)(\int_0^X G(t)dt)$。于是初始段除以 $xP(x)$ 后趋零。让 $\varepsilon\downarrow0$ 就得到所说的常数。这条独立核对说明积分复合和变换乘积对尺度指数、前置常数的要求完全一致。

## 习题

<div data-mb-exercise="ch23-ex01">

在 $t>0$ 取 $F(t)=t^{1/2}$、$G(t)=t^{-1/2}$。利用 Beta 函数求卷积的精确式，并用正弦换元独立核验常数。

</div>

<div data-mb-exercise="ch23-ex02">

取 $F(t)=1+t$、$G(t)=(1+t)^2$。用定理23.1 给出卷积主项，再通过最高次多项式项的直接积分核验。

</div>

<div data-mb-exercise="ch23-ex03">

设 $F$ 在 $0<t<e$ 时等于一，在 $t\ge e$ 时等于 $t^2\log t$。求 $z\downarrow0$ 的 Laplace 变换主项，包括常数。

</div>

<div data-mb-exercise="ch23-ex04">

对于 $F(t)=(1+t)^{-2}$、$G(t)=1$，求卷积及其 Laplace 变换的低频主项（可以先求卷积，再用定理23.2）。解释为什么定理23.1 的假设不能放宽到任意负指数。

</div>

<div data-mb-exercise="ch23-ex05">

设 $F(t)=t^{p-1}$、$G(t)=t^{r-1}$，$p,r>0$。直接计算两个函数的 Laplace 变换，再用卷积恒等式和 Beta 常数核对与 $\mathcal L(F*G)(z)$ 的一致性。

</div>

[查看习题解答](SOLUTIONS.md#第二十三章)
