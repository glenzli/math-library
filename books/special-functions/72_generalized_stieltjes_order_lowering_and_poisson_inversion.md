# 第七十二章　广义 Stieltjes 变换的降阶积分与 Poisson 反演

总形状等于一的 Dirichlet 均值可直接从 Cauchy 变换恢复密度，总形状小于一时则需要分数 Abel 反演。现在考虑广义 Stieltjes 变换阶数更大的情形。其复边界的虚部不一定非负，所以不能套用上一章的正分数积分；正确的办法是先把变换阶数降低，然后使用普通 Cauchy 变换。本章建立一般正实阶数之间的 Beta 降阶恒等式。

## 72.1 广义变换与导数升阶

给定实紧区间 $[a,b]$ 上的概率测度 $\mu$，对 $c>0$ 定义

$$
G_c(z)=\int(z-x)^{-c}d\mu(x),\qquad z\in\mathbb C\setminus(-\infty,b].
$$

幂函数使用主值对数。与第70章相同，利用任意紧解析区域内被积函数及导数的一致有界性，$G_c$ 在该区域解析，并且对每个非负整数 $n$，

$$
G_c^{(n)}(z)=(-1)^n(c)_nG_{c+n}(z),
$$

其中 $(c)_n=c(c+1)\cdots(c+n-1)$，空乘积为一。导数把变换阶数升高，反过来适当的半轴积分可以把阶数降低。这里不需要概率测度有密度，单点原子仍完全符合定义。

## 72.2 Beta 降阶算子

设 $B>c>0$。先对正实数 $y>0$，由 $t=yu$ 换元，

$$
\int_0^\infty t^{B-c-1}(y+t)^{-B}dt
=y^{-c}\int_0^\infty u^{B-c-1}(1+u)^{-B}du
=\mathrm B(B-c,c)y^{-c}.
$$

因为 $B-c>0$、$c>0$，零端和无穷端都可积。若 $z>b$ 为实数，对 $y=z-x$ 套用上式，再使用 Tonelli 交换非负积分，有

$$
G_c(z)=\frac{1}{\mathrm B(B-c,c)}\int_0^\infty t^{B-c-1}G_B(z+t)dt.
$$

右侧实际对整个 $\Omega=\mathbb C\setminus(-\infty,b]$ 都有意义并解析。证明：在固定紧集 $K\subset\Omega$ 上，$z+t$ 当 $t\ge0$ 始终属于 $\Omega$。若 $t$ 在固定有界区间内，$(z+t-x)^{-B}$ 与其导数均统一有界，乘 $t^{B-c-1}$ 在零端可积；若 $t$ 充分大，则对所有 $z\in K,x\in[a,b]$，$|z+t-x|\ge t/2$，被积函数模由常数倍 $t^{-c-1}$ 控制，导数的无穷端衰减更快。由积分号内微分定理得解析性。于是由恒等定理，

$$
\boxed{G_c(z)=\frac{\Gamma(B)}{\Gamma(B-c)\Gamma(c)}
\int_0^\infty t^{B-c-1}G_B(z+t)\,dt\qquad(z\in\Omega).}
$$

半轴积分沿实方向平移 $z$，没有跨过分支割线。特别地对非整数阶，不能自行改变幂函数的分支来继续公式。

## 72.3 连续降阶的合成

对 $B>c>a_0>0$，可先降至 $c$，再降至 $a_0$。两次半轴积分的原始积分部分为

$$
\int_0^\infty s^{c-a_0-1}\int_0^\infty t^{B-c-1}G_B(z+s+t)\,dt\,ds.
$$

在实数 $z>b$ 时积分非负，直接由 Tonelli，以 $u=s+t$ 固定合位移，再对 $0<s<u$ 积分。令 $s=uv$，得到

$$
\int_0^u s^{c-a_0-1}(u-s)^{B-c-1}ds
=u^{B-a_0-1}\mathrm B(c-a_0,B-c).
$$

将两次降阶常数相乘并乘刚得到的 Beta 常数，化简为

$$
\frac{\Gamma(c)}{\Gamma(c-a_0)\Gamma(a_0)}
\frac{\Gamma(B)}{\Gamma(B-c)\Gamma(c)}
\frac{\Gamma(c-a_0)\Gamma(B-c)}{\Gamma(B-a_0)}
=\frac{\Gamma(B)}{\Gamma(B-a_0)\Gamma(a_0)}.
$$

这与直接从 $B$ 降到 $a_0$ 完全一致。对一般 $z\in\Omega$，原二重积分也绝对收敛：可用相同的换元估计其模的二重积分，得到 Beta 常数乘以 $\int_0^\infty u^{B-a_0-1}|G_B(z+u)|du<\infty$。因此正实轴的计算可直接延伸，也可利用解析唯一性。

## 72.4 恢复普通变换并反演一般概率

当 $B>1$ 时，取 $c=1$，降阶常数为 $\Gamma(B)/\Gamma(B-1)=B-1$。于是

$$
\boxed{G_1(z)=(B-1)\int_0^\infty t^{B-2}G_B(z+t)dt.}
$$

对上一章的 Dirichlet 均值，$G_B(z)=\prod_i(z-x_i)^{-\beta_i}$ 且 $B=\sum_i\beta_i$，所以其 Cauchy 变换便由这个单变量半轴积分确定。即使某些 $\beta_i\ge1$，只要 $z$ 处于解析区域，上式仍合法。

对于任意 $\eta>0$，从 $G_1$ 的定义直接得

$$
-\frac1\pi\operatorname{Im}G_1(y+i\eta)
=\int\frac{\eta}{\pi((y-x)^2+\eta^2)}d\mu(x).
$$

将右边在实区间 $[l,h]$（$l<h$）积分，再由 Tonelli，核的积分为

$$
\frac1\pi\left[\arctan\frac{h-x}{\eta}-\arctan\frac{l-x}{\eta}\right].
$$

其值在零与一之间，极限为区间内部的一、外部的零及端点的二分之一。因此由支配收敛

$$
\lim_{\eta\downarrow0}\int_l^h-\frac1\pi\operatorname{Im}G_1(y+i\eta)dy
=\mu((l,h))+\frac{\mu(\{l\})+\mu(\{h\})}{2}.
$$

还可以直接恢复原子：对固定实数 $x_0$，

$$
-\eta\operatorname{Im}G_1(x_0+i\eta)
=\int\frac{\eta^2}{(x_0-x)^2+\eta^2}d\mu(x)\longrightarrow \mu(\{x_0\}).
$$

因为该核不超过一且逐点趋于单点的指示函数。这两式结合降阶公式说明：对任意紧支撑概率，即便总形状或某单独形状较大，完整的广义变换也足以通过正则化 Cauchy 反演唯一重构分布。下一章再明确何时可以把 $\eta\downarrow0$ 的极限移到降阶积分内部，以得到直接的密度表达。

## 72.5 习题

<div data-mb-exercise="ch72-ex01">

证明广义 Stieltjes 变换解析及整数次导数升阶公式，明确局部一致主控。

</div>

<div data-mb-exercise="ch72-ex02">

推导 $B>c>0$ 时的 Beta 降阶恒等式，并证明复平面去割线区域内半轴积分解析、绝对收敛。

</div>

<div data-mb-exercise="ch72-ex03">

证明连续两次降阶的合成公式，包括二重积分绝对收敛及 Gamma 常数的化简。

</div>

<div data-mb-exercise="ch72-ex04">

对单点测度 $\delta_a$ 及任意 $B>1$，从降阶积分获得 $G_1(z)$。再由普通 Poisson 核的点态原子公式验证该测度。

</div>

<div data-mb-exercise="ch72-ex05">

证明 Poisson 核的区间反演公式（包括端点的半质量），并说明结合降阶和原子公式如何确定任意紧支撑概率。

</div>

[本章习题解答](SOLUTIONS.md#第七十二章)
