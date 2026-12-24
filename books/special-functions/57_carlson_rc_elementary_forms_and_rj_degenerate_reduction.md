# 第五十七章　Carlson 退化对称积分的初等公式

一般的三个不同参数的对称积分与椭圆函数有关，但当其中两个参数完全相同时，第一类对称积分可以退化为初等函数，并成为研究特殊情形的有力工具。由于另有一个有理分母的第三类对称积分在相邻参数重合时会出现看似不定的差商，我们还需要说明如何把这类差商转换为严格的导数或积分，而不只是做近似相减。下面计算退化的 $R_C$、它的微分和若干 $R_D,R_J$ 化简，给出参数重合时的边界值与误差估计。

## 57.1 具有两个等参数的 $R_C$

定义 $R_C(x,y)=R_F(x,y,y)$，其中 $x\ge0$、$y>0$。由积分定义

$$
R_C(x,y)=\frac12\int_0^\infty\frac{dt}{(t+y)\sqrt{t+x}}.
$$

取 $u=\sqrt{t+x}$，则 $dt=2u\,du$。当 $x=0$ 时可在开区间换元并取极限。得

$$
R_C(x,y)=\int_{\sqrt x}^\infty\frac{du}{u^2+y-x}.
$$

按 $x,y$ 大小关系分三类，全部取实支：

- 当 $y>x$，写 $d=y-x>0$，则

$$
R_C(x,y)=\frac1{\sqrt d}\left(\frac\pi2-\arctan\frac{\sqrt x}{\sqrt d}\right).
$$

- 当 $y=x>0$，直接积分 $u^{-2}$ 得 $R_C(x,x)=x^{-1/2}$。
- 当 $0<y<x$，令 $d=x-y$，则 $\sqrt d<\sqrt x$，分母在积分区间内非零；由部分分式得到

$$
R_C(x,y)=\frac1{2\sqrt d}\log\frac{\sqrt x+\sqrt d}{\sqrt x-\sqrt d}
=\frac1{\sqrt d}\operatorname{artanh}\sqrt{\frac d x}.
$$

最后一个反双曲正切的参数严格小于一，所以仍然是实数。两种异参数的表达式都与等参数值连续衔接。例如 $x>0$ 固定，$y\to x$ 时，由原积分的支配收敛可直接得 $R_C(x,y)\to R_C(x,x)$，也可由初等函数的小变量极限验证。特别 $R_C(0,y)=\pi/(2\sqrt y)$。

## 57.2 沿重复参数微分与第二类积分

对 $x\ge0$、$y>0$，在 $y$ 的紧正邻域内，积分微分合法，因为 $\sqrt{t+x}^{-1}$ 在最坏情形 $x=0$ 时为可积的 $t^{-1/2}$ 型，而无穷远导数核按 $t^{-5/2}$ 衰减。由定义微分给

$$
\partial_y R_C(x,y)=-\frac12\int_0^\infty
\frac{dt}{(t+y)^2\sqrt{t+x}}
=-\frac13R_D(x,y,y).
$$

对 $y\ne x$，令 $d=y-x$、$a=\sqrt x$。利用

$$
\frac d{du}\frac u{u^2+d}
=\frac{2d}{(u^2+d)^2}-\frac1{u^2+d},
$$

从 $a$ 到无穷远积分，左端边界为 $-a/y$，所以

$$
2d\int_a^\infty\frac{du}{(u^2+d)^2}=R_C(x,y)-a/y.
$$

由 $u$ 换元的导数式或者 $R_D(x,y,y)=3\int_a^\infty (u^2+d)^{-2}du$，得到

$$
R_D(x,y,y)=\frac{3}{2(y-x)}
\left(R_C(x,y)-\frac{\sqrt x}{y}\right)\qquad (y\ne x).
$$

当 $y=x>0$ 时，右侧形式为 $0/0$；应使用积分定义的 $R_D(x,x,x)=x^{-3/2}$，或用连续性取极限。特别地，当 $x=0$、$y>0$，公式给

$$
R_D(0,y,y)=\frac{3\pi}{4y^{3/2}}.
$$

## 57.3 第三类积分的重复平方根因子

设 $x\ge0$、$y,q>0$。第三类积分在第二和第三平方根参数相同时为

$$
R_J(x,y,y,q)=\frac32\int_0^\infty
\frac{dt}{(t+q)(t+y)\sqrt{t+x}}.
$$

若 $q\ne y$，有精确的部分分式关系

$$
\frac1{(t+y)(t+q)}
=\frac{1/(t+y)-1/(t+q)}{q-y},
$$

所以

$$
R_J(x,y,y,q)=\frac{3}{q-y}\bigl(R_C(x,y)-R_C(x,q)\bigr).
$$

由于 $R_C$ 对第二参数可微，令 $q\to y$ 得 $-3\partial_yR_C(x,y)=R_D(x,y,y)$，与 $R_J(x,y,y,y)=R_D(x,y,y)$ 的定义吻合。若 $q$ 很接近 $y$，直接计算两个相近的 $R_C$ 并相减易丢失数值精度。此时可用导数值作近似，并给出如下误差证书。

从积分中减去 $R_D$ 的核，

$$
R_J(x,y,y,q)-R_D(x,y,y)
=\frac32(y-q)\int_0^\infty
\frac{dt}{(t+y)^2(t+q)\sqrt{t+x}}.
$$

所以

$$
|R_J(x,y,y,q)-R_D(x,y,y)|
\le\frac{|q-y|}{q}R_D(x,y,y).
$$

所有参数均在实正范围内，因而该估计使用正积分和 $(t+q)^{-1}\le q^{-1}$ 即得到，且不需要计算小差商。它还揭示了单调方向：$q>y$ 时 $R_J<R_D$，$q<y$ 时 $R_J>R_D$。在 $q\to y$ 的过程中，逼近误差相对 $R_D$ 至多按 $|q-y|/q$ 线性下降。

## 57.4 近重合的稳定展开

当 $x>0$，令 $\delta=(y-x)/x$，通过 $u=\sqrt{x}\,v$ 可得

$$
R_C(x,y)=x^{-1/2}\int_1^\infty \frac{dv}{v^2+\delta}.
$$

对 $|\delta|<1$，利用几何展开

$$
\frac1{v^2+\delta}=\sum_{k=0}^\infty(-\delta)^k v^{-2k-2},
$$

绝对值之和的积分被 $(1-|\delta|)^{-1}v^{-2}$ 控制，所以逐项积分得

$$
R_C(x,y)=x^{-1/2}\sum_{k=0}^\infty\frac{(-\delta)^k}{2k+1}.
$$

截取前 $K$ 项的误差从几何级数余项直接得到

$$
\left|R_C(x,y)-x^{-1/2}\sum_{k=0}^{K-1}\frac{(-\delta)^k}{2k+1}\right|
\le x^{-1/2}\frac{|\delta|^K}{(2K+1)(1-|\delta|)}.
$$

该展开尤其适用于 $y$ 接近 $x$，避免在初等公式里把两个接近的量相减。另外，从第二类积分的 $u$ 换元式可得

$$
R_D(x,y,y)=3x^{-3/2}\int_1^\infty(v^2+\delta)^{-2}dv
=3x^{-3/2}\sum_{k=0}^\infty\frac{(k+1)(-\delta)^k}{2k+3}.
$$

级数对 $|\delta|\le r<1$ 一致绝对受控，因而也可以从上一条 $R_C$ 公式的积分微分得到同样结果。零阶系数为一，恢复等参数值 $x^{-3/2}$。这些公式只处理具有重复平方根参数的退化情形；没有推导一般四参数 $R_J$ 的倍换算法。

## 57.5 习题

<div data-mb-exercise="ch57-ex01">

从 $u=\sqrt{t+x}$ 的换元出发，分别推导 $R_C$ 在 $y>x$、$y=x$、$y<x$ 三种情况下的初等公式，并核对 $R_C(0,y)$。

</div>

<div data-mb-exercise="ch57-ex02">

证明 $\partial_y R_C=-R_D/3$（注意 $R_D$ 的重复参数），并利用 $u/(u^2+y-x)$ 的导数求出非相等参数的 $R_D(x,y,y)$。验证 $x=0$ 时的值。

</div>

<div data-mb-exercise="ch57-ex03">

独立用部分分式证明 $R_J(x,y,y,q)$ 的两个 $R_C$ 差商公式；求 $q\to y$ 的极限并核对其符号和因子。

</div>

<div data-mb-exercise="ch57-ex04">

令 $q=y(1+\epsilon)$、$|\epsilon|\le1/10$。证明用 $R_D(x,y,y)$ 近似 $R_J(x,y,y,q)$ 时，相对于 $R_D$ 的误差不超过 $|\epsilon|/(1-|\epsilon|)$，并说明误差方向。

</div>

<div data-mb-exercise="ch57-ex05">

对 $(x,y)=(1,11/10)$，用 57.4 的前三项近似 $R_C$，给出严格截尾误差界。并计算 $R_D(x,y,y)$ 近重合展开的前两项。

</div>

[本章习题解答](SOLUTIONS.md#第五十七章)
