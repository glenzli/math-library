# 第六十四章　形式 Lagrange 反演与 Lagrange–Bürmann 公式

Lagrange 反演公式将形式幂级数的复合逆元及其复合函数的系数表示为给定幂级数的幂与导数的系数。本章在形式幂级数环中证明复合逆元存在唯一性、形式留数换元公式及 Lagrange–Bürmann 公式，并区分形式反演与解析反演。

## 64.1　形式幂级数的复合逆元

[第十八章](18_real_power_series_and_interior_calculus.md) 讨论收敛幂级数及其逐项运算。以下在实或复系数的形式幂级数环中运算，记 $[x^n]F(x)$ 为 $F(x)$ 中 $x^n$ 的系数。所有等式理解为每阶系数相等，而不预设收敛半径。复合 $F(G)$ 中内层级数 $G$ 的常数项须为零，此条件保证每阶系数仅依赖有限多项。

设 $f(x)=a_1x+a_2x^2+\cdots$，$a_1\ne0$。存在唯一形式幂级数 $g(t)=b_1t+b_2t^2+\cdots$ 使 $f(g(t))=t$。证明采用系数递推：比较一次项得到 $b_1=1/a_1$；求第 $n$ 次系数时，新未知 $b_n$ 仅在线性项 $a_1g$ 中出现，其他项只涉及 $b_1,\ldots,b_{n-1}$。由于 $a_1\ne0$，可唯一确定 $b_n$。同样构造 $g$ 的复合逆元 $h$；由 $f\circ g=\operatorname{id}$、$g\circ h=\operatorname{id}$ 及复合运算的结合律，$h=(f\circ g)\circ h=f\circ(g\circ h)=f$，从而 $g(f(x))=x$。

当 $f(x)=x/\phi(x)$，$\phi(0)\ne0$ 时，该条件等价于

$$
g(t)=t\,\phi(g(t)).
$$

此表达形式可用于相应的递归方程。若 $\phi$ 在零点附近实解析或复解析，且常数项非零，则 $f$ 也在零点附近解析，导数非零，其解析反函数的 Taylor 级数即为上述唯一形式解；收敛性由解析反函数定理得到，并非形式解存在性的直接推论。

## 64.2　形式 Laurent 级数的留数换元

考虑仅含有限个负次幂的形式 Laurent 级数 $A(x)$，记 $\operatorname{Res}_x A=[x^{-1}]A$。此处留数仅指形式系数，不涉及复积分。任何形式 Laurent 级数的形式导数留数为零，因为形式求导所得 $x^{-1}$ 的系数来自原常数项，其导数为零。

若 $f\in x\mathbb K[[x]]$（$\mathbb K=\mathbb R$ 或 $\mathbb C$）的一次项系数非零，则有

$$
\operatorname{Res}_t A(t)=\operatorname{Res}_x A(f(x))f'(x).
$$

先对单项式 $A(t)=t^j$ 证明。若 $j\ne-1$，右端为 $(f^{j+1})'/(j+1)$ 的留数，故为零。若 $j=-1$，写 $f(x)=x u(x)$，$u(0)\ne0$，则 $f'/f=1/x+u'/u$，第二项不含负次幂，因此右端留数为一。一般 Laurent 级数可以逐项使用这条结论，因为其负次幂有限，而非负次幂代入一次起始的 $f$ 后不可能产生负一次项，故所取系数仅涉及有限项。

## 64.3　Lagrange–Bürmann 系数公式

设 $\phi,H\in\mathbb K[[x]]$，$\phi(0)\ne0$，$g$ 为 $f(x)=x/\phi(x)$ 的形式复合逆。对 $n\ge1$，利用换元及 $g\circ f=\operatorname{id}$，

$$
[t^n]H(g(t))=\operatorname{Res}_t\frac{H(g(t))}{t^{n+1}}
=\operatorname{Res}_x\frac{H(x)f'(x)}{f(x)^{n+1}}.
$$

由乘积的形式导数留数为零，

$$
0=\operatorname{Res}_x(H(x)f(x)^{-n})'
=\operatorname{Res}_x\left(H'(x)f(x)^{-n}
-nH(x)\frac{f'(x)}{f(x)^{n+1}}\right).
$$

于是代入 $f^{-n}=x^{-n}\phi(x)^n$，得到公式

$$
[t^n]H(g(t))=\frac1n[x^{n-1}]H'(x)\phi(x)^n.
$$

分别取 $H(x)=x$ 和 $H(x)=x^k$（$k\ge1$），得

$$
[t^n]g(t)=\frac1n[x^{n-1}]\phi(x)^n,\qquad
[t^n]g(t)^k=\frac kn[x^{n-k}]\phi(x)^n.
$$

若 $n<k$，负下标的普通幂级数系数约定为零，这与 $g$ 的最低次数为一、$g^k$ 的最低次数为 $k$ 一致。常数项则直接为 $H(g(0))=H(0)$；含因子 $1/n$ 的公式仅适用于 $n\ge1$。

## 64.4　Catalan 型与指数型反演系数

若 $g=t(1+g)^p$，其中 $p$ 是正整数，则 $\phi(x)=(1+x)^p$，由二项式定理

$$
[t^n]g(t)^k=\frac kn\binom{pn}{n-k},\qquad n\ge k\ge1.
$$

特别当 $p=2,k=1$，得到 Catalan 系数 $\frac1{n+1}\binom{2n}{n}$（从 $n=1$ 起），为下一章研究解析解的收敛性质提供系数表达式。

再考虑 $g=te^g$。此时

$$
[t^n]g(t)=\frac1n[x^{n-1}]e^{nx}
=\frac{n^{n-1}}{n!}.
$$

这里的原映射为 $f(x)=xe^{-x}$，其局部反函数同样具有显式系数公式。下一章将由这两组系数研究收敛半径、相应的实临界点及平方根型奇性。

## 64.5 习题

<div data-mb-exercise="ch64-ex01">

**习题 64.1（形式复合逆的前三项）。** 对 $f(x)=a x+b x^2+c x^3+O(x^4)$、$a\ne0$（形式记号 $O(x^4)$ 表示属于理想 $x^4\mathbb K[[x]]$），用逐项复合求形式逆元的前三个系数。

</div>

<div data-mb-exercise="ch64-ex02">

**习题 64.2（形式导数留数及换元）。** 证明形式 Laurent 级数的导数留数为零，并独立验证 $A(t)=t^{-1}$ 时的换元公式。

</div>

<div data-mb-exercise="ch64-ex03">

**习题 64.3（复合逆的幂的系数）。** 在 64.3 的假设下，对整数 $k\ge0$ 从形式留数重新推导 $[t^n]g(t)^k$ 的公式，解释 $n<k$ 和 $n=0$ 的处理。

</div>

<div data-mb-exercise="ch64-ex04">

**习题 64.4（三次递归方程的系数）。** 设 $g=t(1+g)^3$，计算 $g(t)$ 的前四个非零系数，并求 $[t^5]g(t)^2$。

</div>

<div data-mb-exercise="ch64-ex05">

**习题 64.5（指数与复合逆的系数）。** 取 $g=t e^g$、$H(x)=e^{\beta x}$，$\beta$ 为任意实参数。求 $[t^n]H(g(t))$ 对 $n\ge1$ 的表达式，并核对前两阶。

</div>

[本章习题解答](SOLUTIONS.md#第六十四章)
