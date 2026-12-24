# 第六十四章　Lagrange 反演与复合幂级数的系数

反函数定理保证一个导数非零的函数在某点附近具有反函数。不过即使我们知道反函数可以写成幂级数，通常仍需逐阶解出它的系数。如果原函数由一个简单的幂级数构成，逐阶复合会使次数之间的递推迅速变复杂。本章引入一个纯代数的系数提取规则，将反函数及其复合函数的任意阶系数化成原函数一次幂运算后的系数。

## 64.1 形式幂级数的反演无需收敛假设

沿用 [第十八章](18_real_power_series_and_interior_calculus.md) 的幂级数记号 $[x^n]F(x)$，这里先在实或复系数的形式幂级数环内运算。所有等式理解为每阶系数相等，而不预设收敛半径。

设 $f(x)=a_1x+a_2x^2+\cdots$，$a_1\ne0$。存在唯一形式幂级数 $g(t)=b_1t+b_2t^2+\cdots$ 使 $f(g(t))=t$。递推证明：一次项给 $b_1=1/a_1$；求第 $n$ 次系数时，新未知 $b_n$ 仅在线性项 $a_1g$ 中出现，其他项只涉及 $b_1,\ldots,b_{n-1}$。因 $a_1\ne0$，可唯一解出 $b_n$。同样构造 $g$ 的复合逆元 $h$；由 $f\circ g=\operatorname{id}$、$g\circ h=\operatorname{id}$ 的结合律知 $h=f$，从而 $g(f(x))=x$。

当 $f(x)=x/\phi(x)$，$\phi(0)\ne0$ 时，该条件等价于

$$
g(t)=t\,\phi(g(t)).
$$

这个写法常直接来自递归方程。若 $\phi$ 在零点附近实解析或复解析，且常数项非零，则 $f$ 也在零点附近解析，导数非零，其解析反函数的 Taylor 系数正是上述唯一形式解；这里使用解析反函数定理，而不是从形式解的存在直接断言收敛。

## 64.2 形式留数的换元规则

允许使用只含有限多个负次幂的形式 Laurent 级数 $A(x)$，记 $\operatorname{Res}_x A=[x^{-1}]A$。这个记号在本章单指系数，不需要复平面积分。任何形式 Laurent 级数的形式导数留数为零，因为只有常数项求导才可能产生指数 $-1$，而该导数为零。

若 $f$ 的一次项非零，则有

$$
\operatorname{Res}_t A(t)=\operatorname{Res}_x A(f(x))f'(x).
$$

证明只需逐个单项式 $A(t)=t^j$ 检查。若 $j\ne-1$，右端为 $(f^{j+1})'/(j+1)$ 的留数，故为零。若 $j=-1$，写 $f(x)=x u(x)$，$u(0)\ne0$，则 $f'/f=1/x+u'/u$，第二项不含负次幂，因此右端留数为一。一般 Laurent 级数可以逐项使用这条结论，因为其负次幂有限，而非负次幂代入一次起始的 $f$ 后不可能产生负一次项，待取系数只涉及有限项。

## 64.3 Lagrange–Bürmann 公式

设 $g$ 是 $f(x)=x/\phi(x)$ 的形式逆，$H$ 为形式幂级数。对 $n\ge1$，利用换元及 $g\circ f=\operatorname{id}$，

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

于是代入 $f^{-n}=x^{-n}\phi(x)^n$，得精确公式

$$
[t^n]H(g(t))=\frac1n[x^{n-1}]H'(x)\phi(x)^n.
$$

特别取 $H(x)=x$ 或 $H(x)=x^k$（$k\ge1$），分别有

$$
[t^n]g(t)=\frac1n[x^{n-1}]\phi(x)^n,\qquad
[t^n]g(t)^k=\frac kn[x^{n-k}]\phi(x)^n.
$$

若 $n<k$，负下标的普通幂级数系数约定为零，恰与 $g$ 从一次项开始而 $g^k$ 从 $k$ 次项开始一致。常数项则直接为 $H(g(0))=H(0)$；公式不能把 $n=0$ 塞进 $1/n$。

## 64.4 两个可直接读出的系数族

若 $g=t(1+g)^p$，其中 $p$ 是正整数，则 $\phi(x)=(1+x)^p$，由二项式定理

$$
[t^n]g(t)^k=\frac kn\binom{pn}{n-k},\qquad n\ge k\ge1.
$$

特别当 $p=2,k=1$，得到 Catalan 系数 $\frac1{n+1}\binom{2n}{n}$（从 $n=1$ 起），由此可以研究解在真实收敛区间中的行为。

另一个例子是 $g=te^g$。此时

$$
[t^n]g(t)=\frac1n[x^{n-1}]e^{nx}
=\frac{n^{n-1}}{n!}.
$$

与上例不同，它的反函数不是代数函数，但仍能完整读出 Taylor 系数。下一章将由这两组系数研究收敛半径、可见的临界点以及为什么两个例子都出现平方根型的奇性。

## 64.5 习题

<div data-mb-exercise="ch64-ex01">

对 $f(x)=a x+b x^2+c x^3+O(x^4)$、$a\ne0$，用逐项复合求形式逆元的前三个系数。

</div>

<div data-mb-exercise="ch64-ex02">

证明形式 Laurent 级数的导数留数为零，并独立验证 $A(t)=t^{-1}$ 时的换元公式。

</div>

<div data-mb-exercise="ch64-ex03">

从形式留数重新推导 $[t^n]g(t)^k$ 的公式，解释 $n<k$ 和 $n=0$ 的处理。

</div>

<div data-mb-exercise="ch64-ex04">

设 $g=t(1+g)^3$，计算 $g(t)$ 的前四个非零系数，并求 $[t^5]g(t)^2$。

</div>

<div data-mb-exercise="ch64-ex05">

取 $g=t e^g$、$H(x)=e^{\beta x}$，$\beta$ 为任意实参数。求 $[t^n]H(g(t))$ 对 $n\ge1$ 的表达式，并核对前两阶。

</div>

[本章习题解答](SOLUTIONS.md#第六十四章)
