# 第七十六章 q-Pochhammer 积、q-二项式定理与 Euler 级数

普通升阶乘、二项式级数和指数函数在前面的 Gamma 函数与超几何函数章节中反复出现。将等差序列中的递增因子替换为几何序列上的因子，会产生一套相关但不相同的 $q$-特殊函数结构。本章从有限与无限 $q$-Pochhammer 积出发，推导有限 $q$-二项式展开、无限 $q$-二项式定理以及两个 Euler 级数，并证明参数趋于一时如何恢复普通二项式级数。这为下一章的 $q$-Gamma、Jackson 积分及进一步的基本超几何函数奠定基础。

## 76.1 有限与无限乘积

固定实数 $0<q<1$。对复数 $a$ 以及非负整数 $n$，定义

$$
(a;q)_0=1,\qquad (a;q)_n=\prod_{j=0}^{n-1}(1-aq^j),\qquad
(a;q)_\infty=\prod_{j=0}^{\infty}(1-aq^j).
$$

对于任意紧复圆盘 $|a|\le R$，级数 $\sum_j|a|q^j$ 一致收敛，因此无限乘积在此紧集上一致收敛（可用乘积差与 $\prod(1+Rq^j)$ 的统一有界性估计）。于是 $(a;q)_\infty$ 是 $a$ 的整函数。除去显式产生零因子的点 $a=q^{-j}$ 外，乘积非零：在尾部因子充分接近一时，对数级数绝对收敛，前面有限个因子又均非零。

分段乘法给 $(a;q)_{n+m}=(a;q)_n(aq^n;q)_m$，以及 $(a;q)_\infty=(1-a)(aq;q)_\infty$。特别 $(q;q)_n>0$ 单调下降至正值 $(q;q)_\infty$，可作为后续级数的统一分母下界。

## 76.2 有限 q-二项式定理

对整数 $0\le k\le n$ 定义 Gaussian 二项式系数

$$
{n\brack k}_q=\frac{(q;q)_n}{(q;q)_k(q;q)_{n-k}},
$$

其余整数 $k$ 定义为零。当 $1\le k\le n$，由公共分母直接得到 Pascal 变体

$$
{n+1\brack k}_q={n\brack k}_q+q^{n+1-k}{n\brack k-1}_q.
$$

边界 $k=0,n+1$ 也成立。把有限乘积从长度 $n$ 扩展到 $n+1$，并用这一递推归纳得到

$$
\boxed{(z;q)_n=\sum_{k=0}^n(-1)^kq^{k(k-1)/2}{n\brack k}_q z^k.}
$$

若 $q\uparrow1$ 且 $n,k$ 固定，则 $(1-q^j)/(1-q)\to j$，从而二项式系数趋于普通 $\binom nk$，有限展开还原 $(1-z)^n$。也可从另一方向理解递推：Gaussian 系数是带非负整数系数的多项式，且 $q$ 记录了排列或格路径上的某种离散权重；这一解释可由递推直接验证，不需把有理分式当作其唯一形式。

## 76.3 无限 q-二项式定理与 Euler 公式

设

$$
F(z)=\frac{(az;q)_\infty}{(z;q)_\infty},\qquad |z|<1.
$$

分母在单位盘内无零点，故 $F$ 全纯。其乘积恒等式给

$$
(1-z)F(z)=(1-az)F(qz).
$$

令 $F(z)=\sum_{n\ge0}c_nz^n$，$c_0=1$，逐项比较得到

$$
(1-q^n)c_n=(1-aq^{n-1})c_{n-1},\quad n\ge1.
$$

从而得到无限 $q$-二项式定理，

$$
\boxed{\frac{(az;q)_\infty}{(z;q)_\infty}
=\sum_{n=0}^\infty\frac{(a;q)_n}{(q;q)_n}z^n,\qquad |z|<1.}
$$

该级数在任意紧子圆盘绝对一致收敛，亦可由分子积有界、分母统一有正下界直接得到。取 $a=0$，得到 Euler 的第一个级数

$$
\frac1{(z;q)_\infty}=\sum_{n=0}^\infty\frac{z^n}{(q;q)_n},\qquad |z|<1.
$$

另一方面 $E(z)=(z;q)_\infty$ 是整函数，满足 $E(z)=(1-z)E(qz)$。由其 Taylor 系数递推 $(1-q^n)e_n=-q^{n-1}e_{n-1}$，得 Euler 的第二个级数

$$
(z;q)_\infty=\sum_{n=0}^\infty
\frac{(-1)^nq^{n(n-1)/2}}{(q;q)_n}z^n,\qquad z\in\mathbb C.
$$

后一展开因为二次指数衰减而在全平面绝对收敛。两类展开具有不同的收敛域，不能将第一个级数的收敛半径简单套用于第二个。

## 76.4 普通极限与离散权重

当 $x>0$、$a=q^x$ 时，第 $n$ 个系数为

$$
\frac{(q^x;q)_n}{(q;q)_n}=\prod_{j=0}^{n-1}\frac{1-q^{x+j}}{1-q^{j+1}}
\longrightarrow\frac{(x)_n}{n!},
$$

其中 $(x)_n$ 为普通升阶乘。为证明对紧子圆盘可交换 $q\uparrow1$ 与求和，写 $q=e^{-t}$、$t>0$。函数 $(1-e^{-ts})/s=\int_0^t e^{-us}du$ 在 $s>0$ 上非增。若 $x\ge1$，每个上述因子不超过 $(x+j)/(j+1)$；若 $0<x<1$，每个因子不超过一。故全部系数统一由 $(\max(x,1))_n/n!$ 控制。对任意 $0<r<1$，这些主控系数乘 $r^n$ 的级数收敛。于是

$$
\lim_{q\uparrow1}\frac{(q^xz;q)_\infty}{(z;q)_\infty}
=(1-z)^{-x}
$$

在 $|z|\le r<1$ 上一致成立（取在 $z=0$ 为一的解析支）。这表明即使两个无限乘积各自可能出现奇异的极限，它们的适当比值仍有清晰的经典对应。

此外，由 Euler 第一个级数可构造一个简单离散概率分布。若 $0\le z<1$，权重 $w_n=(z;q)_\infty z^n/(q;q)_n$ 非负且总和一。其生成函数为 $(z;q)_\infty/(zs;q)_\infty$（$|zs|<1$），这个例子展示了 $q$-级数作为几何尺度上的归一化离散概率的用途。

## 76.5 习题

<div data-mb-exercise="ch76-ex01">

从乘积定义证明 Gaussian 二项式系数的两个递推式

$$
{n+1\brack k}_q={n\brack k}_q+q^{n+1-k}{n\brack k-1}_q
=q^k{n\brack k}_q+{n\brack k-1}_q.
$$

并验证边界值。

</div>

<div data-mb-exercise="ch76-ex02">

展开 $(z;q)_3$，用有限 $q$-二项式定理核对各项，并说明当 $q\uparrow1$ 时极限为何。

</div>

<div data-mb-exercise="ch76-ex03">

取 $a=q^{-m}$，$m$ 为正整数，证明无限 $q$-二项式级数在第 $m$ 项终止；利用乘积公式给出有限乘积形式并核对最高次项。

</div>

<div data-mb-exercise="ch76-ex04">

使用 $E(z)=(1-z)E(qz)$ 独立推导 Euler 第二个级数，并给出其任意复参数下绝对收敛的理由。

</div>

<div data-mb-exercise="ch76-ex05">

对 $0<z<1$，由正文概率权重 $w_n$ 计算其均值和方差，以收敛级数 $\sum_{j\ge0}zq^j/(1-zq^j)$ 等形式表示。

</div>

[本章习题解答](SOLUTIONS.md#第七十六章)
