# 第四十一章　Gauss 和经过有限域扩张为何只多一个幂：多项式的 Euler 积

在 $\mathbb F_p$ 上已经算出 Gauss 和以后，若把求和扩大到 $\mathbb F_{p^n}$，表面上需要遍历完全不同的域元素。可是通过范数传递乘法特征标、通过迹传递加法特征标时，一个扩域元素实际留下的信息，恰好是它各共轭根的积与和。这两个数正是最小多项式的常数项和次高项。于是可以改在所有首一多项式上求具有乘法性的权重：次数大于一时，独立的次高项令加法权重全部抵消；另一方面，唯一分解又把同一个形式级数分成不可约多项式的 Euler 积。比较两个表达式，就能精确算出每一级扩域的 Gauss 和。

## 41.1 有限域的迹、范数与提升

设 $p$ 为素数，$\mathbb F_{p^n}$ 是 $X^{p^n}-X$ 的根构成的域。对其中的元素 $a$，
$$
 \operatorname{Tr}_n(a)=a+a^p+\dots+a^{p^{n-1}},\qquad
 \operatorname{N}_n(a)=a^{1+p+\dots+p^{n-1}}.
$$
二者都被 $p$ 次幂 Frobenius 固定，故取值于 $\mathbb F_p$。迹为 $\mathbb F_p$ 线性映射，且非零：作为 $a$ 的多项式，其次数为 $p^{n-1}<p^n$，不能在域的所有元素上消失。因此迹满射到 $\mathbb F_p$。范数在非零乘法群上同样满射：循环群的阶为 $p^n-1$，取指数 $(p^n-1)/(p-1)$ 的幂，所得像的阶恰为 $p-1$。

设 $\chi$ 为 $\mathbb F_p$ 的乘法特征标，$\psi$ 为非平凡加法特征标。零处的乘法约定与[之前的 Gauss 和](37_finite_field_gauss_sums_and_quadratic_completion.md)相同。在扩域定义提升 $\chi_n=\chi\circ\operatorname{N}_n$ 与 $\psi_n=\psi\circ\operatorname{Tr}_n$，记
$$
 G_n=\sum_{a\in\mathbb F_{p^n}^\times}
             \chi(\operatorname{N}_n(a))\,\psi(\operatorname{Tr}_n(a)).
$$
由于迹、范数满射，$\psi_n$ 非平凡，而当 $\chi$ 非平凡时 $\chi_n$ 仍非平凡。这里的提升特指这两种复合，不是任取一个扩域特征标。

## 41.2 具有乘法性的多项式权重

对首一多项式 $f=X^d+c_{d-1}X^{d-1}+\dots+c_0$（$d\ge1,c_0\ne0$），在代数闭包中计重数的全部根的积与和分别为 $(-1)^dc_0$、$-c_{d-1}$。定义
$$
 w(f)=\chi((-1)^dc_0)\psi(-c_{d-1}),\qquad w(1)=1 .
$$
根集合在多项式相乘时合并，积相乘、和相加。因此 $w(fg)=w(f)w(g)$。

对所有具有非零常数项的首一多项式，构造形式级数
$$
 E(T)=\sum_f w(f)T^{\deg f}.
$$
一次多项式可写成 $X-a$（$a\ne0$），其贡献之和为 $G_1$。当 $d\ge2$ 时，常数项 $c_0$ 与次高项 $c_{d-1}$ 是不同且独立的系数。固定常数项和其他系数，对次高项求和有 $\sum_{b\in\mathbb F_p}\psi(-b)=0$。于是所有较高次项都消失，得到
$$
 E(T)=1+G_1T.
$$

另一方面，由多项式环的唯一分解，每个上述首一多项式是首一不可约多项式 $P\ne X$ 的唯一幂乘积。权重乘法性给出形式 Euler 积
$$
 E(T)=\prod_{P\ne X\ {\rm irreducible}}
      (1-w(P)T^{\deg P})^{-1}.
$$
每个固定次数的系数只用到有限多个不可约多项式，因此不需要复变收敛条件。

## 41.3 比较形式对数：Hasse–Davenport 提升公式

**定理。** 对每个正整数 $n$，上述范数、迹提升得到的 Gauss 和满足
$$
 G_n=(-1)^{n-1}G_1^n.
$$

**证明。** 对 Euler 积取形式对数，使用 $-\log(1-z)=\sum_{k\ge1}z^k/k$，有
$$
 \log E(T)=\sum_{n\ge1}\frac{T^n}{n}
       \sum_{d\mid n}d\sum_{\substack{P\ne X\ {\rm irreducible}\\\deg P=d}}
                         w(P)^{n/d}.
$$
这组系数中的内和恰是 $G_n$。确实，任何非零 $a\in\mathbb F_{p^n}$ 的最小多项式次数 $d$ 是其 Frobenius 轨道的长度，所以 $d\mid n$。反过来次数 $d\mid n$ 的首一不可约多项式有 $d$ 个不同的根，都属于 $\mathbb F_{p^n}$：若 $a$ 是一根，则 $\mathbb F_p(a)$ 有 $p^d$ 个元素，故 $a^{p^d}=a$，而 $d\mid n$ 时 $a^{p^n}=a$。这 $d$ 个根正是其 Frobenius 轨道：若轨道长度 $e<d$，则 $a^{p^e}=a$ 使 $a$ 落在只有 $p^e$ 个元素的域中，与 $\mathbb F_p(a)$ 的大小 $p^d$ 矛盾。

对这样一个根，$p$ 次幂轨道中每个共轭根在扩域迹和范数的计算中均重复 $n/d$ 次。因此迹为最小多项式根和乘 $n/d$，范数为根积的 $n/d$ 次幂；相应的权重就是 $w(P)^{n/d}$。按最小多项式给 $\mathbb F_{p^n}^\times$ 的元素分类，正好得到内和。于是
$$
 \log E(T)=\sum_{n\ge1}G_n T^n/n.
$$
而另一表达式 $E(T)=1+G_1T$ 的形式对数为 $\sum_{n\ge1}(-1)^{n-1}G_1^n T^n/n$。逐项比较即得公式。证毕。

它同时保留了相位和模，而不仅是模平方。例如 $n=2$ 时会出现一个负号；只知道两个域中的 Gauss 和模分别为 $\sqrt p$、$p$ 是不能推出这个符号的。

## 习题

<div data-mb-exercise="ch41-ex01">

对底域元素 $a\in\mathbb F_p$，求 $\operatorname{Tr}_n(a)$ 与 $\operatorname{N}_n(a)$。若 $p\mid n$，为何迹映射仍然非平凡？

</div>

<div data-mb-exercise="ch41-ex02">

显式验证 $w((X-a)(X-b))=w(X-a)w(X-b)$，其中 $a,b$ 为非零底域元素。在所有首一二次多项式上求权重总和，并说明提升公式的 $n=2$ 特例。

</div>

<div data-mb-exercise="ch41-ex03">

取奇素数 $p$ 与二次特征标 $\chi$，求扩域 $\mathbb F_{p^2}$ 上的提升 Gauss 和，用 $\chi(-1)$ 表示，再代入 $p=3$ 。

</div>

<div data-mb-exercise="ch41-ex04">

若底域乘法特征标为平凡者，直接计算底域及扩域的 Gauss 和，并核对提升公式。

</div>

<div data-mb-exercise="ch41-ex05">

从 $\log E$ 的 Euler 积展开，明确写出 $G_2,G_3$ 与次数一、二、三不可约多项式权重的关系。解释为何不可约多项式前面出现次数因子。

</div>
