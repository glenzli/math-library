# 第六十九章　FKN 型稳定性：近一次布尔函数接近常数或单坐标

在上一章，次数恰为一次的布尔函数由相关坐标数界必然最多依赖一个坐标，因此只能为常数或者带符号的单坐标函数。若一个布尔函数的 Fourier 质量并非严格集中于一次及以下，而只是高次质量很小，是否仍然有接近这种简单形式的结论？本章证明 Friedgut–Kalai–Naor（FKN）稳定性的一种有明确常数的版本。关键是在有限次数上把 $L^1$ 缺陷提升为 $L^2$ 缺陷，从而让布尔约束 $f^2=1$ 转化为低次系数间的定量刚性。

## 69.1 一次投影及平方缺陷

设 $f:\Omega_n\to\{-1,1\}$，记

$$
g(x)=a_0+\sum_{i=1}^n a_i x_i,\qquad
a_0=\widehat f(\varnothing),\quad a_i=\widehat f(\{i\}).
$$

即 $g$ 为 $f$ 到次数不超过一的 Fourier 投影。定义高频能量

$$
\varepsilon=\sum_{|S|\ge2}|\widehat f(S)|^2=\|f-g\|_2^2.
$$

由 Parseval，$\|g\|_2^2=A=\sum_{i=0}^n a_i^2=1-\varepsilon$。尽管 $g$ 本身通常不是布尔函数，因为 $f^2=1$，平方缺陷可写成

$$
g^2-1=(g-f)(g+f).
$$

Cauchy–Schwarz 给出

$$
\|g^2-1\|_1\le\|g-f\|_2\|g+f\|_2
\le\sqrt\varepsilon\,(\|g\|_2+\|f\|_2)\le2\sqrt\varepsilon.
$$

在立方体上 $x_i^2=1$，故 $g^2-1$ 是次数不超过二的多项式。第68章维数无关范数比较给

$$
\|g^2-1\|_2\le 3^2\|g^2-1\|_1\le18\sqrt\varepsilon.
$$

因此 $\|g^2-1\|_2^2\le324\varepsilon$。这一步之所以可以成立，是因为平方缺陷仍然低次；若直接对原高频误差使用固定次数的范数比较，则一般没有根据。

## 69.2 系数配对能量迫使单系数集中

直接展开 $g^2-1$，得

$$
g^2-1=(A-1)+2a_0\sum_{i=1}^n a_i x_i
+2\sum_{1\le i<j\le n}a_i a_j x_i x_j.
$$

各类 Fourier 字符正交，于是

$$
\|g^2-1\|_2^2=(A-1)^2+4\sum_{0\le i<j\le n}a_i^2a_j^2.
$$

结合上节，

$$
\sum_{0\le i<j\le n}a_i^2a_j^2\le81\varepsilon.
$$

如果 $A>0$，取 $m=\max_{0\le i\le n}a_i^2$。因为 $a_i^4\le m a_i^2$，有 $\sum_i a_i^4\le mA$。而 $A^2=\sum_i a_i^4+2\sum_{i<j}a_i^2a_j^2$，所以

$$
A^2\le mA+162\varepsilon,\qquad
m\ge A-\frac{162\varepsilon}{A}.
$$

当 $0\le\varepsilon\le1/2$，$A\ge1/2$，从而

$$
m\ge 1-325\varepsilon.
$$

因此，只要 Fourier 高次能量很小，常数系数或某一个一次系数就必须具有几乎全部能量。允许误差常数较大，是因为我们追求的是一个自足、与维数无关且误差与高次能量线性同阶的证明，而非最优化常数。

## 69.3 距离常数或单坐标的线性误差

用 $\chi_0=1$、$\chi_i=x_i$（$i\ge1$）统一表示常数与坐标字符。选指标 $j$ 达到 $m$，并取 $h=\operatorname{sgn}(a_j)\chi_j$（若 $a_j=0$ 随便选符号）。因为 $f,h$ 均为布尔函数，

$$
\mathbb E(fh)=|a_j|,\qquad
\mathbb P(f\ne h)=\frac{1-|a_j|}{2}.
$$

由 $|a_j|\le1$，有 $1-|a_j|\le1-a_j^2=1-m$。代入前面估计，当 $\varepsilon\le1/2$ 得

$$
\mathbb P(f\ne h)\le\frac{325}{2}\varepsilon.
$$

若 $\varepsilon>1/2$，直接取与均值同符号的常数函数，错误概率不超过 $1/2$，当然不超过 $163\varepsilon$。因此在所有情形中，

$$
\boxed{\min_{h\in\{1,-1,x_1,-x_1,\ldots,x_n,-x_n\}}\mathbb P(f\ne h)
\le163\varepsilon.}
$$

这就是 FKN 型稳定性定理的一份明确常数版本。它不仅证明近一次函数有一个较大的一次或常数系数，还给出对实际布尔输出误差的量化。反方向也有简单界：若某个这种 $h$ 的错误概率为 $\delta$，则 $\|f-h\|_2^2=4\delta$。由于 $g$ 是正交投影、$h$ 属于它的目标子空间，

$$
\varepsilon=\|f-g\|_2^2\le\|f-h\|_2^2=4\delta.
$$

于是高次能量和到最接近的常数或单坐标函数的错误概率是同阶的，常数不依赖维数。特别 $\varepsilon=0$ 时得到完全相等。

## 69.4 平衡情形与阶数例子

若 $f$ 平衡，即 $\mathbb E f=a_0=0$，每个常数相关性恰为零。此时对于 $0\le\varepsilon<1/326$，上面的 $m\ge1-325\varepsilon>0$，故最大系数必为某个真正的一次系数 $a_j$（$j\ge1$）。因此存在带符号的单坐标函数与 $f$ 的不一致概率不超过 $325\varepsilon/2$。这说明在均值已经固定为零的应用中，近一次布尔函数实际上接近某个独立坐标。

为了说明线性误差量级不可普遍改善，令 $A_r$ 为前 $r\ge3$ 个坐标全部为正的事件，取 $f_r=1-2\mathbf1_{A_r}$。它与常数一的错误概率为 $\alpha=2^{-r}$，而与常数负一的错误为 $1-\alpha$。对任意 $i\le r$，$a_i=-2\mathbb E(\mathbf1_{A_r}X_i)=-2\alpha$；其余一次系数为零，常数系数是 $1-2\alpha$。因此对于 $r\ge3$，最大绝对低次系数是 $1-2\alpha$，最优常数或单坐标符号的错误概率恰为 $\alpha$。高次能量为

$$
\varepsilon_r=1-(1-2\alpha)^2-r(2\alpha)^2
=4\alpha-4(r+1)\alpha^2.
$$

随着 $r\to\infty$，$\alpha\downarrow0$ 且 $(r+1)\alpha\to0$，所以 $\varepsilon_r/\alpha\to4$。由此可见不能普遍把 $O(\varepsilon)$ 改进成 $o(\varepsilon)$，即使对于这样一个很简单的、几乎常值的函数也不行。

## 69.5 习题

<div data-mb-exercise="ch69-ex01">

对一次 Fourier 投影 $g$，证明 $\|g^2-1\|_1\le2\sqrt\varepsilon$，利用第68章的低次比较把它提升为平方 $L^2$ 缺陷上界。

</div>

<div data-mb-exercise="ch69-ex02">

展开 $g^2-1$ 的 Fourier 系数，推导配对能量 $\sum_{i<j}a_i^2a_j^2$ 的上界。对 $0\le\varepsilon\le1/2$，证明某个低次系数平方至少为 $1-325\varepsilon$。

</div>

<div data-mb-exercise="ch69-ex03">

证明 FKN 型误差上界，处理高次能量较大的情形，并证明反向 $\varepsilon\le4\delta$（其中 $\delta$ 为到任意常数或符号坐标的错误概率）。

</div>

<div data-mb-exercise="ch69-ex04">

在平衡情形证明小高次能量迫使一个真正的一次系数集中，说明何时可排除常数近似者。

</div>

<div data-mb-exercise="ch69-ex05">

对稀疏子立方体反转函数 $f_r=1-2\mathbf1_{A_r}$，计算低次系数、最小布尔近似错误及高次能量，并验证线性误差量级不可统一改成更小阶。

</div>

[本章习题解答](SOLUTIONS.md#第六十九章)
