# 第二十一章　四维相交的正负，怎样从一个 Pontryagin 数读出

上一章用 Wu 类判断整数自交的奇偶。若允许实系数，交形式还可以分出正方向与负方向，它们的数目之差叫符号差。符号差看似要先算完整的上同调乘法，但在四维，也可从切丛的第一 Pontryagin 类算出。对复曲面，这会变成两个可由正合列计算的陈数。我们会先核对射影平面，再看次数改变时，复曲面的两个陈数与符号差怎样一起变。

## 21.1 两种完全不同的定义给出同一个整数

设 $M$ 为连通、闭、定向的光滑实四维流形。对 $\alpha,\beta\in H^2(M;\mathbb R)$，记
$$
Q_M(\alpha,\beta)=\langle\alpha\smile\beta,[M]\rangle .
$$
这是对称双线性型，Poincaré 对偶使其非退化。令 $b_2^+,b_2^-$ 分别为它的正、负惯性指数，定义符号差 $\sigma(M)=b_2^+-b_2^-$。符号差不区分有多少对正负方向相互抵消，也不是整数交形式的完整分类。把定向反过来，$[M]$ 变号而 $H^2$ 不变，故 $\sigma(\overline M)=-\sigma(M)$。

**定理 21.1（Hirzebruch 符号差定理的四维情形）。** 对上述 $M$，
$$
\sigma(M)=\frac13\langle p_1(TM),[M]\rangle .
\tag{21.1}
$$
**外部输入。** 本章采用 Hirzebruch 符号差定理：一般符号差定理中的 $L$ 类在四维的项为 $p_1/3$。下面的运算证明它如何用于计算，并不是从几个例子反推一般定理。特别地，闭定向四维流形的第一 Pontryagin 数必是三的倍数，但并不说第一 Pontryagin 类本身在任意底空间上都可除以三。

## 21.2 复结构把 Pontryagin 数变成陈数

设 $E$ 为复二平面丛。它的实化再复化等于 $E\oplus\overline E$。分裂原理给 $c_1(\overline E)=-c_1(E)$、$c_2(\overline E)=c_2(E)$。乘总陈类，得
$$
p_1(E_{\mathbb R})=-c_2(E\oplus\overline E)=c_1(E)^2-2c_2(E).
\tag{21.2}
$$
对紧致无边界复曲面 $X$ 用复定向。以下把 $\langle c_1(TX)^2,[X]\rangle$ 简记为 $c_1^2[X]$，并同样简记 $c_2[X]$。顶陈类等于复定向下的实欧拉类，因此 $c_2[X]=\chi(X)$。于是
$$
3\sigma(X)=c_1^2[X]-2c_2[X]=c_1^2[X]-2\chi(X).
\tag{21.3}
$$
这里一个复曲面是实四维，不是复曲线。若反转其定向，式（21.1）仍然成立，但（21.3）右边的 $\chi$ 写法在本章只用于复定向。

**例。** 在 $\mathbb{CP}^2$ 中，令 $h=c_1(\mathcal O(1))$，$\langle h^2,[\mathbb{CP}^2]\rangle=1$。Euler 正合列给 $c(T\mathbb{CP}^2)=(1+h)^3$，故 $c_1^2[\mathbb{CP}^2]=9$、$c_2[\mathbb{CP}^2]=3$，算得符号差为一。直接看交形式，唯一一条实生成元 $h$ 的平方为正，结果相同。

## 21.3 一个次数同时控制 Euler 数、符号差和自旋障碍

设 $X_d\subset\mathbb{CP}^3$ 是光滑的 $d$ 次超曲面，$d\ge1$。令 $h$ 仍表示超平面类的限制。正常丛为 $\mathcal O(d)|_{X_d}$：定义它的截面沿 $X_d$ 的微分把正常方向同该线丛相认。由切丛—正常丛正合列和射影空间的 Euler 正合列，截到复次数二，
$$
c(TX_d)=\frac{(1+h)^4}{1+dh}
=1+(4-d)h+(6-4d+d^2)h^2 .
$$
又 $X_d$ 的对偶类在环境空间中为 $dh$，故 $\int_{X_d}h^2=d$。代入（21.3）得到
$$
\chi(X_d)=d(d^2-4d+6),\qquad
\sigma(X_d)=\frac{d(4-d^2)}3 .
\tag{21.4}
$$
例如四次曲面的 $c_1$ 为零、Euler 数为二十四、符号差为负十六。在此计算中无需先知道它的交形式所有元素，更不必先假定它是某个给定拓扑型号。

若两块闭定向四维流形沿三球面作定向连通和，交形式是两份交形式的正交和。理由是 Mayer–Vietoris 从 $H^1(\mathbb S^3)=H^2(\mathbb S^3)=0$ 给出二阶上同调的直和；切去球前，可将每个二阶类用在球附近为零的闭形式代表（局部原始形式乘截断函数再减其微分）。来自不同侧的乘积积分为零，每侧内部的积分保持不变。于是符号差相加，再由（21.1）得第一 Pontryagin 数也相加。

## 习题

<div data-mb-exercise="ch21-ex01">

**练习 21.1。** 分别从交形式和 Pontryagin 数计算 $\overline{\mathbb{CP}}^{\,2}$ 的符号差。反转定向时，切丛的第一 Pontryagin 类本身是否改变？

</div>

<div data-mb-exercise="ch21-ex02">

**练习 21.2。** 令 $X=C_g\times C_h$ 为亏格分别是 $g,h$ 的两条紧 Riemann 曲线的乘积。从切丛的直和分解算出 $c_1^2[X],c_2[X],\sigma(X)$。

</div>

<div data-mb-exercise="ch21-ex03">

**练习 21.3。** 对 $\mathbb{CP}^3$ 内光滑二次、三次曲面分别算出两个陈数和符号差。为什么第一 Pontryagin 数可为负？

</div>

<div data-mb-exercise="ch21-ex04">

**练习 21.4。** 用 $w_2(TX_d)\equiv c_1(TX_d)\pmod2$ 和式 $\int_{X_d}h^2=d$，判断 $X_d$ 何时是自旋的。不要不加说明就假定 $h$ 在模二上一定非零。

</div>

<div data-mb-exercise="ch21-ex05">

**练习 21.5。** 对 $r$ 个正定向 $\mathbb{CP}^2$ 和 $s$ 个反定向副本的连通和（$r+s\ge1$），求符号差、第一 Pontryagin 数。当 $r=s=1$ 时，第一 Pontryagin 数为零能否推出切丛平凡？

</div>

[本章习题解答](SOLUTIONS.md#第二十一章)
