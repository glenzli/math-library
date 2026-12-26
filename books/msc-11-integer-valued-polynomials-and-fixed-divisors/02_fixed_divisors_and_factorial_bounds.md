# 第二章　从有限样值算出所有取值的最大公因数

多项式 $X^2-X+4$ 的系数最大公因数为 $1$，但它在每个整数处都取偶数值。逐个试值可以猜出共同因子为 $2$，却无法靠有限次试算直接覆盖整个整数轴。上一章的 Newton 基把任意取值写成有限样值的整数线性组合。本章用它计算共同因子，再问一个本原的 $d$ 次多项式最多能让每个取值都带上多大的公共除数。

## 2.1 固定除数就是 Newton 系数的最大公因数

对 $f\in\operatorname{Int}(\mathbb Z)$，定义**固定除数** $\operatorname{fd}(f)$ 为整数理想
$$
\big(f(n):n\in\mathbb Z\big)\subseteq\mathbb Z
$$
的唯一非负生成元。若 $f\ne0$，至少有一个整数处的值非零，故这个生成元为正，是所有取值绝对值的最大公因数。规定 $\operatorname{fd}(0)=0$。取值可以有正有负，也可以包含零。对 $m\ge1$，每个 $f(n)$ 都被 $m$ 整除，恰当且仅当 $m\mid\operatorname{fd}(f)$。这也等价于 $f/m\in\operatorname{Int}(\mathbb Z)$。

**定理 2.1（有限样值和固定除数）。** 设 $f\in\operatorname{Int}(\mathbb Z)$ 次数至多 $d$，$s\in\mathbb Z$，记 $a_j=(\Delta^j f)(s)$。则
$$
\operatorname{fd}(f)
=\gcd\big(f(s),f(s+1),\ldots,f(s+d)\big)
=\gcd(a_0,\ldots,a_d).
\tag{2.1}
$$
所有最大公因数按非负值理解，一列全零的最大公因数为 $0$。

**证明。** 记 $I$ 为全部取值生成的理想，$J$ 为列出的有限样值生成的理想，$H$ 为 $a_0,\ldots,a_d$ 生成的理想。显然 $J\subseteq I$。式 (1.3) 把每个 $a_j$ 写成有限样值的整数线性组合，所以 $H\subseteq J$。式 (1.4) 中每个 $B_j(n-s)$ 都是整数，所以对每个 $n\in\mathbb Z$，$f(n)\in H$，即 $I\subseteq H$。三个理想相同，取它们的非负生成元便得结论。

例如对章首的 $f=X^2-X+4$，三个样值为 $4,4,6$，所以 $\operatorname{fd}(f)=2$。相应的 Newton 展开是 $4+2B_2(X)$，也给出同样的最大公因数。这一有限样值公式的经典表述见 [D. Prasad、K. Rajkumar 与 A. S. Reddy，〈A Survey on Fixed Divisors〉，定理 2.1](https://www.numdam.org/item/10.5802/cml.54.pdf#page=4)。

## 2.2 内容与固定除数分别取自系数和取值

对 $f\in\mathbb Z[X]$，定义其**内容** $c(f)$ 为幂基下各系数的非负最大公因数，并置 $c(0)=0$。非零整系数多项式若 $c(f)=1$，称为**本原**。内容整除每个取值，所以 $c(f)\mid\operatorname{fd}(f)$ 对非零 $f$ 成立。若 $a\in\mathbb Z$，由生成的理想整体乘以 $a$，得
$$
\operatorname{fd}(af)=|a|\operatorname{fd}(f).
\tag{2.2}
$$
这也适用于 $a=0$ 或 $f=0$。特别地，非零 $f$ 写成 $c(f)f_0$ 后，$f_0$ 本原且 $\operatorname{fd}(f)=c(f)\operatorname{fd}(f_0)$。章首的多项式就是内容为 $1$、固定除数为 $2$ 的例子。

对非零整值多项式 $f,g$，有 $\operatorname{fd}(f)\operatorname{fd}(g)\mid\operatorname{fd}(fg)$，因为在每个整数处，$f(n)$、$g(n)$ 分别带有各自的固定因子。这个整除可以是严格的。例如 $X$ 与 $X-1$ 的固定除数都是 $1$，而 $(X)(X-1)$ 的所有值为偶数，且在 $2$ 处取值 $2$，故它的固定除数是 $2$。

## 2.3 本原 $d$ 次多项式的固定除数整除 $d!$

**定理 2.2（阶乘界与可取值）。** 若 $f\in\mathbb Z[X]$ 本原且次数为 $d\ge0$，则 $\operatorname{fd}(f)\mid d!$。反过来，对 $d!$ 的每个正约数 $m$，都有一个本原 $d$ 次多项式的固定除数为 $m$。

**证明。** 设 $b=\operatorname{fd}(f)>0$，则 $f/b\in\operatorname{Int}(\mathbb Z)$。按第一章的二项式基把 $f/b$ 展开，其系数都是整数。对 $0\le j\le d$，$d!B_j(X)$ 是整系数多项式，因为 $j!\mid d!$。于是 $d!f/b\in\mathbb Z[X]$，所以 $b$ 整除 $d!$ 乘以 $f$ 的每一个幂基系数。又因为这些系数的最大公因数是 $1$，它们的一个整数线性组合等于 $1$，从而 $b\mid d!$。

令 $P_d(X)=X(X-1)\cdots(X-d+1)$，其中 $P_0=1$。它首一，对每个整数 $n$ 有 $P_d(n)=d!B_d(n)$，且 $P_d(d)=d!$，所以本身的固定除数达到 $d!$。若 $d\ge1$ 且 $m\mid d!$，取
$$
f_m(X)=P_d(X)+m.
$$
它仍为首一 $d$ 次多项式，故本原。它的每个整数取值都被 $m$ 整除，且 $f_m(0)=m$，因此 $\operatorname{fd}(f_m)=m$。当 $d=0$ 时，$0!=1$，取 $f=1$ 即可。

例如 $d=3$ 时，$P_3=X(X-1)(X-2)$ 的固定除数为 $6$，而 $P_3+2$ 的固定除数为 $2$。定理是 Pólya 固定除数定理的整数环情形。参见 [Prasad、Rajkumar 与 Reddy 的综述，定理 2.2](https://www.numdam.org/item/10.5802/cml.54.pdf#page=4)。

## 2.4 逐变量的次数给出一张有限样点网格

令 $f\in\mathbb Q[X_1,\ldots,X_n]$，$n\ge1$，在第 $i$ 个变量的次数至多为 $d_i\ge0$，允许零多项式。整值指 $f(\mathbf x)\in\mathbb Z$ 对所有 $\mathbf x\in\mathbb Z^n$ 成立。对整值 $f$，固定除数仍取全体取值生成理想的非负生成元。对整系数 $f$，内容取全部单项式系数的非负最大公因数，本原仍指内容为 $1$。

**定理 2.3（网格与逐变量阶乘界）。** 对任意 $\mathbf s=(s_1,\ldots,s_n)\in\mathbb Z^n$，令有限样点网格为
$$
\mathcal G=\prod_{i=1}^n\{s_i,s_i+1,\ldots,s_i+d_i\}.
$$
$f$ 整值恰当且仅当它在 $\mathcal G$ 上处处取整数值。此时固定除数等于这些样值的最大公因数。若 $f$ 还是本原整系数多项式，则
$$
\operatorname{fd}(f)\ \bigg|\ \prod_{i=1}^n d_i! .
\tag{2.3}
$$
存在逐变量次数恰为 $d_i$ 的本原多项式达到这个界。

**证明。** 按 $0\le j_i\le d_i$ 取乘积基
$$
B_{\mathbf j}(\mathbf X-\mathbf s)
=\prod_{i=1}^n B_{j_i}(X_i-s_i).
$$
依次在每个变量中作一元展开，系数暂取在其余变量的有理系数多项式环里。由于一元换基只用有理数，其他变量的次数界不变，最终得到唯一的乘积基展开。令 $\Delta_i$ 在第 $i$ 个变量上作前向差分，其他变量保持不动。它们两两交换。用式 (1.2) 对各变量分别提取系数可得，第 $\mathbf j$ 项的系数恰为 $(\Delta_1^{j_1}\cdots\Delta_n^{j_n} f)(\mathbf s)$。

这些系数是网格样值的整数线性组合，因为每个变量均可用式 (1.3)。反过来，所有整数点的值都是这组系数的整数线性组合，因为各个二项式因子在整数点取整数值。因此网格样值为整数恰当且仅当所有整数点的值为整数。整值时，按定理 2.1 同样的理想包含关系，网格样值与所有取值生成同一个理想。

设 $b=\operatorname{fd}(f)$，以及 $M=\prod_i d_i!$。若 $f$ 本原，则 $f\ne0$，网格上的值不可能全为零，否则乘积基的全部系数为零，所以 $b>0$。对整值多项式 $f/b$ 使用乘积基展开，其中各系数为整数。每个基元素的分母 $\prod_i j_i!$ 都整除 $M$，所以 $Mf/b\in\mathbb Z[X_1,\ldots,X_n]$。由本原性，幂基系数的一个整数线性组合仍为 $1$，从而 $b\mid M$。

最后取 $\prod_i P_{d_i}(X_i)$。它在每个变量上有指定的次数，而且最高乘积单项式的系数为 $1$，故本原。它的所有整数取值都被 $M$ 整除，并在 $\mathbf X=(d_1,\ldots,d_n)$ 处取值 $M$。因此它的固定除数等于 $M$，其中 $d_i=0$ 的因子按 $P_0=1$ 处理。

## 习题

[本章题解](SOLUTIONS.md#第二章)

<div data-mb-exercise="ch02-ex01">

**2.1。** 用样点 $-1,0,1$ 求 $f(X)=2X^2+2X+4$ 的固定除数及内容。它们相等吗？写出 $f/4$ 为什么整值。

</div>

<div data-mb-exercise="ch02-ex02">

**2.2。** 判断 $5,6,24$ 中哪些可以是一个本原四次多项式的固定除数。对每个可以出现的值，给出一个具体的首一多项式。

</div>

<div data-mb-exercise="ch02-ex03">

**2.3。** 求 $X$、$X+1$、$X+2$ 各自的固定除数，再求这三者乘积的固定除数。若用相反数替换乘积，固定除数怎样变化？若多项式改为零呢？

</div>

<div data-mb-exercise="ch02-ex04">

**2.4。** 对 $F(X,Y)=X(X-1)Y+3Y(Y-1)$，用 $X=-1,0,1$、$Y=1,2,3$ 的网格求固定除数。再由乘积二项式基核对，并判断 $F$ 是否本原。

</div>

<div data-mb-exercise="ch02-ex05">

**2.5。** 要求整系数多项式在 $X,Y$ 中的次数分别恰为 $3,2$，且本原。判断它的固定除数能否取 $9,12,4$，对可取的值各构造一个例子。

</div>
