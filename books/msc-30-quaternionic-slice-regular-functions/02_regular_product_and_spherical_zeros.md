# 第二章　乘法换一种顺序，零点会走到哪里

常函数 $q\mapsto\mathbf i$ 与恒等函数 $q\mapsto q$ 都是左切片正则函数。把第一个函数逐点乘在第二个前面，得到 $\mathbf i q$，它却在另一张切片上失去正则性。既然每个正则函数都有唯一的右系数展开，乘法可以先作用在系数上。这样得到的乘积仍有切片导数，而一个因子的零点在乘积中会出现在哪里，则由四元数共轭决定。

## 2.1 让乘积保持右系数的形式

沿用[第一章](01_quaternionic_slices_and_power_series.md)的四元数和开球记号。设 $0<R\le\infty$，$f(q)=\sum_{m\ge0}q^ma_m$、$g(q)=\sum_{n\ge0}q^n b_n$ 都在 $B_R$ 上左切片正则。定义其**正则乘积**

$$
(f\star g)(q)=\sum_{k=0}^\infty q^k c_k,
\qquad c_k=\sum_{m=0}^k a_m b_{k-m}.
$$

乘积每项都把 $f$ 的系数放在 $g$ 的系数之前。在 $0<r<R$ 时，$\sum_k r^k|c_k|$ 由 $(\sum_m r^m|a_m|)(\sum_n r^n|b_n|)$ 控制。故级数定义良好，并由定理 1.1 知所得函数左切片正则。系数在第一章已证唯一，乘积也唯一。常函数 $1$ 是单位，零函数和任何函数的乘积为零。结合律来自任意三份系数 $a_m,b_n,d_j$ 的第 $k$ 项均为 $\sum_{m+n+j=k}(a_m b_n)d_j=\sum_{m+n+j=k}a_m(b_n d_j)$，两边都是有限和。

以 $f(q)=\mathbf i$、$g(q)=q$ 为例，$(f\star g)(q)=q\mathbf i$。在 $q=\mathbf j$ 时，正则乘积给出 $-\mathbf k$，逐点乘积给出 $\mathbf k$。这项计算落在右系数约定最简单的一阶情形上。

## 2.2 求值时共轭会移动后一个因子

**定理 2.1（正则乘积的求值公式）。** 设 $f,g$ 为 $B_R$ 上的左切片正则函数。若 $f(q)\ne0$，则

$$
(f\star g)(q)=f(q)g\bigl(f(q)^{-1}qf(q)\bigr).
$$

若 $f(q)=0$，则 $(f\star g)(q)=0$。

**证明。** 由范数的乘法性，$\sum_{m,n}|q|^{m+n}|a_m||b_n|$ 有限，故可将乘积求值按 $n$ 分组，得

$$
(f\star g)(q)=\sum_{n=0}^\infty q^n\left(\sum_{m=0}^\infty q^ma_m\right)b_n
=\sum_{n=0}^\infty q^n f(q)b_n.
$$

它在 $f(q)=0$ 时为零。若 $f(q)\ne0$，令 $u=f(q)$、$p=u^{-1}qu$。范数乘法性给出 $|p|=|q|$，故 $g(p)$ 有定义。对每个非负整数 $n$ 有 $p^n=u^{-1}q^n u$，由此 $q^n f(q)b_n=ug(p)$ 展开中的第 $n$ 项。求和得到求值公式。$\square$

若 $q=x+Iy$，且 $u\ne0$，共轭点 $u^{-1}qu=x+(u^{-1}Iu)y$。因为 $(u^{-1}Iu)^2=-1$，这个变换保留 $x$ 与 $|y|$，所以将同一非实球面上的点移到该球面上。特别地，若 $h$ 的展开系数全是实数，则 $h(q)$ 与 $q$ 可交换。定理给出 $(h\star g)(q)=h(q)g(q)$，在 $h(q)=0$ 时也成立。

## 2.3 同一个球面上能有几个零点

设 $a=x_0+I_0y_0\in B_R$ 非实，选 $y_0>0$，并记

$$
[a]=\{x_0+Iy_0:I\in\mathbb S\}.
$$

这是实四维球内、实部等于 $x_0$ 的一个二球面。第一章的表示公式给出 $f(x_0+Iy_0)=A+IB$，其中 $A,B\in\mathbb H$ 在球面上固定。若 $B=0$，则 $f$ 在该球面恒等于 $A$，因而全部为零或全部非零。若 $B\ne0$，零点方程化为 $I=-AB^{-1}$。它恰有一个解当且仅当 $-AB^{-1}$ 是纯虚单位。于是固定的非实球面上可以没有零点，可以恰有一个零点，也可以处处为零。实点本身是各切片的交点，可直接由实轴上的展开求值。

**例。** 取 $p(q)=q-\mathbf i$、$g(q)=q+\mathbf i$。它们的正则乘积为 $q^2+1$，全部零点恰是 $\mathbb S$。在 $q=\mathbf j$ 时，逐点相乘有 $(\mathbf j-\mathbf i)(\mathbf j+\mathbf i)=-2\mathbf k$，而正则乘积已经为零。更一般地，两个线性因子 $q-a$ 与 $q-\overline a$ 的正则乘积为实系数多项式

$$
\Delta_a(q)=q^2-2x_0q+|a|^2.
$$

由 $\Delta_a(q)=0$ 等价于 $(q-x_0)^2=-y_0^2$，它的零点集就是 $[a]$。于是，可以用从一对共轭点来的二次式辨认整个零球面。

## 2.4 整张零球面何时能除去一个二次因子

**定理 2.2（球面因子）。** 设 $a\in B_R$ 非实，$f:B_R\to\mathbb H$ 左切片正则。$f$ 在 $[a]$ 上恒为零，当且仅当存在左切片正则函数 $h:B_R\to\mathbb H$ 使 $f=\Delta_a\star h$。此时 $h$ 唯一。

**证明。** 若已有因子分解，$\Delta_a$ 的系数为实数，故 $f(q)=\Delta_a(q)h(q)$，于是在 $[a]$ 上为零。

反过来，固定 $J\in\mathbb S$，另选 $L\in\mathbb S$ 与 $J$ 正交。在圆盘 $B_R\cap\mathbb C_J$ 中写 $f_J(z)=F(z)+G(z)L$，其中 $F,G$ 都全纯且取值于 $\mathbb C_J$。令 $z_\pm=x_0\pm Jy_0$。因为 $f(z_\pm)=0$，分解唯一性给出 $F(z_\pm)=G(z_\pm)=0$。两个点互异，$\Delta_a(z)=(z-z_+)(z-z_-)$。分别在 $z_+$、$z_-$ 的小圆盘上，根据 Taylor 展开除去相应的一次因子，另一个因子在该圆盘内非零。因此 $F/\Delta_a$、$G/\Delta_a$ 可延拓为整个切片圆盘的全纯函数。

把这两份商的圆心 Taylor 系数按 $F+GL$ 的方式合在一起，得一个在每个较小闭盘上绝对收敛的右系数级数。定理 1.1 用它构造 $h$。在所选切片上有 $f_J=\Delta_a h_J$。在实轴上这也是 $\Delta_a\star h$ 的值。两边作为 $B_R$ 上的左切片正则函数，由实轴决定同一组系数，故在整个 $B_R$ 上相等。

若 $h_1,h_2$ 都可用，在每个球内实点 $t$ 有 $\Delta_a(t)=(t-x_0)^2+y_0^2>0$，故 $h_1(t)=h_2(t)$。定理 1.1 再由实轴唯一性得 $h_1=h_2$。$\square$

例如 $q^2+1$ 在二球面上的消失可以整体除去，商为常函数 $1$。单个点零点的函数 $q-\mathbf i$ 在同一球面其他点上非零，因而没有这个球面因子。线性因子和球面因子在非交换乘法中负责两类不同的零点结构。

## 习题

<div data-mb-exercise="slice-02-constant-factor">

**2.1　常函数乘上线性函数。** 令 $f(q)=\mathbf i$、$g(q)=q-\mathbf j$。求 $(f\star g)(q)$ 和它的零点，并与逐点乘积比较。用定理 2.1 的共轭公式复核正则乘积的零点。

</div>

<div data-mb-exercise="slice-02-shifted-zero">

**2.2　第二个零点移到了哪里。** 在 $\mathbb H$ 上取 $f(q)=q-\mathbf i$、$g(q)=q-2\mathbf j$。求 $f\star g$ 的全部零点。先用定理 2.1 限定第二个零点所在的球面，再在该球面计算 $A+IB$。

</div>

<div data-mb-exercise="slice-02-quadratic-and-extra-factor">

**2.3　两个共轭因子再乘一个线性因子。** 对 $a\in\mathbb H$ 非实、$b\in\mathbb H$，设 $h=(q-a)\star(q-\overline a)\star(q-b)$，其中每个括号表示相应函数。求 $h$ 的零点集，并分别讨论 $b\in[a]$ 与 $b\notin[a]$。

</div>

<div data-mb-exercise="slice-02-cosh-division">

**2.4　从整函数中除去零球面。** 定义 $f(q)=\sum_{n\ge0}q^{2n}/(2n)!$。证明它在 $\{I\pi/2:I\in\mathbb S\}$ 上恒为零。设 $h$ 是定理 2.2 给出的商，求 $h(I\pi/2)$，其中 $I\in\mathbb S$。

</div>

<div data-mb-exercise="slice-02-star-inverse">

**2.5　由系数构造正则乘法的逆。** 在 $B_1$ 上令 $u(q)=1-q\mathbf i$、$v(q)=\sum_{n\ge0}q^n\mathbf i^n$。直接核对 $u\star v=v\star u=1$，再求 $u(\mathbf j/2)v(\mathbf j/2)$ 的逐点积。

</div>
