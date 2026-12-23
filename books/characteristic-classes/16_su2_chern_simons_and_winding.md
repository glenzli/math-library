# 第十六章　换一套全局标架，三维积分为什么会变一个整数

在一个三维流形上，四形式必为零，所以不能直接把第八章的第二陈形式拿来积分。上一章传递出的三形式却可以直接积分。问题是，若它从选定的平凡联络出发，换一套全局标架后，所得的实数是不是仍相同？最简单的试验是在三球面上从零连接形式开始，用三球面自身作为一套 $SU(2)$ 标架变换。它确实能让积分改变，而且变化恰是球面映射的次数。我们先把三形式算出来，再求准它的归一化与符号，最后说明取模整数后剩下什么。

## 16.1 平凡参考给出一个局部多项式

在固定全局标架下，令 $A$ 是取值于 $\mathfrak{su}(2)$ 的矩阵一形式，即反 Hermitian 且迹为零，$F_A=dA+A^2$。这对应平凡 $SU(2)$ 丛上的联络。令 $\kappa=1/(8\pi^2)$。参照[第十五章](15_chern_transgression_and_relative_forms.md)，从零连接形式沿 $tA$ 走到 $A$，得到三形式
$$
\operatorname{CS}(A)
=\kappa\operatorname{tr}\left(A\wedge dA+\tfrac23 A^3\right).
\tag{16.1}
$$
确实，路径曲率为 $t\,dA+t^2 A^2$，代入 (15.1) 用 $2\int_0^1 t\,dt=1$ 与 $2\int_0^1 t^2\,dt=2/3$ 即得。由 (15.2)，
$d\operatorname{CS}(A)=\kappa\operatorname{tr}(F_A^2)$，
这里无迹条件使右边就是第八章约定的第二陈形式。

取光滑映射 $g:M\to SU(2)$。按局部标架右乘 $g$ 的约定，新连接形式为
$$
A^g=g^{-1}Ag+g^{-1}dg .
\tag{16.2}
$$
这也可从 $d+A^g=g^{-1}(d+A)g$ 得到，曲率随之按共轭变换。特别地，变换把零连接形式送到 $a=g^{-1}dg$，而非仍送到零；所以即使两份曲率不变，也不能把 $\operatorname{CS}(A)$ 的变换当作“传递的两个端点同时换标架”。

**命题 16.1（三形式的变化）。** 在固定全局标架里，存在全局二形式 $V$，使
$$
\operatorname{CS}(A^g)-\operatorname{CS}(A)
=-\frac1{24\pi^2}\operatorname{tr}\bigl((g^{-1}dg)^3\bigr)+dV.
\tag{16.3}
$$

**证明。** 路径 $0\to A$ 同时作 (16.2) 后变成 $a\to A^g$，并仍是仿射路径；曲率及连接形式的路径导数都按共轭变换，故 $T(a,A^g)=T(0,A)$。由 (15.3) 应用于 $0,a,A^g$，$T(0,A^g)$ 与 $T(0,a)+T(a,A^g)$ 之差为恰当形式。又因 $d(g^{-1})=-g^{-1}(dg)g^{-1}$，有 $da=-a^2$。于是在 (16.1) 中
$$
T(0,a)=\kappa\operatorname{tr}(-a^3+\tfrac23a^3)
=-\frac1{24\pi^2}\operatorname{tr}(a^3).
$$
合起来得 (16.3)。这一步只用了上一章的三角形，而不必手工展开 (16.2) 的所有三次交叉项。

## 16.2 在 $SU(2)$ 上确定积分的单位

用单位四元数识别 $SU(2)$ 与单位三球面。为明确取向，令
$$
E_1=\begin{pmatrix}0&i\\ i&0\end{pmatrix},\qquad
E_2=\begin{pmatrix}0&-1\\1&0\end{pmatrix},\qquad
E_3=\begin{pmatrix}i&0\\0&-i\end{pmatrix}.
$$
以 $(t,x_1,x_2,x_3)\mapsto t I+\sum_{j=1}^3x_j E_j$ 表示这一识别，$t^2+\sum_j x_j^2=1$。取三球面作为此坐标下单位球的边界取向，恒等元处 $(E_1,E_2,E_3)$ 为正向基。

**引理 16.2（群上的归一化三形式）。** 在 $SU(2)$ 上令 $\theta=q^{-1}dq$。则
$$
\Omega=-\frac{1}{24\pi^2}\operatorname{tr}(\theta^3)
=\frac{\operatorname{vol}_{S^3}}{2\pi^2},
\qquad
\int_{SU(2)}\Omega=1 .
$$

**证明。** 直接矩阵相乘给 $E_j^2=-I$，$E_1E_2=E_3$ 及其循环式，交换不同索引得负号。因此在恒等元，$\operatorname{tr}(\theta^3)$ 在 $(E_1,E_2,E_3)$ 上的值是六个置换全都给 $\operatorname{tr}(E_1E_2E_3)=-2$，即 $-12$。$\theta$ 是左不变的，四元数乘以单位四元数也保持圆球度量与取向：它是一个正交变换，且行列式的符号沿连通的单位球面不能从恒等元的正号改变。故两个三形式之比在全群相同，由恒等元的值确定为 $1/(2\pi^2)$。圆球体积为 $4\pi\int_0^\pi\sin^2 u\,du=2\pi^2$，归一化积分恰好为一。

## 16.3 次数是标架变化看得见的那一项

**定理 16.3（闭三维底空间的变换量）。** 若 $M$ 是紧、连通、定向且无边界的三维流形，则
$$
\int_M\operatorname{CS}(A^g)-\int_M\operatorname{CS}(A)
=\deg(g:M\to SU(2)).
\tag{16.4}
$$
因此积分在 $\mathbb R/\mathbb Z$ 中的类不依赖全局 $SU(2)$ 标架。

**证明。** 对 (16.3) 积分，恰当项在闭流形上消失；剩下的三形式是 $g^*\Omega$。由映射度与顶维积分的配对公式，$\int_M g^*\Omega=\deg(g)\int_{SU(2)}\Omega=\deg(g)$。这里的 $\deg(g)$ 使用刚才明确的群取向；若将作用约定改为用 $g^{-1}$ 右乘标架，右边也应换成相应映射的次数。取模整数后换标架产生的差为零。

例如在同一个三球面上，$A=0$，取 $g$ 为这套识别下的恒等映射，则 $A^g=g^{-1}dg$。两者都平坦，但在全局标架所写的积分分别为零与一。因此积分作为实数并不只由曲率决定。这里只证明了平凡 $SU(2)$ 丛上的闭三流形版本；有边界时 $dV$ 留下边界项，非平凡丛的定义也不能只套一个全局矩阵多项式。更一般的处理可看 [Freed 的经典 Chern–Simons 论文](https://arxiv.org/abs/hep-th/9206021)。

## 习题

<div data-mb-exercise="ch16-ex01">

**练习 16.1。** 在 $SU(2)$ 上取 $a=q^{-1}dq$。对常数 $h\in\mathbb R$，求连接形式 $A_h=h a$ 的曲率与 $\int\operatorname{CS}(A_h)$。特别比较 $h=0,1/2,1$，说明一般的连接形式并没有整数积分。

</div>

<div data-mb-exercise="ch16-ex02">

**练习 16.2。** 用四元数坐标计算求逆映射 $q\mapsto q^{-1}$ 的度，并比较它与左乘任一固定单位四元数的度。分别给出从 $A=0$ 出发作这两类变换所产生的积分。

</div>

<div data-mb-exercise="ch16-ex03">

**练习 16.3。** 若 $g:M\to SU(2)$ 的像包含于对角圆 $\{\operatorname{diag}(z,\bar z):|z|=1\}$，证明 (16.3) 的三次项逐点为零。即使 $z:M\to S^1$ 没有全局实角度，为什么论证仍成立？

</div>

<div data-mb-exercise="ch16-ex04">

**练习 16.4。** 对同一个定向闭三流形上的两个映射 $g,h:M\to SU(2)$，用 (16.2) 与定理 16.3 证明逐点乘积满足 $\deg(gh)=\deg(g)+\deg(h)$。再求 $\deg(g^{-1})$；要求核对变换合成的次序。

</div>

<div data-mb-exercise="ch16-ex05">

**练习 16.5。** 在 $[0,1]\times M$ 上使用连接矩阵 $\widehat A=t\,g^{-1}dg$，无 $dt$ 分量，取乘积取向为 $dt$ 在先。直接积分 $\kappa\operatorname{tr}(\widehat F^2)$，核对它等于 $\deg(g)$。为什么即使两端曲率都为零，这个四维积分仍能非零？

</div>

[查看本章题解](SOLUTIONS.md#第十六章)
