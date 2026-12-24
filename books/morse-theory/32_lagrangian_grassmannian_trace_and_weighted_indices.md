# 第三十二章　让 Lagrange 平面在坐标轴间转动，下降方向为什么由符号位置计数

普通 Grassmannian 的迹函数常把临界点放在选中若干坐标轴的位置。对 Lagrange 平面，坐标有另一种限制：在每个复坐标平面里，要决定的是选择实轴或虚轴，不是决定是否放弃这一方向。这个二选一给出一张符号表；然而同样数量的正号，放在前后不同的位置会贡献不同的 Hessian 指标。下面把混合方向的系数算出来，说明为什么位置本身进入计数。

## 32.1 从实平面换成对称酉矩阵

在 $\mathbb C^n$ 取标准 Hermitian 内积，其虚部给标准辛形式。实维 $n$ 的 Lagrange 子空间在实内积下选一组正交单位基，这组基的 Hermitian 内积也恰为单位矩阵。以它们为列组成 $U\in U(n)$，换这样的实基正是右乘 $O(n)$。因此 Lagrange Grassmannian 为 $\Lambda_n=U(n)/O(n)$，也可写成
$$
L=U\mathbb R^n\longmapsto S=UU^{\mathsf T}.
\tag{32.1}
$$
$S$ 对称且酉。反过来，任一对称酉矩阵给出反线性等距对合 $J_S(z)=S\bar z$，因为 $S\bar S=I$。每个 $z$ 可分成 $v+iw$，其中 $v=(z+J_Sz)/2$、$w=(z-J_Sz)/(2i)$ 都是固定向量。固定空间是实维 $n$ 的实形，其 Hermitian 内积取实值，故是 Lagrange 平面。选实正交标架后便将 $S$ 写回 (32.1) 的形式。这也是用对称酉矩阵记录 Maslov 绕数所采用的矩阵模型。

## 32.2 临界条件迫使符号对角化

固定 $A=\operatorname{diag}(a_1,\ldots,a_n)$，$0<a_1<\cdots<a_n$，考察
$$
f(S)=\operatorname{Re}\operatorname{tr}(AS).
$$
对任意斜 Hermitian 矩阵 $K$，曲线 $e^{tK}S e^{tK^{\mathsf T}}$ 在同一空间内，且这些速度张成切空间。方向导数为
$$
df(KS+SK^{\mathsf T})=2\operatorname{Re}\operatorname{tr}(SAK),
$$
其中第二项转置后与第一项相同。实迹配对下，对所有斜 Hermitian 的 $K$ 这个式子消失，当且仅当 $SA$ 为 Hermitian：把 $SA$ 分解为 Hermitian 与斜 Hermitian 两部分，即可分别核对。临界条件写成 $SA=A\bar S$，即 $a_j S_{ij}=a_i\overline{S_{ij}}$。若 $i\ne j$，取绝对值并用权互异知 $S_{ij}=0$；对角项为实数，由酉性必是 $\pm1$。所以临界点恰为
$$
D=\operatorname{diag}(\epsilon_1,\ldots,\epsilon_n),\qquad \epsilon_i\in\{1,-1\}.
$$
在矩阵模型里 $+1$ 对应实轴，$-1$ 对应虚轴。

## 32.3 混合方向由较后的一项决定符号

选对角酉矩阵 $U_0$，使 $U_0U_0^{\mathsf T}=D$（对角元素取 $1$ 或 $i$）。实对称矩阵 $B$ 给临界点附近的坐标 $S(B)=U_0e^{2iB}U_0^{\mathsf T}$；因为斜 Hermitian 矩阵分解为实斜对称与纯虚实对称两部分，后一部分正好提供商空间的全切空间。沿 $B$ 展开指数，有
$$
\begin{aligned}
\left.\frac{d^2}{dt^2}f(S(tB))\right|_{t=0}
&=-4\operatorname{tr}(AD B^2)\\
&=-4\left[\sum_i a_i\epsilon_i B_{ii}^{\,2}
+\sum_{i<j}(a_i\epsilon_i+a_j\epsilon_j)B_{ij}^{\,2}\right].
\end{aligned}
\tag{32.2}
$$
因为 $a_j>a_i>0$，若 $i<j$，后面的和的符号正是 $\epsilon_j$；所有系数均非零。于是 $f$ 是 Morse 函数，指标为
$$
\operatorname{ind}(D)=\sum_{j:\epsilon_j=+1}j.
\tag{32.3}
$$
对一个正号位置 $j$，负方向有对角的一个，以及与它混合的 $j-1$ 个，共 $j$ 个。把所有符号选择加起来，得到临界点计数多项式
$$
\sum_D t^{\operatorname{ind}(D)}=\prod_{j=1}^n(1+t^j).
$$
这个式子先是 Morse 计数，不自动等于任一系数下的 Betti 数。下一章将用镜像对称证明它在模二时恰好没有抵消。

## 习题

<div data-mb-exercise="ch32-ex01">

**练习 32.1。** 在 $n=1$ 时用 (32.1) 参数化 Lagrange 直线，直接算两临界点及其指标，核对 $+1$ 的符号约定。

</div>

<div data-mb-exercise="ch32-ex02">

**练习 32.2。** 为 $n=2$ 的四个符号点列出 Morse 指标；再求 $n=3$ 的指标计数多项式。

</div>

<div data-mb-exercise="ch32-ex03">

**练习 32.3。** 对 $A=\operatorname{diag}(1,2,4)$、$\epsilon=(+,-,+)$，逐项判断 (32.2) 中三条对角与三条非对角平方项的正负，复核总指标。

</div>

<div data-mb-exercise="ch32-ex04">

**练习 32.4。** 若 $n=2$ 且 $A=aI$，说明 $D=\operatorname{diag}(1,-1)$ 的一条混合 Hessian 方向为什么退化。再给出经过 $D$ 的一条临界点曲线。

</div>

<div data-mb-exercise="ch32-ex05">

**练习 32.5。** 证明把所有符号反过来，指数变成 $\dim\Lambda_n-\operatorname{ind}(D)$。将此结论写成指标计数多项式的回文对称。

</div>

[查看本章题解](SOLUTIONS.md#第三十二章)
