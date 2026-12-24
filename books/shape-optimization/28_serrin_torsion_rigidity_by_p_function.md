# 第二十八章　扭转问题的边界通量处处一样，为什么域必是球

第一眼看，图形的各段边界可以同样陡，似乎只说明载荷施加得均匀。但扭转问题早已把载荷设为常数；再要求零边界上的斜率处处相同，就多给了一条很强的信息。本章不需要沿各方向反射区域。只要造一个在边界取常值的次调和量，再用一条积分恒等式算出它的平均，局部的斜率条件便能决定全域的形状。

## 28.1 一个只能向上弯的量

设 $\Omega\subset\mathbb R^n$ 是光滑有界连通开集，$n\ge2$。沿用[扭转刚度](08_torsional_rigidity_and_saint_venant.md)的归一：$u$ 满足
$$
-\Delta u=1\quad\text{在 }\Omega,\qquad
u=0\quad\text{在 }\partial\Omega.
\tag{28.1}
$$
这里以下取光滑解。最大值原理给 $u>0$ 于内部，所以边界外法向导数不为正；记 $q=-\partial_\nu u\ge0$。零边界还保证边界上 $\nabla u=-q\nu$。对方程乘 $u$ 并分部积分，得到 $\int_\Omega |\nabla u|^2=\int_\Omega u$。直接积分方程又得 $\int_{\partial\Omega}q=|\Omega|$。

构造 Weinberger 的辅助量
$$
P=|\nabla u|^2+\frac2n u.
$$
因为 $\nabla\Delta u=0$，对它取 Laplace 算子得到
$$
\Delta P=2\left(|D^2u|^2-\frac1n\right)
         =2\left|D^2u+\frac1n I\right|^2\ge0.
\tag{28.2}
$$
矩阵的范数是 Frobenius 范数，等式用到了 $\operatorname{tr}D^2u=-1$。所以要让 $P$ 恒定，已经不必逐个检查曲率方向：恒定本身就迫使 Hessian 等于 $-I/n$。

## 28.2 Pohozaev 恒等式把平均值拉到边界

任取点 $a\in\mathbb R^n$，令 $X=x-a$，考虑向量场
$$
F=(X\cdot\nabla u)\nabla u-\tfrac12|\nabla u|^2X.
$$
展开散度，其中含 Hessian 的两项抵消，留下
$$
\operatorname{div}F=(X\cdot\nabla u)\Delta u+
\left(1-\frac n2\right)|\nabla u|^2 .
$$
由于 $u=0$ 于边界，$\int_\Omega-X\cdot\nabla u=n\int_\Omega u$；而边界上 $F\cdot\nu=q^2(X\cdot\nu)/2$。带入方程及能量公式，散度定理给出
$$
(n+2)\int_\Omega u\,dx=\int_{\partial\Omega}q^2(x-a)\cdot\nu\,dS .
\tag{28.3}
$$
这条恒等式对每个 $a$ 都成立，并不要求域关于 $a$ 星形。

## 28.3 常通量迫使最大值也是平均值

**定理 28.1（Serrin 扭转刚性）。** 在 (28.1) 的条件下，若 $q^2$ 在整个边界上为常数，则 $\Omega$ 是球。

**证明。** 若该常数是 $c^2$，则 (28.2) 和边界条件给 $P\le c^2$。另一方面，由 (28.3) 及 $\int_{\partial\Omega}(x-a)\cdot\nu=n|\Omega|$，
$$
\int_\Omega P\,dx=\left(1+\frac2n\right)\int_\Omega u\,dx=c^2|\Omega|.
$$
所以连续函数 $P$ 处处为 $c^2$，否则其平均会严格更小。由 (28.2)，Hessian 处处为 $-I/n$。域连通，故积分后可配方成 $u=(R^2-|x-x_0|^2)/(2n)$；因为域内有正值，$R^2>0$。域包含于该函数的正值球，且它的边界全落在这个球的球面上。因此域在正值球里既相对开又相对闭，且非空，只能是整个球。

反过来，半径为 $R$ 的球的解正是上述二次函数，$q=R/n$，故满足常通量。在平面形状优化中，[等面积驻点的边界条件](09_torsion_shape_derivative_and_area_constraint.md)恰是 $q^2$ 常值；所以在这里的光滑连通类里，满足对所有等面积方向的一阶驻点条件的也只有圆盘。下一章保留上述等式中的亏量，不再要求 $q$ 完全恒定。

## 习题

[查看本章题解](SOLUTIONS.md#第二十八章)

<div data-mb-exercise="ch28-ex01">

**练习 28.1。** 在球 $B_R(x_0)$ 上直接求 $u,P$ 与 $q$，再用球坐标核查 (28.3) 两边相等。

</div>

<div data-mb-exercise="ch28-ex02">

**练习 28.2。** 利用 (28.3) 的中心 $a$ 可以任取，证明 $\int_{\partial\Omega}q^2\nu\,dS=0$。这个结论需要 $q$ 常值吗？

</div>

<div data-mb-exercise="ch28-ex03">

**练习 28.3。** 若允许域有若干个互不相接的光滑连通分支，并要求边界上是同一个常通量，判断能得到哪些形状。举一个反例说明连通性不能略去。

</div>

<div data-mb-exercise="ch28-ex04">

**练习 28.4。** 在平面，设扭转刚度对每个光滑的等面积一阶边界速度 $v$ 都具有零导数。由第九章的一阶公式及本章定理推出域的形状。为何只检查某一个拉伸方向不够？

</div>

<div data-mb-exercise="ch28-ex05">

**练习 28.5。** 对半轴长为 $a,b$ 的非圆椭圆，直接在两类轴端比较 $q$，说明为何它虽有显式二次扭转解、却不满足超定条件。

</div>
