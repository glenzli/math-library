# 第二十四章　沿除子取根：归一覆盖与稳定子

在前一章，把一个加权坐标归一为一时，能看到变换标架留下的有限群。现在换一个问题：保留底概形不变，只在一条指定的除子上记住「这是第几次幂」，能不能把这些局部根缝成同一个几何对象？答案不是逐环找到一个根，而是允许根属于另一条线丛，再记下它的幂与原线丛的标记同构。这样既能在开集上恢复原来的底，也能在根截面消失的位置保留那些普通点坐标没有记录的自同构。

## 24.1　取根的对象有一份标记

令 $X$ 为概形，$L$ 为其上可逆层，$s\in\Gamma(X,L)$，整数 $r\ge1$。定义 $\mathcal X=\sqrt[r]{(L,s)/X}$ 如下：在映射 $f:T\to X$ 上，给出可逆层 $M$、截面 $v\in\Gamma(T,M)$、同构 $\varphi:M^{\otimes r}\xrightarrow{\sim}f^*L$，并要求 $\varphi(v^{\otimes r})=f^*s$。两个对象之间的同构 $\psi:M\to M'$ 必须满足
$$
\psi(v)=v',\qquad \varphi'\circ\psi^{\otimes r}=\varphi.
\tag{24.1}
$$
这些数据对 $T$ 可以拉回；线丛、标记同构和截面的 fppf 下降来自[第十七章](17_effective_descent_of_modules.md)和[第二十二章](22_line_torsors_and_quotient_stack_points.md)，等式也可在忠实平坦覆盖上检验。因此这确实给出一个 fppf 栈。若 $D$ 是有效 Cartier 除子，取 $(L,s)=(\mathcal O_X(D),s_D)$，其中 $s_D$ 的零概形正是 $D$，记为 $\sqrt[r]{(X,D)}$。

这里不要求 $f^*D$ 总为 Cartier 除子。比如 $f$ 完全落在 $D$ 上时，$f^*s$ 可能就是零，而定义仍然有效。全栈上由各对象的线丛、截面和标记下降出通用根，记其线丛为 $\mathcal M$，忘根投影为 $\pi:\mathcal X\to X$。于是 $\mathcal M^{\otimes r}\simeq\pi^*L$，这个同构还带着截面的约束。

## 24.2　根标架给出精确的局部商图

**命题 24.1（根栈的局部表示）。** 若 $X=\operatorname{Spec}A$ 且 $s=a e$，其中 $e$ 是 $L$ 的一份标架，则
$$
B=A[z]/(z^r-a),\qquad
\mathcal X\simeq [\operatorname{Spec}B/\mu_r].
\tag{24.2}
$$
这里 $\mu_r=\operatorname{Spec}A[\zeta]/(\zeta^r-1)$ 左作用于根坐标，几何上写为 $z\mapsto\zeta z$；底坐标不动。

**证明。** 沿用[第二十三章](23_weighted_projective_stack_charts_and_stabilizers.md)的右扭子约定。对 $(M,v,\varphi)$ 取「归一标架」的层 $P$，其截面是满足 $\varphi(m^{\otimes r})=f^*e$ 的标架 $m$。若先任选普通标架，欲归一只须取一个**单位**的 $r$ 次根；方程 $b^r=u$ 所给的代数关于任意底环都是首一、秩为 $r$ 的自由模，且根因 $u$ 为单位也是单位。因此归一标架局部存在，两个归一标架之比唯一落在 $\mu_r$，所以 $P$ 是右 $\mu_r$ 扭子。

在 $P$ 上写 $v=z m$，由标记同构得 $z^r=f^*a$，而把 $m$ 改成 $m\zeta$ 会把 $z$ 变成 $\zeta^{-1}z$。这就是从右扭子到左作用空间的等变映射。反之，从这样的扭子和函数，用标架变换下降 $M$；等变条件使 $z m$ 下降为截面，而群的 $r$ 次幂为一使 $m^{\otimes r}\mapsto e$ 下降为标记。两种构造在给定的归一标架上互为逆，也逐个保持同构；由 fppf 下降互为逆的关系在底上成立。

这也区分了两件事：$Y=\operatorname{Spec}B\to X$ 是有限自由的根方程覆盖；$Y\to\mathcal X$ 是表示商栈的图，任意基变换回一个对象得到归一标架扭子。它们不是同一个映射。如果 $r$ 在底上可逆，扭子局部用导数 $r b^{r-1}$ 可逆来验证是 étale 的；这不意味着 $Y\to X$ 在 $a=0$ 也 étale。

## 24.3　截面消失与无穷小自同构

对任一对象 $(M,v,\varphi)$，其自同构必是线丛乘一个单位 $\lambda$，而 (24.1) 精确给出
$$
\lambda^r=1,\qquad(\lambda-1)v=0 .
\tag{24.3}
$$
这是测试概形上的等式，而不只是几何点集合的描述。若 $s$ 可逆，则由 $v^{\otimes r}=s$ 可知 $v$ 是标架；把标架本身定为 $v$ 后，唯一的根对象由 $s$ 给出，且没有非平凡自同构。所以 $\pi$ 在 $X\setminus D$ 是同构。位于 $D$ 的几何点上，$v=0$，稳定子群概形为 $\mu_r$。对于非约化的测试概形，截面值即使在每个几何点都是零，也未必要用等式 $v=0$ 替换 (24.3)。

局部图的普通函数恰是底环的函数。因为 $B$ 有 $A$ 基 $1,z,\ldots,z^{r-1}$，把函数经作用拉回时给 $z^j$ 乘 $\zeta^j$；$1,\zeta,\ldots,\zeta^{r-1}$ 同样是自由基。不变函数只剩常数系数，所以 $B^{\mu_r}=A$，即便 $r$ 不可逆也是如此。若底域特征 $p$ 且 $r=p$，$\zeta^p-1=(\zeta-1)^p$，这份群概形的几何点只有单位元，却仍有例如在 $k[\eta]/(\eta^2)$ 上的 $1+c\eta$（$c\in k$）。忘掉它们会把除子上的一整份稳定子误当作平凡群。

还有一个相似却不同的栈：只给 $M$ 和 $\varphi$，不要求截面，称为 $L$ 的第 $r$ 次根 gerbe。它 fppf 局部非空（取 $L$ 标架），两个对象局部同构（把标记之差的单位取根）；自同构处处是 $\mu_r$，而不只在 $D$。要有全局对象，等价于 $[L]$ 在 $\operatorname{Pic}(X)$ 中是 $r$ 倍。因此「只忘掉截面」不是一次无损去记号。这里的局部取根也是 fppf Kummer 正合的实质：[Stacks Project 的 Kummer 条目](https://stacks.math.columbia.edu/tag/03PK)给出精确拓扑；根栈的通常定义见 [Cadman，第 2 节](https://www.charlescadman.com/raw/pdf/stacks.pdf)。

## 24.4　权重 $(1,r)$ 正好根化一个点

**例题 24.2。** 加权射影栈 $\mathbf P(1,r)$ 的一个对象是线丛 $M$ 和不同时消失的截面 $v\in M$、$w\in M^{\otimes r}$。两个 $M^{\otimes r}$ 的截面 $(v^{\otimes r},w)$ 同样不同时消失，故由[第二十二章](22_line_torsors_and_quotient_stack_points.md)的普通射影直线描述给出 $f:T\to\mathbf P^1$ 和标记 $M^{\otimes r}\simeq f^*\mathcal O(1)$，把 $v^{\otimes r}$ 送到第一坐标截面。若 $D$ 是该坐标的零点 $[0:1]$，就得到 $\sqrt[r]{(\mathbf P^1,D)}$ 的对象。反方向用标记把第二个坐标截面拉回到 $M^{\otimes r}$ 得到 $w$，原有根 $v$ 不变。两方向在对象、同构和基变换上互逆：
$$
\mathbf P(1,r)\simeq \sqrt[r]{(\mathbf P^1,[0:1])}.
$$
这解释了为何只有一个归一点保有稳定子，并非整条射影直线都带公共的 $\mu_r$。

## 习题

<div data-mb-exercise="ch24-ex01">

**练习 24.1。** 对 $X=\mathbf A^1_k$、$D=\{t=0\}$ 与 $r=3$，写出图 $Y$、群作用、不变环与原点的稳定子，分别处理特征等于和不等于 3 时的几何点读数。

</div>

<div data-mb-exercise="ch24-ex02">

**练习 24.2。** 对 $\mathbf A^1_\mathbb Q$ 上原点的二次根栈，取有理点 $t=2$。根方程覆盖在此处没有有理点；请写出栈对象与归一标架扭子，并证明它没有非平凡自同构。

</div>

<div data-mb-exercise="ch24-ex03">

**练习 24.3。** 令 $k$ 的特征为 2，$T=\operatorname{Spec}k[\eta]/(\eta^2)$。在二次根栈上取映到除子 $t=0$ 的根对象，截面分别选 $v=0$ 与 $v=\eta$，标记均取恒等。判断它们同不同构，并给出后一对象的一族非平凡自同构。

</div>

<div data-mb-exercise="ch24-ex04">

**练习 24.4。** 取 $\mathbf P^1_k$ 上的 $L=\mathcal O(1)$ 与 $r\ge2$。分别判定它的根 gerbe 是否有全局对象、是否局部非空，以及它在 $\mathbf P^1$ 去掉一个有理点后能否与该点的除子根栈同构。

</div>

<div data-mb-exercise="ch24-ex05">

**练习 24.5。** 在一条射影直线上分别对两个不同点 $D_0,D_\infty$ 取 $r$、$s$ 次根，并在底上作纤维积。算出三个几何位置的稳定子；如果把两个点改成同一个点，稳定子怎样变化？

</div>

[查看本章完整题解](SOLUTIONS.md#第二十四章)
