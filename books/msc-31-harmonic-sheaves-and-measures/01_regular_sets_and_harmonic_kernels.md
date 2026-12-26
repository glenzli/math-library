# 第一章　边界值的正延拓怎样给出概率核

在区间上指定两个端点的温度，中间点以两段距离为权重给出线性插值。如果先把温度算到两个新的内点，再在这两个内点之间线性插值，结果仍与直接从原端点读数相同。高维区域或图上的边界可以含有很多点，插值权重也可能变成一份分布。要得到这种分布，只需把每个内点的读数看成边值函数的正线性作用，再用相容的局部解法比较内外两次读数。

## 1.1 调和性怎样在开集之间传递

设 $X$ 是非空局部紧度量空间。对每个开集 $U\subseteq X$，指定实向量子空间 $\mathcal H(U)\subseteq C(U,\mathbb R)$。称它为**调和层**，若满足以下限制与局部性条件。

- 当 $V\subseteq U$ 都为开集时，$h\in\mathcal H(U)$ 蕴含 $h|_V\in\mathcal H(V)$。
- 若 $U$ 由开集 $U_i$ 覆盖，且 $h$ 在 $U$ 上的每个限制 $h|_{U_i}$ 都属于 $\mathcal H(U_i)$，则 $h\in\mathcal H(U)$。

第二项所给出的局部连续性也保证 $h$ 在 $U$ 连续。空开集上只取唯一的空函数。本文进一步要求每个非空 $U$ 含有常数函数 $1$，从而含有所有实常数。调和层只描述局部解的相容性。Brelot 型公理还要求正则开集能作为拓扑基，并对连通开集上的递增调和函数列保证极限行为。这两项在第二章的度量图上验证。当前只需孤立地使用给定的正则开集。

对非空开集 $D\subseteq X$，若闭包 $\overline D$ 紧且边界 $\partial D=\overline D\setminus D$ 非空，并满足以下边值条件，就称 $D$ 为**正则开集**。对每个 $g\in C(\partial D,\mathbb R)$，存在唯一 $H_Dg\in C(\overline D,\mathbb R)$，使

$$
(H_Dg)|_D\in\mathcal H(D),\qquad (H_Dg)|_{\partial D}=g.
$$

正则性还要求，当 $g\ge0$ 时，上述唯一的延拓满足 $H_Dg\ge0$。边界是紧集 $\overline D$ 的闭子集，故本章所有边值函数都在紧度量空间上定义。正则性允许 $D$ 不连通，后面讨论 Harnack 收敛时会明确加上连通性。

区间给出一类直接的模型。取 $X=\mathbb R$，令 $\mathcal H(U)$ 为在每个连通分支上仿射的实函数。两个开集上的局部仿射函数若在重叠部分相同，便有相同的斜率与截距。由此，一个连通区间上的局部仿射函数处处有同一斜率，成为一个仿射函数，故调和层的局部性成立。对任意 $a<b$，$D=(a,b)$ 是正则开集，因为其唯一仿射延拓为

$$
(H_D g)(x)=\frac{b-x}{b-a}g(a)+\frac{x-a}{b-a}g(b),\qquad x\in[a,b].
$$

正性来自两个非负权重。

## 1.2 从内点的读数得到调和测度

**定理 1.1（正则开集的调和概率测度）。** 从上述调和层和常数条件出发，若 $D$ 正则，则对每个 $x\in D$ 存在唯一的 Radon 概率测度 $\omega_D^x$，定义在 $\partial D$ 的 Borel 集上，且对任意 $g\in C(\partial D,\mathbb R)$ 有

$$
(H_Dg)(x)=\int_{\partial D}g(\zeta)\,d\omega_D^x(\zeta).
$$

映射 $H_D:C(\partial D,\mathbb R)\to C(\overline D,\mathbb R)$ 是正线性收缩，即 $\|H_Dg\|_{\infty,\overline D}\le\|g\|_{\infty,\partial D}$。

**证明。** 调和函数组成向量空间，由延拓唯一性，线性组合的延拓恰是延拓的线性组合。正性在正则开集的定义中给出。由常数条件和唯一性，$H_D1=1$。把边值 $g$ 夹在两个常数 $\pm\|g\|_{\infty,\partial D}$ 之间，再用线性与正性，得到所述收缩。

固定 $x\in D$，令 $L_x(g)=(H_Dg)(x)$，这是 $C(\partial D,\mathbb R)$ 上的正线性泛函。$\partial D$ 紧且可度量，故可用 Riesz–Markov 表示定理，得到唯一有限非负 Radon 测度。其对常数 $1$ 的积分为 $L_x(1)=1$，故确为概率测度。$\square$

对区间 $D=(a,b)$，这份概率就是 $\frac{b-x}{b-a}\delta_a+\frac{x-a}{b-a}\delta_b$，其中 $\delta_p$ 为点质量一。一般情形的边界即使连续，内点读数与边值函数之间仍有同样的概率表示。

## 1.3 随内点移动的 Borel 概率核

称 $\omega_D$ 为从 $D$ 到 $\partial D$ 的**概率核**，若固定 $x\in D$ 时 $\omega_D^x$ 是概率测度，而固定 Borel 集 $E\subseteq\partial D$ 时，$x\mapsto\omega_D^x(E)$ 是 Borel 可测函数。

**引理 1.2（调和测度的核性质）。** 若 $D$ 正则，则 $\omega_D$ 是概率核。对任意有界 Borel 函数 $g:\partial D\to\mathbb R$，$x\mapsto\int g\,d\omega_D^x$ 可测。

**证明。** 对连续 $g$，所给读数等于连续的 $H_Dg$。令 $E$ 为 $\partial D$ 中的相对开集。若 $E$ 的补集非空，取连续函数 $g_n(\zeta)=\min(1,n\operatorname{dist}(\zeta,\partial D\setminus E))$，它们递增到 $\mathbf1_E$。由单调收敛，$\omega_D^x(E)=\sup_n (H_Dg_n)(x)$，因此是 Borel 函数。若 $E=\partial D$，读数恒为一。

对具有可测读数的 Borel 集族，取补与取不交可数并保持可测性，分别由概率恒等式和可数可加性得到。它包含开集，而开集对有限交封闭。由 $\pi$–$\lambda$ 定理，此集合族包含全部 Borel 集。于是对每个有界简单 Borel 函数，线性组合给出可测读数。一般有界 Borel 函数可用此类简单函数一致逼近。测度总质量一，所以积分读数也一致逼近，因而可测。$\square$

## 1.4 嵌套开集的两次读数

**定理 1.3（嵌套调和核的合成）。** 设 $D_1,D_2$ 都正则，且 $\overline{D_1}\subset D_2$。对 $x\in D_1$ 和任意 Borel 集 $E\subseteq\partial D_2$，

$$
\omega_{D_2}^x(E)=\int_{\partial D_1}\omega_{D_2}^y(E)\,d\omega_{D_1}^x(y).
$$

**证明。** 固定 $x$。因 $\partial D_1\subset D_2$，外域的测度 $\omega_{D_2}^y$ 对每个积分点 $y$ 都有定义。由引理 1.2，右式给一个可测的概率读数。把整个右式记为 $M(E)$，它对空集为零、对全集为一。对于不交的 Borel 集列，外域测度的可数可加性与内域积分的单调收敛给出 $M$ 的可数可加性。

先对指标和简单函数使用 $M$ 的定义，再用有界简单函数的一致逼近，可知对连续 $g\in C(\partial D_2,\mathbb R)$，

$$
\int_{\partial D_2} g\,dM
=\int_{\partial D_1}\left(\int_{\partial D_2}g\,d\omega_{D_2}^y\right)d\omega_{D_1}^x(y)
=\int_{\partial D_1}(H_{D_2}g)(y)\,d\omega_{D_1}^x(y).
$$

这里的边值 $g_1=(H_{D_2}g)|_{\partial D_1}$ 连续。由调和层的限制性，$(H_{D_2}g)|_{D_1}$ 调和，而在 $\overline{D_1}$ 连续并取边值 $g_1$。正则延拓唯一性给出它等于 $H_{D_1}g_1$。再由定理 1.1，最后一个积分等于 $(H_{D_2}g)(x)=\int_{\partial D_2}g\,d\omega_{D_2}^x$。两份概率都定义在紧度量空间 $\partial D_2$ 上，有限 Borel 测度在此空间正则，因此由连续测试函数确定，得到 $M=\omega_{D_2}^x$。$\square$

例如取外区间 $(0,4)$、内区间 $(1,3)$，观察点为 $2$。内区间对两个端点各赋概率 $1/2$，外区间从 $1$ 和 $3$ 读到端点 $4$ 的概率分别为 $1/4$ 和 $3/4$。合成读数是 $\frac12\cdot\frac14+\frac12\cdot\frac34=\frac12$，与从 $2$ 直接看右端点一致。下一章把区间的两个端点换为度量图中多个支路的端点。

## 习题

<div data-mb-exercise="harmonic-01-operator-norm">

**1.1　为什么延拓的收缩界恰为一。** 给定正则开集 $D$，求线性算子 $H_D$ 的一致范数算子范数。对固定 $x\in D$，也求泛函 $g\mapsto(H_Dg)(x)$ 的范数。

</div>

<div data-mb-exercise="harmonic-01-nonsymmetric-nesting">

**1.2　在不对称的区间上合成。** 外区间为 $(0,5)$，内区间为 $(1,4)$，观察点为 $2$。求内边界上的两个权重，再经两点的外域测度累计端点 $5$ 的概率，并直接计算核对。

</div>

<div data-mb-exercise="harmonic-01-open-and-closed-readout">

**1.3　开边界片和闭边界片。** 证明对于 $\partial D$ 中的相对开集 $E$，$x\mapsto\omega_D^x(E)$ 下半连续。若 $E$ 相对闭，证明读数上半连续。

</div>

<div data-mb-exercise="harmonic-01-three-nested-domains">

**1.4　三次边界之间的合成。** 设 $D_1,D_2,D_3$ 都正则，且 $\overline{D_1}\subset D_2$、$\overline{D_2}\subset D_3$。对 $x\in D_1$ 与 Borel 集 $E\subseteq\partial D_3$，用迭代积分表达 $\omega_{D_3}^x(E)$，并说明将外两级预先合成所得的结果一致。

</div>

<div data-mb-exercise="harmonic-01-sheaf-without-regularity">

**1.5　只有局部性还缺什么。** 取 $X=\mathbb R$，令 $\mathcal H(U)=C(U,\mathbb R)$ 对每个开集成立。检验这是含常数的调和层，再说明 $D=(0,1)$ 的零边值有多个调和延拓，故 $D$ 不正则。

</div>
