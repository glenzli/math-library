# 第四十三章　绝对投影常数与 Kadets–Snobar 定理

Hilbert 空间闭子空间上的正交投影为收缩算子。在一般 Banach 空间中，有限维子空间虽然由 Hahn–Banach 定理保证存在有界线性投影，但逐一延拓坐标泛函得到的范数上界依赖子空间的维数。本章引入相对及绝对投影常数，并利用 John 椭球的接触点分解证明 Kadets–Snobar 定理，将通常的线性维数上界改进为维数的平方根。

## 43.1 相对投影常数与绝对投影常数

以下都考虑实 Banach 空间。对于非零有限维子空间 $E\subset X$，称 $P:X\to E$ 为投影，若 $P$ 有界线性且 $P|_E=I_E$。将它看成 $X$ 上的算子时，$P^2=P$。定义
$$
 \lambda(E,X)=\inf_{P|_E=I_E}\|P\|,
 \qquad
 \lambda(E)=\sup_{J:E\hookrightarrow X}\lambda(J(E),X).
 \tag{43.1}
$$
式中的 $J$ 遍历所有把 $E$ 线性等距嵌入某个 Banach 空间 $X$ 的映射。相对投影常数依赖给定超空间；绝对投影常数则对所有包含该等距副本的 Banach 空间取上确界。每个投影保持 $E$ 中任意单位向量，故两个量都至少为一。

**命题 43.1（相对投影常数的可达性）。** 对任意非零有限维 $E\subset X$，有一个投影，其范数恰为 $\lambda(E,X)$。

**证明。** 先取基 $e_1,\dots,e_d$ 与 $E$ 上对偶坐标 $a_1,\dots,a_d$。由 Hahn–Banach 定理将上述坐标泛函延拓到 $X$，从而构造有界投影，故投影范数的下确界为有限值 $\ell$。固定 $M>\ell$。任何范数不超过 $M$ 的投影，均可表示为 $P x=\sum_j a_j(Px)e_j$，其中坐标泛函 $\varphi_j=a_j\circ P$ 的范数不超过 $\|a_j\|M$。

在这 $d$ 个对偶弱星紧球的有限乘积中，对每个 $t$ 满足 $\ell<t<M$，考虑满足以下条件的坐标泛函组： $\varphi_j|_E=a_j$ 和
$$
                  \left\|\sum_j\varphi_j(x)e_j\right\|\le t\|x\|
                         \qquad(x\in X)
$$
对固定 $x$，左侧由有限个弱星连续坐标泛函的取值决定，故相应集合闭；坐标限制条件也确定闭集。由下确界的定义，每个 $t$ 对应的集合均非空，并且随 $t\downarrow\ell$ 递减。由紧性及有限交性质，存在同时满足所有 $t$ 对应条件的一组坐标泛函，所得投影的范数至多 $\ell$，由定义只能等于 $\ell$。$\square$

**命题 43.2（典范有界函数空间中的绝对投影常数）。** 令 $B=B_{E^*}$，用上确界范数的 $\ell^\infty(B)$ 表示在这个集合上的所有有界实函数。典范映射 $Jx(a)=a(x)$ 是等距嵌入，且
$$
              \lambda(E)=\lambda(J(E),\ell^\infty(B)).
 \tag{43.2}
$$

**证明。** 等距性由 Hahn–Banach 定理给出的对偶范数公式推出。若 $E$ 已等距嵌入任意 $X$，可视为 $E\subset X$，那么对每个 $a\in B$ 取保持范数的延拓 $\widetilde a\in X^*$。作 $A:X\to\ell^\infty(B)$，$Ax(a)=\widetilde a(x)$；它范数不超过一，并且 $A|_E=J$。对任意投影 $Q:\ell^\infty(B)\to J(E)$，$J^{-1}QA$ 为 $X$ 到 $E$ 的投影，其范数不超过 $\|Q\|$。因此相对常数不会超过右端，再对超空间取上确界仍成立。反向不等式由右端对应的超空间属于定义中的取值范围而得。$\square$

虽然 $J(E)$ 的每个函数在弱星球 $B$ 上连续，$Ax$ 对一般 $x$ 并不必然连续；本命题所用的超空间是全体有界函数组成的空间，不能直接替换为 $C(B)$。这一区别将在下一章的欧氏空间投影问题中进一步说明。

## 43.2 John 接触点分解与 Kadets–Snobar 上界

**定理 43.3（Kadets–Snobar 上界）。** 若实空间 $E$ 的维数为 $d\ge1$，则在任何实 Banach 超空间 $X$ 中存在 $\|P\|\le\sqrt d$ 的投影到 $E$。故
$$
                              1\le \lambda(E)\le\sqrt d.
 \tag{43.3}
$$

**证明。** 同第四十二章，将 $E$ 的 John 椭球归一化为其中的 Euclidean 单位球 $B_2\subset B_E$，取单位接触向量 $u_i\in\partial B_2\cap\partial B_E$ 及正权重 $c_i>0$，满足 $\sum_i c_i u_i u_i^\top=I$、$\sum_i c_i=d$。对每个接触向量 $u_i$，取 $B_E$ 在该点的支撑超平面。它也支撑内接的 $B_2$，故外向单位法向为 $u_i$，支撑值为一。由 $B_E$ 的中心对称性，$|u_i\cdot e|\le1$ 对每个 $e\in B_E$ 成立，且在 $e=u_i$ 处取等。因而线性泛函 $u_i\cdot e$ 在 $E$ 上范数为一，可由 Hahn–Banach 定理保范延拓为 $\varphi_i\in X^*$。定义
$$
                         Px=\sum_i c_i\varphi_i(x)u_i.
$$
在 $E$ 上该映射等于恒等算子，故是投影。因 $B_2\subset B_E$，原范数以欧氏范数为上界。对任意欧氏单位向量 $v$，有
$$
 |v\cdot Px|
     \le \left(\sum_i c_i|\varphi_i(x)|^2\right)^{1/2}
         \left(\sum_i c_i|u_i\cdot v|^2\right)^{1/2}
     \le\sqrt d\,\|x\|_X.
$$
第二个平方根由接触证书恰为 $1$，第一个因子则由接触点权重之和与延拓泛函的范数得到维数上界。对 $v$ 取上确界得 $\|Px\|_E\le|Px|_2\le\sqrt d\|x\|_X$。$\square$

当 $X$ 自身为 Hilbert 空间时，正交投影的范数为一；上述定理适用于一般 Banach 超空间。对 $\ell^\infty_d$，延拓其 $d$ 个普通坐标并利用最大范数构造投影，可在任意超空间中取得一。下一章将看到，实欧氏空间在某些超空间中的最小投影范数可以达到 $\sqrt d$ 的量级。

历史来源见 [Kadets 与 Snobar 的原论文](https://doi.org/10.1007/BF01106467)。

## 习题

<div data-mb-exercise="ch43-ex01">

**43.1** 若 $E$ 是任意 Banach 空间中的非零一维子空间，应用 Hahn–Banach 构造范数为一的投影，不使用 John 椭球。

</div>

<div data-mb-exercise="ch43-ex02">

**43.2** 若 $E\subset Y\subset X$、$E$ 有限维，证明 $\lambda(E,Y)\le\lambda(E,X)$。再设 $Y$ 是 $X$ 的闭子空间，存在范数为 $c$ 的投影 $Q:X\to Y$，证明 $\lambda(E,X)\le c\,\lambda(E,Y)$。

</div>

<div data-mb-exercise="ch43-ex03">

**43.3** 证明任何等距嵌入 $X$ 的 $\ell^\infty_d$ 都是范数为一的线性投影的像。说明为何仅对 $\ell^2_d$ 的正交坐标进行上述逐坐标延拓，在一般 $X$ 中只能得到 $\sqrt d$ 上界。

</div>

<div data-mb-exercise="ch43-ex04">

**43.4** 对两个有限维非零子空间 $E_i\subset X_i$，在外部与目标的直积上都用最大范数。证明相对投影常数满足
$$
 \lambda(E_1\oplus_\infty E_2,X_1\oplus_\infty X_2)
                  =\max\{\lambda(E_1,X_1),\lambda(E_2,X_2)\}.
$$

</div>

<div data-mb-exercise="ch43-ex05">

**43.5** 在 $d$ 维实赋范空间 $E$ 中，固定一组坐标，在 $d$ 个单位球向量的所有有序组中选取使其坐标行列式绝对值最大者。证明取到最大值的有序组是一组基，且每个基向量和相应对偶坐标的范数都是一。由此构造任意超空间中的投影，其范数不超过 $d$，并与 (43.3) 比较。

</div>

[本章习题解答](SOLUTIONS.md#第四十三章)
