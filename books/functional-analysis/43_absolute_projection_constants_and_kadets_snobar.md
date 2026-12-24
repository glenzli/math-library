# 第四十三章　有限维子空间总能投回去，范数最坏要付多少

对 Hilbert 空间的闭子空间，正交投影不会放大向量。换成一般 Banach 空间，投影仍应当在目标子空间里保持原值，但“顺着什么方向投”没有内积来决定。有限维时当然能把每个坐标泛函逐个延出去，再把坐标加回来；问题是这种逐坐标操作可能付出维数倍的代价。我们利用前一章出现过的 John 接触点，却不再用它们挤出一列反例，而是把它们直接拼成一个投影，将这个代价减到维数的平方根。

## 43.1 相对常数与绝对常数

以下都考虑实 Banach 空间。对于非零有限维子空间 $E\subset X$，称 $P:X\to E$ 为投影，若 $P$ 有界线性且 $P|_E=I_E$。将它看成 $X$ 上的算子时，$P^2=P$。定义
$$
 \lambda(E,X)=\inf_{P|_E=I_E}\|P\|,
 \qquad
 \lambda(E)=\sup_{J:E\hookrightarrow X}\lambda(J(E),X).
 \tag{43.1}
$$
式中的 $J$ 遍历所有把 $E$ 线性等距地放进某个 Banach 空间 $X$ 的映射。相对常数必须给定外部空间；绝对常数则对所有这样的环境取上确界。每个投影保持 $E$ 中任意单位向量，故两个量都至少为一。

**命题 43.1（相对下确界能达到）。** 对任意非零有限维 $E\subset X$，有一个投影，其范数恰为 $\lambda(E,X)$。

**证明。** 先取基 $e_1,\dots,e_d$ 与 $E$ 上对偶坐标 $a_1,\dots,a_d$。任意把这些坐标用 Hahn–Banach 延拓到 $X$，即可组成有界投影，所以待取下确界是有限值 $\ell$。固定 $M>\ell$。任何范数不超过 $M$ 的投影，都写成 $P x=\sum_j a_j(Px)e_j$，其中坐标泛函 $\varphi_j=a_j\circ P$ 的范数不超过 $\|a_j\|M$。

在这 $d$ 个对偶弱星紧球的有限乘积中，对每个 $t$ 满足 $\ell<t<M$，将条件 $\varphi_j|_E=a_j$ 和
$$
                  \left\|\sum_j\varphi_j(x)e_j\right\|\le t\|x\|
                         \qquad(x\in X)
$$
全部加上。对固定 $x$，左侧由有限个弱星连续读数决定，故条件给一个闭集；固定坐标限制也是闭条件。每个 $t$ 的可行集从下确界定义知非空，并且随 $t\downarrow\ell$ 递减。紧性的有限交性质给满足所有 $t$ 的一组坐标，组成的投影范数便至多 $\ell$，由定义只能等于 $\ell$。$\square$

**命题 43.2（一个外部空间已容纳最坏情形）。** 令 $B=B_{E^*}$，用上确界范数的 $\ell^\infty(B)$ 表示在这个集合上的所有有界实函数。典范映射 $Jx(a)=a(x)$ 是等距嵌入，且
$$
              \lambda(E)=\lambda(J(E),\ell^\infty(B)).
 \tag{43.2}
$$

**证明。** 等距性是 Hahn–Banach 定理的取上确界公式。若 $E$ 已等距嵌入任意 $X$，可视为 $E\subset X$，那么对每个 $a\in B$ 取保持范数的延拓 $\widetilde a\in X^*$。作 $A:X\to\ell^\infty(B)$，$Ax(a)=\widetilde a(x)$；它范数不超过一，并且 $A|_E=J$。给任意投影 $Q:\ell^\infty(B)\to J(E)$，$J^{-1}QA$ 便是 $X$ 到 $E$ 的投影，其范数不超过 $\|Q\|$。因此相对常数不会超过右端，所有环境取上确界亦然。反向不等式只需把右端本身当作一个环境。$\square$

虽然 $J(E)$ 的每个函数在弱星球 $B$ 上连续，$Ax$ 对一般 $x$ 并不必然连续；本命题用的是全部有界函数，不是偷偷将其换为 $C(B)$。这一区别在下一章的球面对称投影中会用到。

## 43.2 接触证书把一批延拓坐标变成一个投影

**定理 43.3（Kadets–Snobar 上界）。** 若实空间 $E$ 的维数为 $d\ge1$，则在任何实 Banach 超空间 $X$ 中存在 $\|P\|\le\sqrt d$ 的投影到 $E$。故
$$
                              1\le \lambda(E)\le\sqrt d.
 \tag{43.3}
$$

**证明。** 同第四十二章，将 $E$ 的 John 椭球归一化为其中的 Euclidean 单位球 $B_2\subset B_E$，并取接触证书 $\sum_i c_i u_i u_i^\top=I$、$\sum_i c_i=d$。对每个单位接触向量 $u_i$，线性泛函 $u_i\cdot e$ 在原范数 $E$ 上的范数恰为一：在接触处取 $B_E$ 的支撑超平面，因其还支撑内接的 $B_2$，其单位法向正是 $u_i$；于是该坐标以一为支撑值，又由对称性在负方向也不超过一。以 Hahn–Banach 延拓为 $X$ 上的 $\varphi_i$，仍有 $\|\varphi_i\|=1$。定义
$$
                         Px=\sum_i c_i\varphi_i(x)u_i.
$$
在 $E$ 上它等于单位矩阵，故是投影。因 $B_2\subset B_E$，估计原范数可由欧氏范数从上控制。任意欧氏单位向量 $v$ 给
$$
 |v\cdot Px|
     \le \left(\sum_i c_i|\varphi_i(x)|^2\right)^{1/2}
         \left(\sum_i c_i|u_i\cdot v|^2\right)^{1/2}
     \le\sqrt d\,\|x\|_X.
$$
第二个平方根由接触证书恰为 $1$，第一个平方根才承担当有的维数因子。对 $v$ 取上确界给 $\|Px\|_E\le|Px|_2\le\sqrt d\|x\|_X$。$\square$

当 $X$ 自身为 Hilbert 空间时，正交投影当然可以做到一；定理回答的是环境空间没有内积的情形。对 $\ell^\infty_d$，延拓原来的 $d$ 个普通坐标并用最大值而非欧氏范数，也能在任意超空间做到一。下一章将看到，实欧氏空间在某些超空间中的投影代价仍为 $\sqrt d$ 的量级。

历史来源见 [Kadets 与 Snobar 的原论文](https://doi.org/10.1007/BF01106467)。

## 习题

<div data-mb-exercise="ch43-ex01">

**43.1** 若 $E$ 是任意 Banach 空间中的非零一维子空间，直接用 Hahn–Banach 构造范数为一的投影，避免使用 John 椭球。

</div>

<div data-mb-exercise="ch43-ex02">

**43.2** 若 $E\subset Y\subset X$、$E$ 有限维，证明 $\lambda(E,Y)\le\lambda(E,X)$。再设 $Y$ 是 $X$ 的闭子空间，存在范数为 $c$ 的投影 $Q:X\to Y$，证明 $\lambda(E,X)\le c\,\lambda(E,Y)$。

</div>

<div data-mb-exercise="ch43-ex03">

**43.3** 证明任何等距嵌入 $X$ 的 $\ell^\infty_d$ 都是范数为一的线性投影的像。为什么直接对 $\ell^2_d$ 的正交坐标这样做，在一般 $X$ 中只能给 $\sqrt d$ 上界？

</div>

<div data-mb-exercise="ch43-ex04">

**43.4** 对两个有限维非零子空间 $E_i\subset X_i$，在外部与目标的直积上都用最大范数。证明相对投影常数满足
$$
 \lambda(E_1\oplus_\infty E_2,X_1\oplus_\infty X_2)
                  =\max\{\lambda(E_1,X_1),\lambda(E_2,X_2)\}.
$$

</div>

<div data-mb-exercise="ch43-ex05">

**43.5** 在 $d$ 维实赋范空间 $E$ 中，先固定任意坐标，再在 $d$ 个单位球向量的所有多元组中最大化它们组成的行列式绝对值。证明极大组是一组基，且每个基向量和相应对偶坐标的范数都是一。直接由此给出任意超空间中的投影范数 $d$ 上界，并与 (43.3) 比较。

</div>

[本章习题解答](SOLUTIONS.md#第四十三章)
