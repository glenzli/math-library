# 第三十三章　同为平坦联络，三维的 Chern–Simons 积分为什么能差一个整数

在平凡丛上把联络取为零，再用一个变化的酉标架重写它，曲率始终等于零。但若把上一章的四次迹形式沿路径传递成三形式，换标架前后的三维积分却不一定相同。差的整数究竟从哪来？可以把一切化到单位四元数球面上的体积积分；沿途看清符号以后，同一个计算还能读出四球面上的拼接指数。

## 33.1 一个四形式的三维原始形式

设 $A$ 是全局标架下的矩阵值一形式，以下将楔积的矩阵乘法简记为相乘。取
$$
\operatorname{CS}(A)=\operatorname{tr}\left(A\wedge dA+\frac23 A^3\right),
\qquad F=dA+A^2.
\tag{33.1}
$$
用[迹的带符号循环公式](32_chern_weil_curvature_traces_and_transgression.md)，可核对
$$
d\operatorname{CS}(A)=\operatorname{tr}(F^2).
\tag{33.2}
$$
例如 $d\operatorname{tr}(A^3)=3\operatorname{tr}(dA\wedge A^2)$，而 $\operatorname{tr}(A^4)=0$：挪动一个一形式因子跨过其余三个，迹值变号。这样将 $F^2$ 展开就与 (33.2) 对齐。请注意，(33.1) 用的是一套具体标架，而 (33.2) 的右边不依赖选哪套标架表达。

## 33.2 换框公式中的精确项与绕数项

设 $g:M\to GL_s(\mathbb C)$ 光滑，记 $\theta=g^{-1}dg$、$B=g^{-1}Ag$，则 $A^g=B+\theta$。只要对 $g^{-1}g=I$ 求导，便得到 Maurer–Cartan 方程 $d\theta=-\theta^2$。

**定理 33.1。** 同一联络作一次这样的标架变换，则
$$
\operatorname{CS}(A^g)-\operatorname{CS}(A)
=-d\operatorname{tr}(dg\,g^{-1}\wedge A)-\frac13\operatorname{tr}(\theta^3).
\tag{33.3}
$$

**证明。** 对任意光滑路径 $A_t$，由乘积法则和带符号循环得
$$
\frac d{dt}\operatorname{CS}(A_t)
=2\operatorname{tr}(\dot A_t\wedge F_t)
 -d\operatorname{tr}(A_t\wedge\dot A_t).
\tag{33.4}
$$
第一个二次项来自 $A_tdA_t$ 的两个求导项；第三次项的三个求导项在迹里相同，共给 $2\operatorname{tr}(\dot A_t A_t^2)$。现在取 $A_t=tA$，换框后是 $tB+\theta$。两条路径的曲率互为共轭，故 (33.4) 中不带外微分的项抵消。其余之差为 $-d\operatorname{tr}(\theta B)=-d\operatorname{tr}(dg\,g^{-1}A)$，与 $t$ 无关。在 $t=0$ 时，原路径的三形式为零，变换后为 $\operatorname{CS}(\theta)=-\operatorname{tr}(\theta^3)/3$。沿 $t$ 积分得到 (33.3)。

## 33.3 在 $SU(2)$ 的体积上读出整数

把 $SU(2)$ 视为单位四元数球面 $S^3$。在单位元处取有序正交基 $(i,j,k)$ 作为定向，并令 $\nu$ 为同一定向的单位圆球体积形式。在标准的二维复矩阵表示中，四元数的三个虚单位互相反交换，$ijk=-1$ 表示负恒等矩阵。令 $\vartheta=q^{-1}dq$ 为 $SU(2)$ 上的左 Maurer–Cartan 形式，则在单位元处
$$
\operatorname{tr}(\vartheta^3)(i,j,k)
=6\operatorname{tr}(ijk)=-12.
$$
两侧都左不变，所以全局 $\operatorname{tr}(\vartheta^3)=-12\nu$，其积分为 $-24\pi^2$。

若 $M$ 是闭定向三流形，$g:M\to SU(2)$，则 $\theta=g^*\vartheta$。把 (33.3) 积分，外微分项在闭流形上消失；用[度数的积分公式](11_proper_maps_and_oriented_degree.md)得到
$$
\frac1{8\pi^2}\int_M
\bigl(\operatorname{CS}(A^g)-\operatorname{CS}(A)\bigr)
=\deg(g).
\tag{33.5}
$$
所以在这个定向和迹归一下，闭三流形上的归一积分换框只变整数。若有边界，(33.3) 的精确项会在边界留下积分，而 $g$ 的三形式积分也不能不加条件就用闭流形的度数处理。

在四球面上，这同样能读取两个半球的拼接。沿北半球边界定向，若赤道上的南标架等于北标架乘 $g:S^3\to SU(2)$，在两半球分别用 (33.2) 和 Stokes，便得到
$$
\frac1{8\pi^2}\int_{S^4}\operatorname{tr}(F^2)
=\frac1{8\pi^2}\int_{S^3}
\bigl(\operatorname{CS}(A_N)-\operatorname{CS}(A_S)\bigr)
=-\deg(g).
\tag{33.6}
$$
负号来自两半球的边界方向相反、且 (33.5) 比较的是南标架减北标架。公式并没有说曲率矩阵本身由度数唯一决定，而是说这个全局积分由拼接的同伦类决定。

## 习题

[查看本章题解](SOLUTIONS.md#第三十三章)

<div data-mb-exercise="ch33-ex01">

**练习 33.1。** 逐项核查 $d\operatorname{tr}(A^3)=3\operatorname{tr}(dA\wedge A^2)$ 和 $\operatorname{tr}(A^4)=0$，由此再验证 (33.2)。

</div>

<div data-mb-exercise="ch33-ex02">

**练习 33.2。** 用 $i,j,k$ 的标准矩阵表示，直接算 $\operatorname{tr}(\vartheta^3)(i,j,k)$，并写出 $A=0$、$g:S^3\to SU(2)$ 是恒等映射时的归一 Chern–Simons 积分差。

</div>

<div data-mb-exercise="ch33-ex03">

**练习 33.3。** 把上一题的 $g$ 改成 $g(q)=q^{-1}$。不用写坐标积分，判断归一积分差，并解释定向为何反转。

</div>

<div data-mb-exercise="ch33-ex04">

**练习 33.4。** 在 (33.6) 的约定下，若赤道换框为某个度数 $2$ 的映射，求曲率四形式的归一积分。若仅反转赤道定向并保持四球面定向不变，该式应怎样理解？

</div>

<div data-mb-exercise="ch33-ex05">

**练习 33.5。** 若 $g:S^3\to SU(2)$ 能光滑延拓到 $B^4$，用微分形式证明换框造成的归一积分差为零。此时能否断言三形式在每个点逐点相同？

</div>
