# 把单位元的内积搬到整个 Lie 群

在旋转群中，两个相邻姿态之间的偏差可以搬回单位旋转来测量。然而左乘和右乘给出的搬法不同。在交换群中它们一致，在一般群中，两种搬法相差一个共轭。这个差异决定了哪些度量能同时尊重两边的平移，也使这些度量的曲率可以由 Lie 括号计算。在三维旋转群里，可以把这种区别写成单位元附近的矩阵计算。比如先固定一个旋转轴，再用另一个旋转搬动这条轴，搬动后的轴描述的就是共轭产生的变化。

## 从一点确定不变度量

设 $G$ 为有限维实光滑 Lie 群，单位元为 $e$，Lie 代数为 $\mathfrak g=T_eG$。左、右平移分别记为 $L_a(g)=ag$ 和 $R_a(g)=ga$。设 $C_a(g)=aga^{-1}$，记 $\operatorname{Ad}_a=(d C_a)_e:\mathfrak g\to\mathfrak g$。一个黎曼度量称为左不变，若每个 $L_a$ 都是等距映射。右不变的定义类似，同时满足两种不变性的度量称为双不变。

**命题 1.1（内积和不变度量）。** 左不变黎曼度量由 $\mathfrak g$ 上的一个正定实内积 $\langle\cdot,\cdot\rangle_e$ 唯一决定，且它双不变，当且仅当这个内积在全部 $\operatorname{Ad}_a$ 下不变。

**证明。** 给定内积，在 $T_gG$ 上定义

$$
 \langle U,V\rangle_g
 =\big\langle (dL_{g^{-1}})_g U,(dL_{g^{-1}})_g V\big\rangle_e .
$$

平移的微分可逆，故所得内积正定。每个 $X\in\mathfrak g$ 沿左平移变成一个光滑左不变向量场 $X^L(g)=(dL_g)_e X$。把一组基这样搬到各点，就得到光滑标架，所定义度量在这个标架中的 Gram 矩阵恒定，所以确实光滑。$L_{(ag)^{-1}}\circ L_a=L_{g^{-1}}$ 表明定义式在左平移下不变。若一个度量左不变，将两切向量经 $L_{g^{-1}}$ 搬回 $e$ 又必给出同一公式，故唯一。

为检验右平移，写 $U=(dL_g)_e X$。由
$L_{(ga)^{-1}}\circ R_a\circ L_g=C_{a^{-1}}$ 得

$$
 (dL_{(ga)^{-1}})_{ga}(dR_a)_gU=\operatorname{Ad}_{a^{-1}}X .
$$

所以 $R_a$ 等距当且仅当 $\operatorname{Ad}_{a^{-1}}$ 保持单位元内积。让 $a$ 遍历 $G$，即得所需条件。$\square$

在交换群上，每个共轭都是恒等，因此任一左不变度量双不变。旋转群上却有很多只左不变的度量，因为 $\operatorname{Ad}$ 会交换不同旋转轴的方向。把不同轴的长度选得不同，就无法让所有共轭都保持内积。

## 双不变性怎样简化曲率计算

以下把 Lie 代数的元素与对应的左不变场同记为 $X,Y,Z$。括号 $[X,Y]$ 也表示对应的左不变括号场。若内积对所有 $\operatorname{Ad}$ 不变，沿 $a(t)=\exp(tX)$ 求导得到

$$
 \langle[X,Y],Z\rangle_e+\langle Y,[X,Z]\rangle_e=0.
$$

这里用到 $\frac{d}{dt}\operatorname{Ad}_{\exp(tX)}Y\big|_{t=0}=[X,Y]$，即 Lie 括号是共轭作用在单位元处的无穷小作用。对矩阵 Lie 群，这直接由 $\exp(tX)Y\exp(-tX)$ 求导得到 $XY-YX$。

**外部输入（Koszul 公式）。** 本节使用黎曼度量的 Levi-Civita 联络 $\nabla$。对任意光滑向量场 $X,Y,Z$，有

$$
\begin{aligned}
2\langle\nabla_XY,Z\rangle={}&
 X\langle Y,Z\rangle+Y\langle Z,X\rangle-Z\langle X,Y\rangle\\
 &+\langle[X,Y],Z\rangle-\langle[Y,Z],X\rangle+\langle[Z,X],Y\rangle .
\end{aligned}
$$

在下述计算中使用左不变向量场上的形式，三项度量导数都为零。联络的一般构造留在黎曼几何先修中。Sternberg 讲义 §9.4 用同一公式推导双不变度量的联络。[Sternberg，*Semi-Riemann Geometry and General Relativity*，§9.4](https://people.math.harvard.edu/~shlomo/docs/semi_riemannian_geometry.pdf#page=195)

本书使用曲率记号

$$
 R(X,Y)Z=\nabla_X\nabla_Y Z-\nabla_Y\nabla_X Z-\nabla_{[X,Y]}Z .
$$

对线性独立的 $X,Y$，截面曲率为
$K(X,Y)=\langle R(X,Y)Y,X\rangle/\big(\langle X,X\rangle\langle Y,Y\rangle-\langle X,Y\rangle^2\big)$。

**定理 1.2（双不变度量的联络与曲率）。** 若 $G$ 的度量双不变，则对左不变场

$$
 \nabla_XY=\tfrac12[X,Y],\qquad
 R(X,Y)Z=-\tfrac14 [[X,Y],Z].
$$

截面曲率满足

$$
 K(X,Y)=
 \frac{\|[X,Y]\|^2}
 {4\big(\|X\|^2\|Y\|^2-\langle X,Y\rangle^2\big)}.
$$

因此截面曲率非负，且对两独立向量张成的平面恰在 $[X,Y]=0$ 时为零。

**证明。** 对三个左不变场，Koszul 公式的三项度量导数消失。无穷小不变性给出
$\langle[Y,Z],X\rangle=-\langle Z,[Y,X]\rangle=\langle[X,Y],Z\rangle$。循环使用同一等式知 $\langle[Z,X],Y\rangle$ 也等于该数，因此余下的三项合起来等于 $\langle[X,Y],Z\rangle$。对任意 $Z$ 比较内积即得联络公式。

联络公式的结果还是左不变场，所以可连续施用。曲率的前两项给
$\frac14([X,[Y,Z]]-[Y,[X,Z]])=\frac14[[X,Y],Z]$，使用了 Jacobi 恒等式。减去第三项 $\frac12[[X,Y],Z]$，即得所写曲率张量。最后令 $C=[X,Y]$。由 $\operatorname{ad}_Y Z=[Y,Z]$ 关于内积斜对称，
$\langle[C,Y],X\rangle=\langle C,[Y,X]\rangle=-\|C\|^2$。带入截面曲率的分子和分母即得结论。$\square$

例如在 $SO(3)$ 中，对 $u\in\mathbb R^3$ 定义斜对称矩阵 $A_u$，令 $A_u v=u\times v$。这是 $\mathbb R^3$ 到 $\mathfrak{so}(3)$ 的线性同构，规定 $\langle A_u,A_v\rangle_e=u\cdot v$。任一 $g\in SO(3)$ 保持叉积，故 $gA_u g^{-1}=A_{gu}$，于是内积在共轭下不变。又由向量三重积公式，
$[A_u,A_v]w=v(u\cdot w)-u(v\cdot w)=A_{u\times v}w$。于是 $\|[A_u,A_v]\|^2=|u\times v|^2=|u|^2|v|^2-(u\cdot v)^2$，每个截面的曲率都为 $1/4$。这一数值随单位元内积的尺度改变。

**推论 1.3（一参数子群给出测地线）。** 对 $X\in\mathfrak g$、$g_0\in G$，双不变度量下的曲线 $g_0\exp(tX)$ 是测地线。

**证明。** 由一参数群的乘法公式，曲线的速度是左不变场 $X^L$ 沿曲线的限制。定理 1.2 给 $\nabla_{X^L}X^L=\frac12[X^L,X^L]=0$，故其协变加速度为零。$\square$

## 练习

<div data-mb-exercise="rhs01-flat-torus">

**1.1。** 对二维环面群，取单位元的内积矩阵 $\begin{pmatrix}2&1\\1&2\end{pmatrix}$。说明它正定，并证明所得左不变度量也是右不变的，且截面曲率处处为零。

</div>

<div data-mb-exercise="rhs01-not-bi-invariant">

**1.2。** 在 $SO(3)$ 上给 $A_{e_1},A_{e_2},A_{e_3}$ 规定相互正交，平方范数为 $1,2,3$。证明得到的左不变度量不是双不变，给出失效的具体共轭。

</div>

<div data-mb-exercise="rhs01-trace-inner-product">

**1.3。** 由 $A_uA_vw=u\times(v\times w)$，证明 $-\frac12\operatorname{tr}(A_uA_v)=u\cdot v$，然后直接用迹的性质检验正文 $SO(3)$ 内积的共轭不变性。

</div>

<div data-mb-exercise="rhs01-product-curvature">

**1.4。** 给 $SO(3)\times S^1$ 取正文的 $SO(3)$ 内积与圆的单位长度内积之直和。证明这是双不变度量，并分别求 $SO(3)$ 因子内一个切平面的截面曲率和由一个旋转方向、一个圆方向张成的切平面的截面曲率。

</div>

<div data-mb-exercise="rhs01-rotation-geodesic">

**1.5。** 对正文 $SO(3)$ 的度量，从单位矩阵开始，初速度为 $A_{e_3}$。写出推论 1.3 给出的具体矩阵曲线，并求它的速度范数。

</div>
