# 第二十九章　Beltrami 定理与常曲率直线坐标

Beltrami 定理刻画局部测地线可同时表示为直线段的黎曼度量。本章利用射影等价联络的纯迹形式证明此类度量具有常截面曲率，并用统一的坐标表达构造欧氏、球面和双曲模型的直线坐标。

## 29.1　射影平坦联络的曲率公式

设 $g$ 是 $n\ge2$ 维 Riemann 度量，采用第八章的曲率顺序 $R(X,Y)Z=\nabla_X\nabla_YZ-\nabla_Y\nabla_XZ-\nabla_{[X,Y]}Z$。若在坐标图中任一局部正则无参数测地线均为直线段，则 $g$ 的联络与该坐标图上的标准平坦联络射影等价：测地线初值问题保证过每点任一非零速度均有局部测地线，因此每个给定方向的局部直线也是无参数测地线。定理 28.2 与式 (28.2) 给
$$
 \Gamma^p_{ij}=\delta^p_i\psi_j+\delta^p_j\psi_i,\qquad
 \psi=\frac1{n+1}d\log\sqrt{\det(g_{ij})}.
 \tag{29.1}
$$
这里 $\delta_i^p$ 是 Kronecker 符号，$\psi_i=\psi(\partial_i)$；特别是 $d\psi=0$。

**引理 29.1（纯迹联络的曲率）。** 在这种直线坐标中，定义 $B_{ij}=\partial_i\psi_j-\psi_i\psi_j$。则 $B_{ij}=B_{ji}$，且
$$
 R(\partial_i,\partial_j)\partial_k
 = B_{ik}\partial_j-B_{jk}\partial_i .
 \tag{29.2}
$$
该公式也适用于任何有 (29.1) 左式、且 $d\psi=0$ 的无挠联络，不要求它来自度量。

**证明。** 对称性来自 $d\psi=0$。将 (29.1) 的左式代入曲率的坐标表达，导数项为
$$
 \delta^p_j\partial_i\psi_k-\delta^p_i\partial_j\psi_k
   +\delta^p_k(\partial_i\psi_j-\partial_j\psi_i),
$$
最后一项为零。两次 $\Gamma$ 的乘积为
$$
\Gamma^p_{i\ell}\Gamma^\ell_{jk}
=2\delta^p_i\psi_j\psi_k+\delta^p_j\psi_i\psi_k+\delta^p_k\psi_i\psi_j
$$
（对 $\ell$ 求和）。按 $i,j$ 反对称相减，得到 $\delta^p_i\psi_j\psi_k-\delta^p_j\psi_i\psi_k$。相加即得 (29.2)。

## 29.2　Beltrami 定理的必要性

**定理 29.2（Beltrami 定理的必要性）。** 连通直线坐标图中的正定 Riemann 度量若满足上述路线条件，则具有一个常数截面曲率 $K$。维数二也包含在内。

**证明。** 曲率的坐标式可按点写成 $R(X,Y)Z=B(X,Z)Y-B(Y,Z)X$；这里把 $B$ 按该坐标基延为双线性形式。任取一对正交单位向量 $X,Y$，用 Levi-Civita 曲率算子 $R(X,Y)$ 的斜自伴性。由 $\langle R(X,Y)X,X\rangle_g=0$ 及正交单位条件得 $B(Y,X)=0$；再由
$$
 \langle R(X,Y)X,Y\rangle_g=-\langle X,R(X,Y)Y\rangle_g
$$
得 $B(X,X)=B(Y,Y)$。在各点的一组正交单位基上，$B$ 的非对角条目全零、对角条目全相等，故 $B=-Kg$，其中 $K=-(\operatorname{tr}_gB)/n$ 光滑。这时 (29.2) 给 $R(X,Y)Z=K(g(Y,Z)X-g(X,Z)Y)$；对单位正交 $X,Y$，取 $Z=Y$ 就看出 $K$ 确实是截面曲率。

还须排除 $K$ 随点变化。直接微分定义，利用 $d\psi=0$ 和普通二阶偏导可交换，得到
$$
 \partial_i B_{jk}-\partial_j B_{ik}
   =\psi_i B_{jk}-\psi_j B_{ik}.
$$
改用协变导数时，$\Gamma^p_{ij}$ 那一对因无挠相消，另两项给
$$
 -\Gamma^p_{ik}B_{jp}+\Gamma^p_{jk}B_{ip}
   =-\psi_i B_{jk}+\psi_j B_{ik},
$$
故 $(\nabla_i B)_{jk}=(\nabla_j B)_{ik}$。将 $B=-Kg$ 代入并利用 $\nabla g=0$，得 $(\partial_iK)g_{jk}=(\partial_jK)g_{ik}$。收缩指标 $j,k$，即 $(n-1)\partial_iK=0$。由 $n\ge2$ 及坐标图连通，知 $K$ 恒定。二维情形亦成立，因为直线坐标条件额外给出了 $B$ 的上述微分恒等式；仅由各点的截面曲率与二维平面的选择无关，并不能在二维推出曲率恒定。原始出处参阅 [Beltrami 的论文](https://doi.org/10.1007/BF03198517)。

## 29.3　常曲率度量的直线坐标模型

固定实常数 $K$，记 $D(x)=1+K|x|^2$，在 $D>0$ 的区域定义
$$
 (g_K)_{ij}=\frac{\delta_{ij}}{D}-\frac{Kx_i x_j}{D^2}.
 \tag{29.3}
$$
式中 $|x|$、$x_i$ 均使用欧氏坐标及其度量定义，而不通过待构造度量降指标。$K=0$ 时为欧氏度量；$K<0$ 时定义域是半径 $1/\sqrt{-K}$ 的开球，$K>0$ 时定义域为整个欧氏空间。

**命题 29.3（模型度量与局部反向）。** 式 (29.3) 是正定度量，截面曲率为 $K$，无参数测地线是直线段。反过来，任何常截面曲率 $K$ 的 Riemann 流形，在每一点附近都可选取这样的直线坐标。

**证明。** 给定非零 $x$，在与 $x$ 垂直的欧氏方向上，矩阵特征值为 $1/D$；在径向上，它是 $1/D-K|x|^2/D^2=1/D^2$；在 $x=0$ 时它为单位矩阵。故度量正定。令 $\psi_i=-Kx_i/D$，直接求导得到
$$
 \partial_i(g_K)_{jk}
 =-\frac{2Kx_i\delta_{jk}+K\delta_{ij}x_k+K\delta_{ik}x_j}{D^2}
   +\frac{4K^2x_i x_j x_k}{D^3}.
$$
右侧也正是 $2\psi_i(g_K)_{jk}+\psi_j(g_K)_{ik}+\psi_k(g_K)_{ij}$，因此纯迹联络 (29.1) 与 $g_K$ 相容。它显然无挠，故是 $g_K$ 的 Levi-Civita 联络。于是一方面由定理 28.2，路线全是直线；另一方面 $B_{ij}=-K\delta_{ij}/D+K^2x_ix_j/D^2=-K(g_K)_{ij}$，由 (29.2) 得曲率为 $K$。

为证反向，在一点取法坐标，用 $s$ 记径向测地距离。单位径向测地线上的垂直 Jacobi 场满足 $J''+KJ=0$（用平行坐标），初值 $J(0)=0,J'(0)=v$，故是 $S_K(s)$ 乘 $v$ 的平行移动，其中 $S_K''+KS_K=0,\ S_K(0)=0,\ S_K'(0)=1$。高斯引理给径向和球向正交，因此小球内的度量为 $ds^2+S_K(s)^2d\omega^2$，$d\omega^2$ 是单位方向球的度量。记 $C_K=S_K'$，则 $C_K^2+KS_K^2=1$（求导得零，初值为一）。取新的径坐标 $\rho=S_K(s)/C_K(s)$，在基点附近 $C_K>0$，因而
$$
 \frac{d\rho}{ds}=\frac{1}{C_K^2}=1+K\rho^2,\qquad
 S_K^2=\frac{\rho^2}{1+K\rho^2}.
$$
这个径向换坐标在原点光滑可逆：$S_K$ 是奇函数、$C_K$ 是偶函数，二者的收敛幂级数使 $\rho/s$ 为光滑的 $s^2$ 函数，且原点取值为一。把 $x=\rho\omega$ 代入，由 $ds=d\rho/(1+K\rho^2)$ 及上式中的球向系数关系，度量成为 $d\rho^2/(1+K\rho^2)^2+\rho^2 d\omega^2/(1+K\rho^2)$。其相对于欧氏度量 $d\rho^2+\rho^2d\omega^2$ 的径向与横向平方长度倍率（即度量矩阵特征值）正是 (29.3) 的两条特征值。在原点由光滑性延拓，故得到同一公式。于是常曲率度量也确有局部直线坐标。

无参数测地线的坐标表示相同，并不意味着距离或完备性相同。正曲率模型以 $\mathbb R^n$ 为坐标域并参数化一开半球，趋于坐标无穷远的径向距离有限；负曲率模型以开球为坐标域，而趋于有限欧氏边界的曲线具有无穷度量长度。

![球面中央投影将大圆弧表示为直线段](figures/29_gnomonic_projection_great_circle.svg)

对于单位球，取切平面 $z=1$。中央投影的逆映射为 $x\mapsto(x,1)/\sqrt{1+|x|^2}$。过球心且与开上半球相交的二平面在球面上截出大圆，其与切平面的交为仿射直线；因此球面大圆的开半球内弧段对应直线段。图中取一个包含竖直轴的二平面以显示径向归一化；一般交线不必通过切点。

## 习题

<div data-mb-exercise="ch29-ex01">

在二维模型 (29.3) 取 $K=2$，在点 $(r,0)$ 列出度量矩阵的两个对角条目、$B_{11},B_{22}$ 以及 $R(\partial_x,\partial_y)\partial_y$，写出归一化后的截面曲率。

</div>

<div data-mb-exercise="ch29-ex02">

计算模型中从原点至欧氏半径 $r$ 的径向长度。证明 $K<0$ 时开球关于该度量完备，而 $K>0$ 时整个坐标域关于该度量不完备。

</div>

<div data-mb-exercise="ch29-ex03">

在平坦坐标上取 $\psi=a\,dx^1$，其中 $a\ne0$ 常数，由 (29.1) 左式定义联络。它同欧氏平坦联络射影等价，且 $\psi$ 闭。证明它在 $n\ge2$ 时仍不能是正定度量的 Levi-Civita 联络。

</div>

<div data-mb-exercise="ch29-ex04">

在 (29.3) 中，直线弦参数为 $x(t)=x_0+tv$，$v\ne0$，限于 $D>0$。直接从度量求弧长速度，并和上一章由体积比得到的换钟公式相比较。

</div>

<div data-mb-exercise="ch29-ex05">

设 $K>0$，令 $R_0=1/\sqrt K$。证明 $\Phi(x)=(x,R_0)/\sqrt{D(x)}$ 将 (29.3) 等距映到半径 $R_0$ 的开上半球；再从大圆平面的交线直接解释测地线为何画成直线。

</div>
