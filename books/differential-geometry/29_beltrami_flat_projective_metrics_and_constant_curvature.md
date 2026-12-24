# 第二十九章　为什么测地线全画成直线会锁定曲率

地图可以把某一条测地线画直，甚至可以把从同一点发出的测地线全部画成射线。但如果同一张图还要把经过其他点的每一条测地线都画直，度量受到的限制就大得多。上一章给出了联络系数的形状；本章从这种形状直接推出常截面曲率，并把平面、球面和双曲空间的直线图写成同一个公式。

## 29.1 直线坐标使曲率只依赖一个二阶数组

设 $g$ 是 $n\ge2$ 维 Riemann 度量，采用第八章的曲率顺序 $R(X,Y)Z=\nabla_X\nabla_YZ-\nabla_Y\nabla_XZ-\nabla_{[X,Y]}Z$。在坐标图中若所有无参数测地线都是直线段，则 $g$ 的联络与该坐标图上的标准平坦联络射影等价。定理 28.2 与式 (28.2) 给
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
最后一项为零。两次 $\Gamma$ 的乘积按 $i,j$ 反对称相减，得到 $\delta^p_i\psi_j\psi_k-\delta^p_j\psi_i\psi_k$；例如未相减时第一项为 $2\delta^p_i\psi_j\psi_k$，交换后对应项抵消一个。相加即得 (29.2)。

## 29.2 不用高维 Schur 引理，也能处理曲面

**定理 29.2（Beltrami 定理的必要性）。** 连通直线坐标图中的正定 Riemann 度量若满足上述路线条件，则具有一个常数截面曲率 $K$。维数二也包含在内。

**证明。** 曲率的坐标式可按点写成 $R(X,Y)Z=B(X,Z)Y-B(Y,Z)X$；这里把 $B$ 按该坐标基延为双线性形式。任取一对正交单位向量 $X,Y$，用 Levi-Civita 曲率算子 $R(X,Y)$ 的斜自伴性。由 $\langle R(X,Y)X,X\rangle_g=0$ 得 $B(Y,X)=0$；再由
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
所以 $(\nabla_i B)_{jk}=(\nabla_j B)_{ik}$。将 $B=-Kg$ 代入并用 $\nabla g=0$，得 $(\partial_iK)g_{jk}=(\partial_jK)g_{ik}$。收缩 $j,k$，即 $(n-1)\partial_iK=0$。因 $n\ge2$，这迫使 $K$ 在连通图上恒定。关键是直线条件多给了 $B$ 的这条微分恒等式；只用「每个点的截面曲率与平面无关」，在二维不能推出常数。曲面问题的原始出处是 [Beltrami 的论文](https://doi.org/10.1007/BF03198517)。

## 29.3 三种曲率共用一张直线公式

固定实常数 $K$，记 $D(x)=1+K|x|^2$，在 $D>0$ 的区域定义
$$
 (g_K)_{ij}=\frac{\delta_{ij}}{D}-\frac{Kx_i x_j}{D^2}.
 \tag{29.3}
$$
式中 $|x|$、$x_i$ 都按给定的欧氏坐标，不是用未知度量再降一次指标。$K=0$ 即欧氏度量；$K<0$ 时区域是半径 $1/\sqrt{-K}$ 的开球，$K>0$ 时覆盖整张欧氏坐标平面或空间。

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
这个径向换坐标在原点光滑可逆：$S_K$ 是奇函数、$C_K$ 是偶函数，二者的收敛幂级数使 $\rho/s$ 为光滑的 $s^2$ 函数，且原点取值为一。把 $x=\rho\omega$ 代入，径向和切向长度因子正是 (29.3) 的两条特征值，故得到同一公式。于是常曲率度量也确有局部直线坐标。

一眼看起来都是直线，度量仍可能相差很远。正曲率模型用整个 $\mathbb R^n$ 画一个半球，走向坐标无穷远的径向距离是有限的；负曲率模型只有一个开球，靠近图的有限欧氏边界却需要无限度量长度。路线信息不等于距离或完备性信息。

## 习题

<div data-mb-exercise="ch29-ex01">

在二维模型 (29.3) 取 $K=2$，在点 $(r,0)$ 列出度量矩阵的两个对角条目、$B_{11},B_{22}$ 以及 $R(\partial_x,\partial_y)\partial_y$，写出归一化后的截面曲率。

</div>

<div data-mb-exercise="ch29-ex02">

计算模型中从原点沿径向走到欧氏半径 $r$ 的长度。证明 $K<0$ 时开球在此距离下完备，而 $K>0$ 时整个坐标域并不完备。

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
