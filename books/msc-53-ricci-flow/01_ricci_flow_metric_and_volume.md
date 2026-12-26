# 第一章　让度量随曲率演化

把两个点的经纬度固定在圆球上，球半径减小时，它们之间的测地距离随之减小。整个球只用一个半径就能描述，可是在一个圆球与圆的乘积上，沿圆球走和沿圆走是两种独立的移动。如果只有前一种距离在缩短，单一的尺度参数就无法记录新的几何。要写下决定这两种速度的演化方程，需要把度量本身当成未知量。

## 1.1 哪种曲率可以改变度量

固定非空光滑实流形 $M$，维数 $n\ge 2$。黎曼度量 $g$ 是 $TM$ 上光滑变化的正定内积，其 Levi-Civita 联络记为 $\nabla$。对光滑切向量场 $X,Y,Z$，定义

$$
\mathcal R_g(X,Y)Z=\nabla_X\nabla_Y Z-\nabla_Y\nabla_X Z-\nabla_{[X,Y]}Z.
$$

此式在三个输入中都对光滑函数线性。例如把 $Z$ 换成 $fZ$ 时，多出的项由 $X(Yf)-Y(Xf)-[X,Y]f=0$ 抵消。把 $X$ 换成 $fX$ 时，$\nabla_Y\nabla_{fX}Z$ 中的 $Y(f)$ 项与 $[fX,Y]=f[X,Y]-Y(f)X$ 的对应项抵消，$Y$ 的线性性由反对称性得到。因此可在每一点用切向量定义以下缩并。

**定义 1.1（截面曲率、Ricci 张量与标量曲率）**。对 $p\in M$ 和线性无关的 $X,Y\in T_pM$，其张成平面的截面曲率为

$$
K_g(X\wedge Y)=\frac{g(\mathcal R_g(X,Y)Y,X)}{g(X,X)g(Y,Y)-g(X,Y)^2}.
$$

分母是二阶 Gram 行列式，正定性和线性无关保证它为正。Ricci 张量和标量曲率分别是

$$
\operatorname{Ric}_g(X,Y)=\operatorname{tr}\bigl(Z\mapsto\mathcal R_g(Z,X)Y\bigr),\qquad
R_g=\operatorname{tr}_g\operatorname{Ric}_g.
$$

迹可用任一 $g$-正交单位基 $e_1,\ldots,e_n$ 计算，第一式等于 $\sum_i g(\mathcal R_g(e_i,X)Y,e_i)$。为了说明截面曲率只依赖平面，把度量相容性作用到函数 $g(Z,W)$ 上可得

$$
g(\mathcal R_g(X,Y)Z,W)+g(Z,\mathcal R_g(X,Y)W)=0.
$$

具体地，用 $XY-YX-[X,Y]$ 作用到该函数，按度量相容性展开，所有项只剩这两项曲率贡献。于是四线性式 $g(\mathcal R_g(X,Y)Z,W)$ 在前两个及后两个输入上各自反对称。改变平面基时，分子和分母均乘以同一个基变换行列式的平方。

Ricci 张量是对称的。由无挠条件，$\mathcal R_g(X,Y)Z$ 的循环和化为 $[X,[Y,Z]]+[Y,[Z,X]]+[Z,[X,Y]]=0$。这个化简先把双重联络项配成 $\nabla_X(\nabla_YZ-\nabla_ZY)=\nabla_X[Y,Z]$ 及其循环项，再与括号项配对。将循环恒等式用在 $(e_i,X,Y)$ 上，与 $e_i$ 取内积再求和。中间项 $g(\mathcal R_g(X,Y)e_i,e_i)$ 为零，余下两项的和为 $\operatorname{Ric}_g(X,Y)-\operatorname{Ric}_g(Y,X)$。

特别地，对一个单位向量 $v$，将其补成正交单位基 $v,e_2,\ldots,e_n$，得到 $\operatorname{Ric}_g(v,v)=\sum_{i=2}^n K_g(e_i\wedge v)$。所以若某点的全部截面曲率都等于 $k$，该点的 Ricci 张量为 $(n-1)k g$，这由对角值对称极化得到。

## 1.2 常倍缩放与圆球的校准

将 $g$ 乘以正常数 $c$，测量长度时会乘上 $\sqrt c$。曲率计算中，必须先分清保持不变的曲率算子与使用新内积取出的标量。

**命题 1.2（度量的常倍缩放）**。设 $c>0$ 是空间常数，记 $\widetilde g=cg$。则

$$
\mathcal R_{\widetilde g}=\mathcal R_g,\qquad
\operatorname{Ric}_{\widetilde g}=\operatorname{Ric}_g,\qquad
R_{\widetilde g}=c^{-1} R_g,\qquad K_{\widetilde g}=c^{-1}K_g.
$$

这里第一个等号针对接受三个切向量并返回切向量的曲率算子，第二个等号针对双线性形式。

**证明。** $g$ 的联络与 $cg$ 相容，因为 $c$ 的空间导数为零。无挠条件与度量无关，由 Levi-Civita 联络的唯一性得到两者联络相同。故曲率算子及其普通迹都相同。标量曲率使用逆度量取迹，因而乘以 $c^{-1}$。截面曲率的分子乘以 $c$，Gram 行列式乘以 $c^2$，所以也乘以 $c^{-1}$。

取单位圆球 $S^n\subset\mathbb R^{n+1}$，记位置向量为 $p$，诱导度量为 $g_S$。记 $D_XY$ 为沿球面的环境导数。对切向量场 $Y$，由 $\langle Y,p\rangle=0$ 得 $\langle D_XY,p\rangle=-g_S(X,Y)$，所以切向投影满足

$$
D_XY=\nabla_XY-g_S(X,Y)p.
$$

投影所得联络与诱导度量相容且无挠，这分别由环境内积的乘积法则和 $D_XY-D_YX=[X,Y]$ 得到。现在取环境平直恒等式 $D_XD_YZ-D_YD_XZ-D_{[X,Y]}Z=0$ 的切向分量。由于 $D_Xp=X$，有

$$
\mathcal R_{g_S}(X,Y)Z=g_S(Y,Z)X-g_S(X,Z)Y.
$$

于是单位圆球的截面曲率为 $+1$，$\operatorname{Ric}_{g_S}=(n-1)g_S$。把半径 $r>0$ 的圆球拉回到同一个 $S^n$，度量为 $r^2g_S$，截面曲率降为 $1/r^2$。此时作为双线性形式的 Ricci 张量仍等于 $(n-1)g_S$。

## 1.3 Einstein 初值怎样演化

令 $g(t)$ 为固定 $M$ 上的光滑正定度量族，$0\le t<T$，初始时刻的时间导数取单侧值。**未归一化的 Ricci 流**要求在每一点满足双线性形式的等式

$$
\partial_t g(t)=-2\operatorname{Ric}_{g(t)}.
$$

例如对不随时间变的切向量 $v$，其长度平方的变化率是 $-2\operatorname{Ric}_{g(t)}(v,v)$。正 Ricci 曲率使该方向瞬时缩短。这个定义允许方向之间存在差异，因此即使在同一个点，也未必能用一个因子表示演化。

**命题 1.3（Einstein 解）**。若 $g_0$ 满足 $\operatorname{Ric}_{g_0}=\lambda g_0$，其中 $\lambda\in\mathbb R$ 是常数，则

$$
g(t)=(1-2\lambda t)g_0
$$

在 $t\ge 0$ 且 $1-2\lambda t>0$ 的整个区间上给出显式解。它是在初值 $g_0$ 的常倍度量中满足方程的唯一解。

**证明。** 对 $g(t)=c(t)g_0$，命题 1.2 在每个固定时刻给出 $\operatorname{Ric}_{g(t)}=\lambda g_0$。方程等价于 $c'=-2\lambda$，初值为 $c(0)=1$。解唯一，代回即可验证张量等式。要求 $c(t)>0$ 是因为 $c=0$ 的张量已无正定逆度量。

因此初始半径 $r_0>0$ 的圆球随流变为 $g(t)=(r_0^2-2(n-1)t)g_S$。在这个解的极限时刻 $r_0^2/(2(n-1))$，半径趋于零，截面曲率趋于正无穷。正定性已在极限处失效，这条显式路径无法在那里接上正定的光滑度量。对平坦初值，$\operatorname{Ric}=0$，任意固定的该度量本身就是解。

## 1.4 体积变化取的是同一个度量的迹

在坐标中，度量矩阵的行列式给出正体积密度 $d\mu_g=\sqrt{\det(g_{ij})}\,|dx^1\cdots dx^n|$。它允许在无定向假设时积分。如果一个方向缩短而另一个方向增长，密度变化取决于两者在当前度量下的相对变化率。

**命题 1.4（体积变分）**。设 $g(t)$ 是一族光滑正定度量，$H=\partial_t g$。则 $\partial_t d\mu_g=\frac12\operatorname{tr}_g H\,d\mu_g$。对于 Ricci 流，$\partial_t d\mu_g=-R_g\,d\mu_g$。若额外假设 $M$ 紧致无边界，$V(t)=\int_M d\mu_g$ 满足

$$
V'(t)=-\int_M R_{g(t)}\,d\mu_{g(t)}.
$$

**证明。** 用 $G$ 表示一个坐标点的正定矩阵。由行列式的排列展开，$\det(I+\varepsilon B)=1+\varepsilon\operatorname{tr}B+O(\varepsilon^2)$。应用于 $\det(G+\varepsilon H)=\det G\det(I+\varepsilon G^{-1}H)$，再对平方根求导，即得局部密度的变分。换坐标时各密度乘以同一个与时间无关的雅可比绝对值，所以等式全局成立。将流方程代入便有 $\frac12\operatorname{tr}_g H=-R_g$。紧致时用任一固定正密度作积分基准，密度比是光滑函数，允许在积分下求导。

对 $c(t)g_0$，行列式公式给出 $V(t)=c(t)^{n/2}V(0)$。Einstein 解还满足 $R_{g(t)}=n\lambda/c(t)$，所以体积变分等式的右端为 $-n\lambda c(t)^{n/2-1}V(0)$，与显式求导一致。[第二章](02_surface_ricci_flow_and_area.md)会用到二维的特殊情况。在该维数，每个点的 Ricci 张量只需一个高斯曲率值，并且面积的变化率可直接由整个曲面的拓扑确定。

## 1.5 练习

<div data-mb-exercise="rf01-parabolic-scaling">

**1.1　改变长度与时间的单位。** 设 $g(t)$ 是定义在 $0\le t<T$ 的 Ricci 流。对常数 $c>0$，验证 $g_c(t)=c g(t/c)$ 仍为流，写出它的时间区间、标量曲率和体积密度。若 $M$ 紧致，给出总体积的换算。

</div>

<div data-mb-exercise="rf01-product-evolution">

**1.2　乘积上的不同速度。** 在 $S^2\times S^1$ 上从 $a_0g_S\oplus b_0\,d\theta^2$ 出发，其中 $a_0,b_0>0$ 且 $\theta$ 的周期为 $2\pi$。证明乘积坐标中的联络没有混合项，计算 $g(t)=a(t)g_S\oplus b(t)d\theta^2$ 形式的解及体积。判断何时该解是初始度量的常倍缩放。

</div>

<div data-mb-exercise="rf01-flat-matrix-solutions">

**1.3　非对角的平坦度量。** 在 $\mathbb R^2/(2\pi\mathbb Z)^2$ 上取度量矩阵 $G(t)=\begin{pmatrix}a(t)&b(t)\\b(t)&d(t)\end{pmatrix}$，各项都和空间位置无关。写出正定性条件，求这类 Ricci 流的全部解，并计算其面积。

</div>

<div data-mb-exercise="rf01-tracefree-first-variation">

**1.4　初始体积导数为零。** 在周期各为 $2\pi$ 的二维环面上，给出一族光滑正定度量，使 $\operatorname{tr}_{g(0)}\partial_tg(0)=0$ 处处成立但 $V(t)<V(0)$ 对充分小的 $t\ne0$ 成立。用体积变分核对这个例子，并判断这族度量是否满足未归一化流。

</div>

<div data-mb-exercise="rf01-volume-normalization">

**1.5　将体积固定。** 设 $M$ 紧致无边界，$g(t)$ 是 Ricci 流，$V_*>0$ 为目标体积。定义 $c(t)=(V_*/V(t))^{2/n}$、$\tau(t)=\int_0^t c(s)\,ds$ 和 $\widehat g(\tau(t))=c(t)g(t)$。推导 $\widehat g$ 的演化方程，写出方程中的平均标量曲率，并求 Einstein 解经过这个变换后的度量。

</div>
