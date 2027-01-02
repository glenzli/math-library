# 第三十四章　欧氏平行超曲面与对称管体积

本章研究欧氏空间中紧嵌入超曲面的法向管状邻域，区分局部微分的非退化性与法向坐标的全局单射性，并导出平行超曲面的主曲率、面积和体积变换公式。在三维情形，结合 Gauss–Bonnet 定理，可将对称双侧管的精确体积表示为原曲面的面积与 Euler 示性数的函数。

## 34.1　法向映射与管状邻域

设 $\Sigma^{n-1}\subset\mathbb R^n$ 为光滑紧嵌入的无边界超曲面，给定全局光滑单位法向 $\nu$（因此超曲面可定向）；所有管体积均按欧氏体积密度计算。取形算子 $S=-D\nu$，记主曲率为 $\kappa_i$。对
$$
F(p,t)=p+t\nu(p),\qquad p\in\Sigma
$$
求导得到 $dF_{(p,t)}(v,s)=(I-tS_p)v+s\nu(p)$。在 $t=0$ 时微分可逆，紧性保证在统一的小区间内仍可逆。进一步缩小区间，可使 $F$ 全局单射：否则存在两列不同的原像 $(p_j,t_j),(q_j,s_j)$，满足 $t_j,s_j\to0$ 且像相同。由紧性选取共同子列使 $p_j\to p$、$q_j\to q$；像相同且 $t_j,s_j\to0$，知 $p=q$，故两原像均趋于同一个零截面点；然而在该点的零截面附近，逆函数定理保证局部单射，矛盾。

在如此选取的区间 $|t|<\varepsilon$ 内，$F$ 的像就是 $\{x:\operatorname{dist}(x,\Sigma)<\varepsilon\}$。一方面每个这类 $x$ 有最近点 $p$（因超曲面紧），对平方距离沿任一经过 $p$ 的曲线求导为零，得到 $x-p$ 与切空间正交；故 $x=F(p,t)$ 且 $|t|=\operatorname{dist}(x,\Sigma)<\varepsilon$；另一方面，对任一 $F(p,t)$，至 $\Sigma$ 的距离不超过 $|t|<\varepsilon$；取其任一最近点，上述论证给出该单射区间中的法向表示，故最近点必为 $p$，且距离等于 $|t|$。这同时证明最近点唯一。因此在这段内正好有 $\operatorname{dist}(F(p,t),\Sigma)=|t|$。

法向坐标可能以两种方式失效。局部微分退化对应 $1-t\kappa_i=0$，即法向指数映射出现焦点；全局上，过不同初始点的法线即使在这些因子均非零时也可能先相交。以下管状邻域始终取于法向单射区间内，不能仅由局部主曲率的界推断全局管半径。

![两球面外法向在局部退化前发生全局相交](figures/34_normal_tube_global_collision.svg)

图中两个单位球面的球心相距 $2(1+\delta)$，最近点间距为 $2\delta$。在 $t=\delta$ 时，两条相向的外法线相交；对应的两个外偏移球面相切，而每个球面的局部微分横向倍率仍为 $1+\delta>0$。这说明非退化的局部微分不能保证法向映射的全局单射性。

## 34.2　平行超曲面的主曲率与体积密度

在法向单射区间内固定 $t$，因 $I-tS_p$ 是 $T_p\Sigma$ 上可逆的自映射，$\Sigma_t=F(\Sigma,t)$ 的切平面在环境向量空间内与原处相同，沿用法向 $\nu_t(F(p,t))=\nu(p)$。对这个等式求导，
$$
S_t=S(I-tS)^{-1},\qquad
\kappa_i(t)=\frac{\kappa_i}{1-t\kappa_i}.
\tag{34.1}
$$
例如球面取外法向时，$S$ 为 $-I/R$，故对于半径 $R+t$ 的同心球面，(34.1) 给出主曲率 $-1/(R+t)$。分母在向内偏移至球心时为零，沿外法向偏移则不存在此退化。

法向坐标的体积因子与平行曲面的面积因子均由同一行列式确定：取主方向正交单位标架，微分的横向列为 $(1-t\kappa_i)e_i$，法向列为 $\nu$，故面积和体积密度倍率均为 $\left|\prod_i(1-t\kappa_i)\right|$。在一致的小区间内，该行列式在 $t=0$ 处为一且始终为正，故
$$
F^*(dV)=\det(I-tS)\,dA\,dt.
\tag{34.2}
$$
这与[从一点出发的极坐标](16_polar_jacobi_density_and_small_balls.md)中的体积因子相似，均来自横向 Jacobi 变化；此处初始面积非零，初始导数由超曲面的形算子决定。

## 34.3　对称双侧管与 Gauss–Bonnet 定理

在 $\mathbb R^3$ 中，记内在高斯曲率为 $K$，并记 $\tau=\kappa_1+\kappa_2$。由欧氏环境中的 Gauss 方程，$K=\kappa_1\kappa_2$：环境导数分解为 $D_XY=\nabla^\Sigma_XY+\langle SX,Y\rangle\nu$，$D_X\nu=-SX$；代入 $R^{\mathbb R^3}=0$ 的定义并取切向部分，得到 $R^\Sigma(X,Y)Z=\langle SY,Z\rangle SX-\langle SX,Z\rangle SY$。令 $X,Y$ 为单位正交主方向且 $Z=Y$ 即得所述等式。式 (34.2) 的因子精确是 $1-t\tau+t^2K$，而并非只有这个阶数的渐近式。对 $-\varepsilon<t<\varepsilon$ 积分，中间项消失，利用闭曲面的 [Gauss–Bonnet 公式](19_gauss_bonnet_with_boundary_and_corners.md)，有
$$
\operatorname{Vol}\{x:\operatorname{dist}(x,\Sigma)<\varepsilon\}
=2\varepsilon\,\operatorname{Area}(\Sigma)
+\frac{2\varepsilon^3}{3}\int_\Sigma K\,dA
=2\varepsilon\,\operatorname{Area}(\Sigma)+\frac{4\pi\varepsilon^3}{3}\chi(\Sigma).
\tag{34.3}
$$
对于单侧管，线性曲率项保留，故两侧体积之差取决于 $\int\tau\,dA$。对称管体积由 Jacobian 的偶部确定，体积之差由奇部确定，不应将对称管的三次项归因于平均曲率。对于连通可定向且亏格为一的闭曲面，$\chi=0$；在法向单射半径内，其对称管体积精确等于面积与总厚度的乘积。

## 习题

<div data-mb-exercise="ch34-ex01">

**练习 34.1。** 对半径 $R$ 的球面，直接用两个球的体积之差计算半径 $\varepsilon<R$ 的管，再与 (34.3) 比较。

</div>

<div data-mb-exercise="ch34-ex02">

**练习 34.2。** 取半径 $R$ 的直圆柱侧面及外法向。在远离端部的一段中，算两条主曲率、$t$ 偏移后的主曲率以及面积因子。不需要为两端盖补面。

</div>

<div data-mb-exercise="ch34-ex03">

**练习 34.3。** 取两个互不相交的单位球面，球心在 $\pm(1+\delta)e_1$，其中 $0<\delta<1$。指出两条外法线首次在间隙中碰到的距离，并说明为何这一碰撞不能由两个形算子的局部零分母预测。

</div>

<div data-mb-exercise="ch34-ex04">

**练习 34.4。** 一张连通闭曲面亏格为二、面积为 $A$。写出 (34.3)，并从 (34.2) 直接求距原面 $\pm\varepsilon$ 的两张平行曲面的面积之和。

</div>

<div data-mb-exercise="ch34-ex05">

**练习 34.5。** 分别在 $0<t<\varepsilon$ 和 $-\varepsilon<t<0$ 积分，写出两侧管体积之差。用半径 $R$ 的外定向球面核查符号。

</div>

[查看本章题解](SOLUTIONS.md#第三十四章)
