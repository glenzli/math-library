# 第三十四章　沿法向推出一层薄壳，为什么三次项记着曲面的拓扑

在一张曲面两侧各留同样厚的一层，第一估计是面积乘总厚度。下一项来自不同位置的法向彼此靠拢或分开：两侧的线性改正会相互抵消，留下的高斯曲率项却相加。只要这些法线还没有撞在一起，就能从一张很薄的壳的体积里，读出原曲面的 Euler 示性数。这里的前提很实际：不能因为每一根法线的微分都还可逆，就假定来自不同点的两根法线没有相遇。

## 34.1 法线能够使用多久，先分局部再分全局

设 $\Sigma^{n-1}\subset\mathbb R^n$ 为光滑紧嵌入的无边界超曲面，给定单位法向 $\nu$。取形算子 $S=-D\nu$，记主曲率为 $\kappa_i$。对
$$
F(p,t)=p+t\nu(p),\qquad p\in\Sigma
$$
求导得到 $dF_{(p,t)}(v,s)=(I-tS_p)v+s\nu(p)$。在 $t=0$ 处微分必可逆，紧性让它在某段统一小区间内保持可逆。而且缩小区间后 $F$ 还可以取成全局单射：否则可选两列不同的原像 $(p_j,t_j),(q_j,s_j)$，其中 $t_j,s_j\to0$ 且像相同。取紧子列得到 $p_j,q_j$ 趋向同一个点；但在这一点的零截面附近，逆函数定理早已给出单射，矛盾。

在如此选取的区间 $|t|<\varepsilon$ 内，$F$ 的像就是 $\{x:\operatorname{dist}(x,\Sigma)<\varepsilon\}$。一方面每个这类 $x$ 有最近点，且这条位移在该点与切平面正交，所以有法向表示；另一方面，若某个已表示的点另有更近的点，也会给出第二份法向表示，违反单射。因此在这段内正好有 $\operatorname{dist}(F(p,t),\Sigma)=|t|$。

微分公式给出两种不同的失败。局部的失败是 $1-t\kappa_i=0$，即沿法线到达焦点；但全局上，两条来自不同点的法线可能在所有这些因子仍非零时先相交。下文所说的小管始终假设在单射区间内，不从局部曲率下界擅自推出全局半径。

## 34.2 平行曲面上的主曲率是一个分式

固定 $t$ 后，$\Sigma_t=F(\Sigma,t)$ 的切平面在环境向量空间里与原处相同，沿用法向 $\nu_t(F(p,t))=\nu(p)$。对这个等式求导，
$$
S_t=S(I-tS)^{-1},\qquad
\kappa_i(t)=\frac{\kappa_i}{1-t\kappa_i}.
\tag{34.1}
$$
例如外法向球面的 $S$ 是 $-I/R$，所以在半径 $R+t$ 的同心球面上，(34.1) 给 $-1/(R+t)$。分母为零发生在内推到球心，不是在往外推时。

法向坐标的体积因子与平行曲面的面积因子来自同一个行列式。在统一小的区间里，它从 $t=0$ 的一出发且始终为正，所以
$$
F^*(dV)=\det(I-tS)\,dA\,dt.
\tag{34.2}
$$
这与[从一点出发的极坐标](16_polar_jacobi_density_and_small_balls.md)类似，都是读横向 Jacobi 变化；不同的是这里的初始面积已非零，导数由原超曲面的形算子给出。

## 34.3 等厚双侧管把奇次曲率项消掉

在 $\mathbb R^3$ 中，设 $K=\kappa_1\kappa_2$、$\tau=\kappa_1+\kappa_2$。式 (34.2) 的因子精确是 $1-t\tau+t^2K$，而并非只有这个阶数的渐近式。对 $-\varepsilon<t<\varepsilon$ 积分，中间项消失，利用闭曲面的 [Gauss–Bonnet 公式](19_gauss_bonnet_with_boundary_and_corners.md)，有
$$
\operatorname{Vol}\{x:\operatorname{dist}(x,\Sigma)<\varepsilon\}
=2\varepsilon\,\operatorname{Area}(\Sigma)
+\frac{2\varepsilon^3}{3}\int_\Sigma K\,dA
=2\varepsilon\,\operatorname{Area}(\Sigma)+\frac{4\pi\varepsilon^3}{3}\chi(\Sigma).
\tag{34.3}
$$
若只取一侧，线性曲率项就不会消失；两侧的体积差由 $\int\tau\,dA$ 决定。两类读数分别来自偶、奇部分，不该把对称管的三次项归因于两侧的平均曲率。对于亏格一的曲面，$\chi=0$，只要管仍单射，其体积就**精确地**等于面积乘总厚度，并非只能忽略三阶以后。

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
