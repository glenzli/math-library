# 第三十八章　把极变换的原点放在哪里，极体积才最小

同一个凸多边形，只要把原点挪近一条边，极图形就会朝该边的法向伸出很长的一角。于是极体积不是仅由原图形决定，还要说明从哪里取极。真正使极体积最小的点，不一定是原图的重心；它有一个容易记住的判据：让**极图形**的重心落回原点。

**先修。** [支撑函数与极体](08_polarity_and_finite_representations.md)、球坐标和积分号下求导。

## 38.1　用支撑函数量出极体的每条半径

取满维紧凸体 $K\subset\mathbb R^d$，$d\ge1$，对内点 $x$ 记

$$
Q_x=(K-x)^\circ=\{y:\langle y,z-x\rangle\le1\ \text{对所有 }z\in K\}.
$$

在单位方向 $u$ 上，设 $h_K(u)=\max_{z\in K}\langle u,z\rangle$，$h_x(u)=h_K(u)-\langle x,u\rangle>0$。条件 $ru\in Q_x$ 对 $r\ge0$ 等价于 $rh_x(u)\le1$，故半径恰为 $h_x(u)^{-1}$。因此普通 Euclidean 体积为

$$
V(x)=\operatorname{vol}_d Q_x=\frac1d\int_{S^{d-1}}h_x(u)^{-d}\,d\sigma(u). \tag{38.1}
$$

对 $d=1$，球面是两个点，$d\sigma$ 用计数测度。对于一组内点的任意紧子集，$h_x(u)$ 有正的统一下界，因此可以在积分号下对 $x$ 求导。

## 38.2　严格凸性与极体重心

一次、二次求导给出

$$
\nabla V(x)=\int_{S^{d-1}}u\,h_x(u)^{-d-1}\,d\sigma(u),
\qquad
D^2V(x)=(d+1)\int_{S^{d-1}}uu^{\mathsf T}h_x(u)^{-d-2}\,d\sigma(u). \tag{38.2}
$$

对任一非零方向 $w$，二次型里出现 $(w\cdot u)^2$，它在一块正面积方向集上为正，故 Hessian 正定。这给严格凸性，至多有一个极小点。

再用同样的径向积分算一阶矩。因为 $y=ru$ 时有因子 $r$，故

$$
\int_{Q_x}y\,dy
=\frac1{d+1}\int_{S^{d-1}}u\,h_x(u)^{-d-1}\,d\sigma(u)
=\frac1{d+1}\nabla V(x).
$$

所以极小点等价于极体 $Q_x$ 的重心为零（只要极小点存在）。这里求的是极体积对原点的导数；不是直接写 $\int_K(z-x)\,dz$ 来求原体的重心。

## 38.3　若向边上跑，极体积会发散

设 $R=\operatorname{diam}K$。对每个 $x\in K$ 都有 $K-x\subset \overline B_R$，因此极体包含 $\overline B_{1/R}$。给边界点 $p$ 取一根单位支撑法向 $u$，令 $x$ 从内部趋向 $p$；则 $\delta=h_K(u)-\langle x,u\rangle$ 为正并趋于零。极体还包含 $u/\delta$。用 $\overline B_{1/R}$ 的赤道圆盘 $u^\perp\cap\overline B_{1/R}$ 作底、$u/\delta$ 作顶，得到完全位于极体中的一只高为 $\delta^{-1}$ 的锥。由体积公式

$$
V(x)\ge \frac{\kappa_{d-1}}{d R^{d-1}\delta},
$$

其中 $\kappa_{d-1}$ 为单位 $(d-1)$ 球体积，$\kappa_0=1$。所以任何趋近边界点的内点序列，都有极体积趋于无穷。紧致性让最小化序列有收敛子列，这个界又排除了边界极限，故最小值在内部取到。

由严格凸性，唯一极小点记为 $s(K)$，称 **Santaló 点**。我们得到两个可互换的描述：

$$
s(K)=\arg\min_{x\in\operatorname{int}K}\operatorname{vol}_d(K-x)^\circ,
\qquad \operatorname{bar}((K-s(K))^\circ)=0 .
$$

## 38.4　仿射变换只能把这个点跟着挪走

若 $T(z)=Az+b$、$A$ 可逆，则 $(T(K)-T(x))^\circ=A^{-\mathsf T}(K-x)^\circ$。因为极体积被乘同一个常数 $|\det A|^{-1}$，最小点必满足 $s(T(K))=T(s(K))$。特别地，若 $K$ 关于 $c$ 中心对称，用 $z\mapsto2c-z$ 保持整个 $K$，唯一极小点只能是 $c$。而非中心对称的情形，要看的不是原体重心，而是它的仿射对称等条件是否已经迫使某点固定。

## 习题

[查看本章题解](SOLUTIONS.md#第三十八章)

<div data-mb-exercise="ch38-ex01">

**练习 38.1。** 对区间 $K=[a,b]$，写出 $Q_x$ 的两端点和 $V(x)$，并求 Santaló 点。

</div>

<div data-mb-exercise="ch38-ex02">

**练习 38.2。** 设 $K=A B_1+c$ 为任意非退化椭球。给出 $s(K)$ 与对应极体的显式表达。

</div>

<div data-mb-exercise="ch38-ex03">

**练习 38.3。** 对单位球 $B_1\subset\mathbb R^d$，计算 $D^2V(0)$。为什么不同方向的二次变化系数一样？

</div>

<div data-mb-exercise="ch38-ex04">

**练习 38.4。** 在平面正方形 $[-1,1]^2$ 上取 $x=(1-\delta,0)$，$0<\delta<1$。求极体的四个顶点与面积，核对一般边界爆发估计的阶。

</div>

<div data-mb-exercise="ch38-ex05">

**练习 38.5。** 设一个非中心对称凸体仍由一个有限仿射变换群保持，且该群在整个空间只有一个公共固定点 $p$。证明 $s(K)=p$，并给一个平面例子。

</div>
