# 第一章　从法向读出接触点和曲率

用一块平板碰触一个球，再把平板转向另一个方向，接触点会沿球面移动。如果把球换成椭球，同样大小的转角在不同位置会带来不同的接触点位移。我们可以把每次接触时平板的位置记录成一个数，随法向在单位球面上变化。由这个数的一阶变化可以算出平板上究竟哪个点接触凸体，由二阶变化则能比较接触点的位移大小，以及一小块法向在曲面上扫过的面积。

## 1.1 每个法向选择唯一的接触点

设 $K\subset \mathbb R^3$ 是有非空内部的紧凸集，称为凸体。其球面支撑函数为
$$
h(n)=\max_{x\in K}x\cdot n,\qquad n\in S^2 .
$$
平面 $x\cdot n=h(n)$ 就是外单位法向为 $n$ 的支撑平面。若 $M=\partial K$ 光滑，记 $\nu:M\to S^2$ 为外单位 Gauss 映射。将 $T_xM$ 与 $T_{\nu(x)}S^2$ 都识别为 $\nu(x)^\perp$，本书用 $d\nu_x$ 作为形算子。对局部曲面坐标 $X(u)$，有
$d\nu(\partial_i X)\cdot\partial_j X=-\nu\cdot\partial_{ij}X$，所以它自伴。本书说正曲率边界是指 $d\nu_x$ 处处正定，即两个主曲率均为正。

**命题 1.1（逆 Gauss 映射）。** 若凸体的光滑边界 $M$ 正曲率，则 $\nu$ 是到 $S^2$ 的微分同胚。其逆 $p(n)$ 恰为法向 $n$ 的唯一支撑点。

**证明。** 先取 $x\in M$，把它移为坐标原点，旋转坐标使外法向为第三坐标正向。在邻域内，边界可写为 $z=g(u_1,u_2)$，其中 $g(0)=0$、$dg(0)=0$，凸体在图像下侧。若 $y=(u,z)\in K$，则 $ty\in K$ 对 $0<t<1$ 成立，充分小时有 $t z\le g(tu)$。两边除以 $t$ 再取极限，得到 $z\le0$。所以每点的切平面都是以其外法向为法向的支撑平面。

反过来，对任意 $n$，紧性给出 $x\cdot n$ 的最大点，且它在边界上。沿边界切方向的导数为零，故 $n$ 为单位法向之一。凸体落在 $x\cdot n$ 较小一侧，内点的值严格较小，所以 $n$ 是外法向。若同方向有两个不同最大点，它们之间的线段仍在支撑平面上，故整段在边界上，且线段内部的 Gauss 映射恒等于 $n$。沿非零线段切向求导会使 $d\nu$ 有非零核，与正定性矛盾。于是 $\nu$ 双射。因 $d\nu$ 可逆，逆函数定理给出光滑局部逆，双射使这些局部逆拼成全局光滑逆。

## 1.2 支撑函数的二阶微分怎样进入面积

记 $\nabla h$ 为单位球面梯度。对球面切向量场，协变导数取欧氏导数在球面切平面上的投影。记 $H_h(v)=\nabla_v(\nabla h)$ 为 Hessian 对应的自伴算子，$R_h=H_h+hI$，其中 $I$ 为切平面的恒等算子。

**定理 1.2（位置、半径与面积元）。** 对命题 1.1 的 $K$，$h$ 光滑，且
$$
p(n)=h(n)n+\nabla h(n),\qquad dp_n=R_h(n).
$$
$R_h$ 的两个特征值是边界在 $p(n)$ 的两个主曲率半径。若 $K_G$ 记 Gauss 曲率，$dA,d\sigma$ 分别为边界与单位球面的面积元，则
$$
K_G(p(n))=\frac{1}{\det R_h(n)},\qquad
p^*(dA)=\det R_h(n)\,d\sigma .
$$

**证明。** 有 $h(n)=p(n)\cdot n$，故 $h$ 光滑。对球面切向量 $v$ 求导时，$dp(v)$ 在法向为 $n$ 的曲面切平面内，因而 $dh(v)=p(n)\cdot v$。这说明 $\nabla h$ 等于 $p(n)$ 在 $n^\perp$ 上的投影，而 $p(n)$ 的法向分量是 $h(n)n$。

记 $D_v$ 为环境空间的导数。对球面的任意切向量场 $W$，由 $W\cdot n=0$ 得 $D_vW\cdot n=-W\cdot v$，故 $D_vW=\nabla_vW-(W\cdot v)n$。代入 $W=\nabla h$，在 $D_v(hn+\nabla h)$ 中，$dh(v)n$ 和 $-(\nabla h\cdot v)n$ 抵消，余下 $hv+H_h(v)$，正是 $R_h(v)$。这一步只用球面上的光滑函数，因此对任意光滑 $h$ 定义的 $p=hn+\nabla h$ 也成立。

由 $\nu\circ p=\mathrm{id}$，$R_h=dp$ 恰为 $d\nu$ 的逆，故特征值为两个主曲率的倒数，行列式是 Gauss 曲率的倒数。在球面正交单位基下，$dp$ 将单位平行四边形的面积乘以 $|\det R_h|$。$R_h$ 正定使行列式为正，得到所给的面积公式。

**例 1.3（半径与平移分开）。** 半径为 $r>0$、中心为 $a$ 的球，其支撑函数为 $h(n)=r+a\cdot n$。对 $\ell(n)=a\cdot n$，有 $\nabla\ell=a-\ell n$，故把环境导数投影到 $n^\perp$ 得 $H_\ell(v)=-\ell v$。所以 $R_h=rI$，$p=a+rn$。平移改变 $h$ 和 $p$ 的坐标，半径算子和面积元则保持原值。

## 1.3 练习

<div data-mb-exercise="csf01-off-center-sphere">

**1.1　原点落在球外。** 取中心 $a=(3,0,0)$、半径 $2$ 的球。在法向 $n=(-1,0,0)$ 处求支撑值、支撑点、两个主曲率及面积 Jacobian。说明这一支撑值的符号对应哪个支撑半空间。

</div>

<div data-mb-exercise="csf01-dilation-and-translation">

**1.2　把凸体放大再平移。** 设 $\lambda>0$、$a\in\mathbb R^3$，将 $K$ 改成 $\lambda K+a$。求新支撑函数、逆 Gauss 映射、$R_h$、Gauss 曲率和面积元如何随 $\lambda,a$ 改变。

</div>

<div data-mb-exercise="csf01-area-and-total-curvature">

**1.3　法向图上的切向长度。** 证明边界的第一基本形式经 $p$ 拉回后，在法向 $n$ 的切向量 $v,w$ 上取值 $(R_hv)\cdot(R_hw)$。再用面积公式计算 $\int_M K_G\,dA$。

</div>

<div data-mb-exercise="csf01-ellipsoid-pole">

**1.4　椭球顶端的曲率。** 设 $a,b,c>0$，椭球体为 $x_1^2/a^2+x_2^2/b^2+x_3^2/c^2\le1$。用 Cauchy–Schwarz 不等式求 $h(n)$ 和唯一支撑点，在 $n=e_3$ 处计算 $dp$ 的两个特征值、Gauss 曲率及面积 Jacobian。

</div>

<div data-mb-exercise="csf01-axial-radius-operator">

**1.5　两个不同的主方向。** 设球面函数为 $h(n)=F(z)$，其中 $z=n\cdot e_3$，$F$ 在 $[-1,1]$ 的一个邻域上光滑。求 $R_h$ 在纬线方向和子午线方向的特征值，说明两极处如何读出 $R_h$。

</div>
