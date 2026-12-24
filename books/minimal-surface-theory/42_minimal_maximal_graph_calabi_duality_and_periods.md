# 第四十二章　欧氏极小图的通量转过九十度，为什么成为 Lorentz 极大图的高度梯度

欧氏空间中的极小图试图在给定边界下减小面积，而带有一个时间方向的三维 Lorentz 空间中，类空极大图的面积方程看起来却有相反的梯度符号。这两个非线性偏微分方程在二维定义域上恰好可以通过一份旋转后的通量互相转换。本章先精确推导方程和共轭势的存在条件，再比较两份图的诱导度量、面积元及 Gauss 曲率。最后用圆环上的悬链面和螺旋面显示，局部对偶方程总能成立，整体共轭函数却可能因为绕孔一圈的通量而无法成为单值函数。

## 42.1 两种面积泛函与两个散度方程

令 $\Omega\subseteq\mathbb R^2$ 为连通开集。欧氏图面为 $(x,y,u(x,y))$，诱导度量矩阵与面积元是

$$
g_u=I+\nabla u\,\nabla u^T,\qquad
dA_u=\sqrt{1+\lvert\nabla u\rvert^2}\,dx\,dy.
$$

记 $W=\sqrt{1+\lvert\nabla u\rvert^2}$。对光滑高度函数作紧支撑变分 $u+\varepsilon\varphi$，面积的一阶导数（在含变分支撑的紧子域计算）为

$$
\left.\frac d{d\varepsilon}\int\sqrt{1+\lvert\nabla u+\varepsilon\nabla\varphi\rvert^2}\right|_{\varepsilon=0}
=\int\frac{\nabla u}{W}\cdot\nabla\varphi.
$$

因此欧氏极小图的方程为 $\operatorname{div}(\nabla u/W)=0$。这是第五章极小图变分所对应的散度式。

在 $\mathbb R^{2,1}$ 中取平坦 Lorentz 度量 $dx^2+dy^2-dz^2$，图面 $(x,y,v(x,y))$ 的诱导度量为

$$
g_v^-=I-\nabla v\,\nabla v^T .
$$

它正定当且仅当 $\lvert\nabla v\rvert<1$，这样的图称为类空图。面积元为 $dA_v^-=\sqrt{1-\lvert\nabla v\rvert^2}\,dx\,dy$。记 $S=\sqrt{1-\lvert\nabla v\rvert^2}$。对紧支撑高度变分，类空条件在支撑上有严格余量，故足够小的变分仍允许。一阶面积导数成为 $-\int(\nabla v/S)\cdot\nabla\varphi$，驻值方程为

$$
\operatorname{div}\left(\frac{\nabla v}{\sqrt{1-\lvert\nabla v\rvert^2}}\right)=0.
\tag{42.1}
$$

这是类空极大图方程（零平均曲率）。名称中的“极大”与密度函数 $\sqrt{1-\lvert p\rvert^2}$ 的凹性有关；它不是欧氏空间中最大面积的曲面，也不允许梯度达到或超过一而仍把方程当作光滑类空方程。

## 42.2 散度为零的通量变成闭一形式

令 $J(p_1,p_2)=(-p_2,p_1)$，即逆时针旋转九十度。设 $u$ 为 $C^2$ 的极小图，且记

$$
P=\frac{\nabla u}{W},\qquad \operatorname{div}P=0.
$$

构造一形式 $\beta=-P_2 dx+P_1 dy$，则 $d\beta=(\partial_xP_1+\partial_yP_2)dx\wedge dy=0$。在任一单连通子域，存在共轭势 $v$（加常数意义下唯一），使

$$
\boxed{\nabla v=JP=\frac{J\nabla u}{W}.}
\tag{42.2}
$$

该梯度范数平方为 $\lvert\nabla u\rvert^2/(1+\lvert\nabla u\rvert^2)<1$，所以共轭图自然类空，且 $S=1/W$。于是 $\nabla v/S=J\nabla u$，后者散度为 $-\partial_{xy}u+\partial_{yx}u=0$，即 (42.1)。反过程对任意类空极大图 $v$，定义

$$
\boxed{\nabla u=-\frac{J\nabla v}{S}.}
\tag{42.3}
$$

式 (42.1) 正好保证右侧对应的一形式是闭的，在单连通定义域上可积分为势。由 (42.3) 得 $W=1/S$，所以 $\nabla u/W=-J\nabla v$，其散度零。两种构造互相反演，除了无关紧要的加常数。这称为二维图的 Calabi 对偶。

若 $\Omega$ 非单连通，对极小图 $u$，全域存在单值共轭 $v$ 的充要条件是 $\beta$ 沿任何闭路的积分为零。必要性来自精确微分的闭路积分零；充分性通过从固定基点沿任意路径积分 $\beta$，由零闭路积分保证路径独立，并用局部闭形式原函数核对梯度。对一条正向围成区域的闭曲线，设单位切向为 $\tau$、单位外向法线为 $n$，则 $\tau=Jn$ 且

$$
\beta(\tau)=(JP)\cdot(Jn)=P\cdot n.
\tag{42.4}
$$

故周期正好是穿过闭路的极小图通量。若闭路在 $\Omega$ 中围住一片完整子域，散度定理给通量零；但绕着 $\Omega$ 中的孔走时，被围的区域并非全在定义域内，不能直接使用散度定理。这正是局部对偶未必拥有全局单值原函数的原因。

## 42.3 两份图诱导的共形结构相同，曲率并不相同

记 $p=\nabla u,q=\nabla v=Jp/W$。二维中的恒等式 $Jpp^TJ^T=\lvert p\rvert^2I-pp^T$ 给

$$
g_v^-=I-qq^T
=\frac{I+pp^T}{W^2}
=\frac{g_u}{W^2}.
\tag{42.5}
$$

因此两份图虽然处在不同符号的环境度量中，它们的诱导正定度量处于同一共形类。例如欧氏图上任何局部等温坐标也适用于对偶类空图。面积元的关系为 $dA_v^-=W^{-2}dA_u$；一个用 $W$、另一个用 $1/W$，并非面积保持。

还能得到点上的曲率关系。对 $C^2$ 高度，记 Hessian 为 $D^2u,D^2v$。由 (42.2) 对梯度进行求导，

$$
D^2v=J\left(\frac I W-\frac{pp^T}{W^3}\right)D^2u.
\tag{42.6}
$$

括号中的对称矩阵在垂直于 $p$ 的方向特征值 $1/W$，在平行于 $p$（或者 $p=0$ 时任意方向）为 $1/W^3$，故行列式为 $W^{-4}$。又 $\det J=1$，得 $\det D^2v=W^{-4}\det D^2u$。

欧氏图面单位法向的第二基本式矩阵（某一法向选择）为 $D^2u/W$，其诱导度量行列式 $W^2$，因此 Gauss 公式给 $K_u=\det D^2u/W^4$。在 Lorentz 图中选未来时向单位法向 $N=(q_1,q_2,1)/S$，自内积为负一；第二基本式的矩阵可按定向约定取 $\pm D^2v/S$，其行列式不依赖整体符号。由于法向为类时，环境平坦的 Gauss 方程附加负号，且 $\det g_v^-=S^2$，所以

$$
K_v^-=-\frac{\det D^2v}{S^4}=-\det D^2u=-W^4K_u.
\tag{42.7}
$$

若 $\det D^2u<0$，欧氏极小图在该点有负 Gauss 曲率，而它的 Lorentz 对偶为正曲率；两曲率绝对值相差 $W^4$，而不是单纯符号反转。从极小方程等价的零平均曲率和正定诱导度量还可知 $K_u\le0$，所以 $K_v^-\ge0$。只有平坦点（两主曲率都为零）同时有两份零 Gauss 曲率。

## 42.4 圆环上的两个典型例子

取 $a>0$。在 $r=\sqrt{x^2+y^2}>a$ 上，悬链面的一支极小图为

$$
u(r)=a\,\operatorname{arcosh}(r/a).
$$

其梯度 $p=a(r^2-a^2)^{-1/2}e_r$，$W=r/\sqrt{r^2-a^2}$，故 $P=(a/r)e_r$，散度为 $\frac1r\frac d{dr}(r a/r)=0$。旋转后共轭梯度为 $(a/r)e_\theta$，在任何可选定极角单值的扇形域中可取 $v=a\theta$，且因 $r>a$ 有 $\lvert\nabla v\rvert=a/r<1$。沿半径 $R>a$ 的逆时针圆，共轭一形式积分 $2\pi a$，所以整个外圆环上并不存在单值的该共轭函数。其梯度场作为一份闭但非精确形式仍良定义。

反过来，在 $r>0$ 的扇形或极角覆盖空间上取螺旋面的高度 $u=a\theta$，梯度 $p=(a/r)e_\theta$。归一化通量 $P=(a/\sqrt{r^2+a^2})e_\theta$，其散度为零，旋转后 $JP=-a(r^2+a^2)^{-1/2}e_r$。因此

$$
v(r)=-a\,\operatorname{arsinh}(r/a)+\mathrm{const}
\tag{42.8}
$$

可以全局定义于穿孔平面。它的梯度范数 $a/\sqrt{r^2+a^2}<1$ 对每个 $r>0$ 成立，却在 $r\downarrow0$ 时趋向一，故不能由此延拓成在原点附近光滑的类空极大图。注意源高度 $u=a\theta$ 本身在整个穿孔平面并非单值，我们只是利用它在极角覆盖上的微分 $\nabla u$ 能下降成全局向量场。两个例子说明必须将局部方程、全域原函数和在边界或孔洞处的类空正则性分开检查。

## 习题

<div data-mb-exercise="ch42-ex01">

**练习 42.1。** 对平面图 $u=3x+4y$，实际计算 $W$、共轭 $v$ 的梯度及一个原函数。写出两份诱导度量，并核对共形比。

</div>

<div data-mb-exercise="ch42-ex02">

**练习 42.2。** 若 $v=\lambda x$ 且 $0<\lambda<1$，求对偶 $u$；当 $\lambda\uparrow1$，该欧氏图的梯度怎样变化？这说明类空边界条件为何不能直接放宽到等号？

</div>

<div data-mb-exercise="ch42-ex03">

**练习 42.3。** 在某个极小图点满足 $\nabla u=0$ 且 $D^2u=\operatorname{diag}(c,-c)$（$c\ne0$）。用 (42.6) 计算共轭 Hessian、两份 Gauss 曲率和面积元比例。

</div>

<div data-mb-exercise="ch42-ex04">

**练习 42.4。** 对悬链面外部图的 $P=(a/r)e_r$，计算绕原点任意整数绕数 $n$ 的闭曲线的共轭周期。解释为何该周期可以等于零即使曲线不处处是半径常值的。

</div>

<div data-mb-exercise="ch42-ex05">

**练习 42.5。** 直接将 $v=-a\operatorname{arsinh}(r/a)$ 代入类空极大图方程，核对其归一化通量及散度。计算它的面积元，并给出从半径 $\delta$ 到 $R$ 的环带面积积分表达式。

</div>
