# 第十八章　曲面联络形式与平行移动回转

沿定向曲面闭路平行移动的向量在返回初始点时，可能相对于其初始方向发生旋转。向量关于局部正交标架的角坐标依赖标架，而闭路平行移动给出的旋转是内蕴对象，其旋转角按模整周理解。本章以联络一形式描述 Levi–Civita 联络，建立曲率形式与 Gauss 曲率的关系，并由 Stokes 定理导出闭路回转角的曲率积分公式。

## 18.1 定向正交标架与联络形式

设 $(M,g)$ 是有向二维黎曼流形，$J$ 表示每个切平面内从正向第一单位向量到第二单位向量的逆时针直角旋转。令 $e_1,e_2=Je_1$ 为开集 $U$ 上的一组光滑定向正交单位标架，定义**联络一形式**
$$
\omega(X)=\langle\nabla_X e_1,e_2\rangle .
$$
由 $\langle e_i,e_i\rangle=1$、$\langle e_1,e_2\rangle=0$ 的微分，
$$
\nabla_X e_1=\omega(X)e_2,\qquad
\nabla_X e_2=-\omega(X)e_1 .
\tag{18.1}
$$
以角 $\theta$ 旋转标架，即 $e'_1=\cos\theta\,e_1+\sin\theta\,e_2$、$e'_2=Je'_1$。求导并用 (18.1)，得到
$$
\omega'=\omega+d\theta .
\tag{18.2}
$$
若标架变换的角参数仅能作为圆值函数全局定义，则公式在每个局部实值角提升下成立。两个提升局部相差整数周，其微分相同，故 $\omega'-\omega$ 是全域一形式。沿闭曲线取连续的实角提升并按有限局部区间求导，积分等于提升的终末角之差；由于起终点对应同一圆值角，该差为 $2\pi$ 的整数倍，且可能非零。因此此一形式未必是全域实值函数的微分。

**命题 18.1（二维曲率形式）。** 按第 10 章的曲率约定，若 $K=\langle R(e_1,e_2)e_2,e_1\rangle$，$dA$ 为正向面积形式，则
$$
d\omega=-K\,dA .
\tag{18.3}
$$

**证明。** 展开 $R(X,Y)e_1=\nabla_X\nabla_Y e_1-\nabla_Y\nabla_X e_1-\nabla_{[X,Y]}e_1$。两项中沿 $e_1$ 的 $\omega(X)\omega(Y)$ 相消，沿 $e_2$ 的系数为 $X[\omega(Y)]-Y[\omega(X)]-\omega([X,Y])$。该式等于 $d\omega(X,Y)$：在局部坐标写 $\omega=a_i\,dx^i$、$X=X^i\partial_i$、$Y=Y^j\partial_j$（重复指标求和），前两项用乘积法则展开，其中对向量分量求导的部分恰为 $\omega([X,Y])$，余下 $(\partial_i a_j-\partial_j a_i)X^iY^j$；由第五章外微分坐标公式，这就是 $d\omega(X,Y)$。所以 $\langle R(e_1,e_2)e_1,e_2\rangle=d\omega(e_1,e_2)$。曲率在最后两个位置反对称，故这个量是 $-K$。因为 $dA(e_1,e_2)=1$，得 (18.3)。$\square$

## 18.2 平行移动的回转角

给一条分段光滑曲线 $\gamma:[0,1]\to U$，把沿它的单位向量写成
$$
V(t)=\cos\phi(t)\,e_1(\gamma(t))+\sin\phi(t)\,e_2(\gamma(t)),
$$
其中 $\phi(t)$ 是沿区间选的一条连续实角；对连续分段光滑的单位场，局部实角提升可在分段上选为光滑，沿区间以相差整数周的方式连续拼接，故可在各段内求导。式 (18.1) 给
$$
\nabla_{\dot\gamma}V=(\phi'(t)+\omega(\dot\gamma(t)))JV .
\tag{18.4}
$$
因此平行条件就是 $\phi'(t)=-\omega(\dot\gamma(t))$，在分段光滑的拼接点用连续性传递角度。当 $\gamma(0)=\gamma(1)$ 时，始末标架相同，平行搬运的旋转角 $\mathfrak h(\gamma)$ 是一个模 $2\pi$ 类，并满足
$$
\mathfrak h(\gamma)=-\int_\gamma\omega\pmod{2\pi}.
\tag{18.5}
$$
沿闭路的平行移动产生一个保内积且保取向的线性自同构，即 **holonomy** 所描述的平行移动回转。更换标架造成的角度差是整数周，不改变该旋转。反向闭路的回转角为原角的负类。若闭曲线不能包含于单个标架的定义域，则须分段解平行移动方程并在拼接点变换标架；所得始末向量仍可在同一切空间比较。

**定理 18.2（有边界区域的回转公式）。** 若 $D$ 是定向曲面中的紧区域，具有分段光滑边界（允许有限个角点），其整个邻域有一组光滑定向正交单位标架，且 $\partial D$ 是一条带诱导正向的分段光滑简单闭曲线，则
$$
\mathfrak h(\partial D)=\int_D K\,dA\pmod{2\pi}.
\tag{18.6}
$$

**证明。** 这里引用一般曲面上的 Stokes 定理：对定向紧二维光滑区域（允许上述分段光滑边界）及在其邻域定义的光滑一形式，外微分的区域积分等于该形式沿诱导取向边界的积分。第六章证明了其矩形版本，此处使用的是标准的曲面版本。由 (18.5)、此 Stokes 定理与 (18.3)，$-\int_{\partial D}\omega=-\int_Dd\omega=\int_DK\,dA$。这里正向边界指曲面留在行进方向左侧。若改用反向闭路，左端取负，右侧也应使用反向的区域取向。$\square$

**例 18.3（球面纬线）。** 单位球去掉两极后，取余纬 $\vartheta\in(0,\pi)$、经度 $\lambda\bmod2\pi$。度量为 $d\vartheta^2+\sin^2\vartheta\,d\lambda^2$，取 $d\vartheta\wedge d\lambda$ 为正向。令 $e_1=\partial_\vartheta$，$e_2=(\sin\vartheta)^{-1}\partial_\lambda$。由度量联络得 $\nabla_{\partial_\lambda}\partial_\vartheta=\cos\vartheta\,e_2$，故 $\omega=\cos\vartheta\,d\lambda$。沿余纬固定且经度递增的闭曲线，回转角为 $-2\pi\cos\vartheta$ 模 $2\pi$，即 $2\pi(1-\cos\vartheta)$ 模 $2\pi$。后一表达式为北侧球冠的面积，与 $K=1$ 的曲率积分一致。由于经纬标架在北极奇异，不能用此标架直接在整个球冠上应用 Stokes 定理；二者的相等是模整数周意义下的旋转角相等。

![单位球面正向三角形闭路及其回转](figures/18_spherical_triangle_holonomy.svg)

另一个具体实例为单位球面上由 $N=(0,0,1)$、$A=(1,0,0)$、$B=(0,1,0)$ 确定的球面八分之一三角形。边界 $N\to A\to B\to N$ 按球面外向定向为正，面积为 $4\pi/8=\pi/2$。初始向量 $e_x$ 沿 $N\to A$ 是测地线的单位切向，到 $A$ 时为 $-e_z$；沿赤道 $A\to B$，常环境向量 $-e_z$ 始终切于球面并平行；沿 $B\to N$，它等于该测地线切向的相反向量，故返回 $N$ 时成为 $e_y$。在北极正向切平面 $(e_x,e_y)$ 中，这正是 $+\pi/2$ 的回转，与该区域的曲率积分相符。

## 18.3 共形度量的曲率公式

**命题 18.4（平面共形坐标的曲率）。** 若在正向坐标 $(x,y)$ 中
$$
g=e^{2u}(dx^2+dy^2),
$$
则对标架 $e_1=e^{-u}\partial_x,e_2=e^{-u}\partial_y$，
$$
\omega=-u_y\,dx+u_x\,dy,\qquad K=-e^{-2u}(u_{xx}+u_{yy}).
\tag{18.7}
$$

**证明。** 从第 8 章的度量联络系数计算，
$\nabla_{\partial_x}\partial_x=u_x\partial_x-u_y\partial_y$，
$\nabla_{\partial_y}\partial_x=u_y\partial_x+u_x\partial_y$。
对 $e^{-u}\partial_x$ 分别作两个坐标方向的协变导数时，$\partial_x$ 分量与 $e^{-u}$ 的导数项抵消，得 $-u_y e_2$ 和 $u_x e_2$，从而确定 $\omega$。计算外微分得 $d\omega=(u_{xx}+u_{yy})\,dx\wedge dy$；由 $dA=e^{2u}dx\wedge dy$ 及 (18.3) 即得曲率公式。$\square$

因此，在定理 (18.6) 的条件下，闭路平行移动的回转角既可由边界上的联络积分求得，也可由区域内的曲率积分求得。下一章将讨论边界切向量场的协变变化及相应的 Gauss–Bonnet 公式。

对照阅读：Danny Calegari，[Riemannian Geometry Notes：曲率形式与 Gauss–Bonnet](https://math.uchicago.edu/~dannyc/courses/riem_geo_2013/riem_geo_notes.pdf#page=44)。

## 习题

[查看本章题解](SOLUTIONS.md#第十八章)

<div data-mb-exercise="ch18-ex01">

**练习 18.1。** 在欧氏平面去掉原点后取径向单位向量与正向角向单位向量组成的标架。计算其联络形式及沿逆时针圆一周的积分，解释结果为什么不意味着欧氏平面上出现了非平凡平行回转。

</div>

<div data-mb-exercise="ch18-ex02">

**练习 18.2。** 在例 18.3 中分别计算 $\vartheta=\pi/3$ 与 $\vartheta=\pi/2$ 两条纬线的回转，使用同一正向，并与各自北侧球冠的面积比较。

</div>

<div data-mb-exercise="ch18-ex03">

**练习 18.3。** 令 $u=\log 2-\log(1+x^2+y^2)$。用 (18.7) 求该共形度量的 Gauss 曲率，不调用球面投影的几何解释。

</div>

<div data-mb-exercise="ch18-ex04">

**练习 18.4。** 在一个欧氏圆环用笛卡尔标架作起点，将标架沿极角 $\vartheta$ 旋转 $m\vartheta$，其中 $m\in\mathbb Z$。求新、旧联络形式的差和沿绕孔正向一周的周期。写出为什么该差只有在 $m=0$ 时才是全域上一个实值光滑函数的微分。

</div>

<div data-mb-exercise="ch18-ex05">

**练习 18.5。** 在曲面点 $p$ 附近取法坐标中的小测地盘 $D_r(p)$。将其正向边界的平行回转取趋向零的实角代表 $\widehat{\mathfrak h}(r)$。证明 $\widehat{\mathfrak h}(r)/(\pi r^2)\to K(p)$，明确解释为什么选择实角时没有整数周的干扰。

</div>
