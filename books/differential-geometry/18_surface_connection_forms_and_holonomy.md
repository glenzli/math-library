# 第十八章　沿曲面转一圈，平行搬运的箭头为何没有回正

把一个箭头沿球面搬运，要求它在每一小步都不主动转向。绕一条闭路回来，箭头却未必指向原来的方向。这里有两种角度容易混淆：一是箭头相对于手边所选坐标标架转了多少，二是箭头相对于它自己出发的方向转了多少。前者会因换标架而变，后者取整周模以后不变。本章把 Levi–Civita 联络写成一个记录标架旋转速率的一形式，由它分清标架转角和平行搬运的转角，再用 Stokes 定理说明为什么小圈的搬运误差正是圈内曲率的积分。

## 18.1 定向决定旋转的正方向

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
若整体上只能把换框角看成一个圆值函数，公式可在每个局部的实角提升下成立。两个提升相差整数周，微分相同，故 $\omega'-\omega$ 在全域仍有定义。一条闭曲线上它的积分可以是非零的 $2\pi$ 整数倍，不宜把它一概当成全域实函数的微分。

**命题 18.1（二维曲率形式）。** 按第 10 章的曲率约定，若 $K=\langle R(e_1,e_2)e_2,e_1\rangle$，$dA$ 为正向面积形式，则
$$
d\omega=-K\,dA .
\tag{18.3}
$$

**证明。** 展开 $R(X,Y)e_1=\nabla_X\nabla_Y e_1-\nabla_Y\nabla_X e_1-\nabla_{[X,Y]}e_1$。两项中沿 $e_1$ 的 $\omega(X)\omega(Y)$ 相消，沿 $e_2$ 的系数为 $X[\omega(Y)]-Y[\omega(X)]-\omega([X,Y])=d\omega(X,Y)$。所以 $\langle R(e_1,e_2)e_1,e_2\rangle=d\omega(e_1,e_2)$。曲率在最后两个位置反对称，故这个量是 $-K$。因为 $dA(e_1,e_2)=1$，得 (18.3)。$\square$

## 18.2 平行搬运读角度的回差

给一条分段光滑曲线 $\gamma:[0,1]\to U$，把沿它的单位向量写成
$$
V(t)=\cos\phi(t)\,e_1(\gamma(t))+\sin\phi(t)\,e_2(\gamma(t)),
$$
其中 $\phi(t)$ 是沿区间选的一条连续实角。式 (18.1) 给
$$
\nabla_{\dot\gamma}V=(\phi'(t)+\omega(\dot\gamma(t)))JV .
\tag{18.4}
$$
因此平行条件就是 $\phi'(t)=-\omega(\dot\gamma(t))$，在分段光滑的拼接点用连续性传递角度。当 $\gamma(0)=\gamma(1)$ 时，始末标架相同，平行搬运的旋转角 $\mathfrak h(\gamma)$ 是一个模 $2\pi$ 类，并满足
$$
\mathfrak h(\gamma)=-\int_\gamma\omega\pmod{2\pi}.
\tag{18.5}
$$
这就是沿闭路的**holonomy**（平行搬运的回转）。换标架后只增加整数周，不改变同一个回转。反向沿路走得到角度的负类。若闭路不包含在一张标架的定义域内，可以分段解平行方程并在拼接处换框；始末回转仍可比较，但不能在整条路上直接套一张不存在的标架。

**定理 18.2（有边界区域的回转公式）。** 若紧有向区域 $D$ 的整个邻域有一组定向单位标架，且 $\partial D$ 是一条正向分段光滑简单闭曲线，则
$$
\mathfrak h(\partial D)=\int_D K\,dA\pmod{2\pi}.
\tag{18.6}
$$

**证明。** 由 (18.5)、Stokes 公式与 (18.3)，$-\int_{\partial D}\omega=-\int_Dd\omega=\int_DK\,dA$。这里正向边界指曲面留在行进方向左侧。若改用反向闭路，左端取负，右侧也应使用反向的区域取向。$\square$

**例 18.3（球面纬线）。** 单位球去掉两极后，用余纬 $\vartheta\in(0,\pi)$ 和经度 $\lambda\bmod2\pi$。度量为 $d\vartheta^2+\sin^2\vartheta\,d\lambda^2$，定向取 $d\vartheta\wedge d\lambda$ 为正。取 $e_1=\partial_\vartheta$，$e_2=(\sin\vartheta)^{-1}\partial_\lambda$。由度量联络得 $\nabla_{\partial_\lambda}\partial_\vartheta=\cos\vartheta\,e_2$，故 $\omega=\cos\vartheta\,d\lambda$。沿余纬固定、经度增加的一周，回转为 $-2\pi\cos\vartheta$ 模 $2\pi$，即 $2\pi(1-\cos\vartheta)$ 模 $2\pi$。后一个数正是北侧球冠面积，与 $K=1$ 相符。经纬标架在北极奇异，不能用这张标架在整个球冠上直接做 Stokes；模整周换算恰好说明这个问题不能忽略。

## 18.3 共形改变会怎样修改曲率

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
分别对 $e^{-u}\partial_x$ 作协变导数时，$\partial_x$ 分量由 $e^{-u}$ 的导数抵掉，剩下 $-u_y e_2$ 和 $u_x e_2$，故给出 $\omega$。再求 $d\omega=(u_{xx}+u_{yy})\,dx\wedge dy$；与 $dA=e^{2u}dx\wedge dy$ 和 (18.3) 比较便得曲率。$\square$

这样一来，平行搬运可以先计算沿边的联络积分，也可以先算内部曲率再用 (18.6)。下一章让向量不再是平行的任意箭头，而是边界本身的切向量；这时它自己沿曲面的转动也必须记账。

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
