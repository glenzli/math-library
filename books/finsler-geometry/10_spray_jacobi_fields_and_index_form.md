# 第十章　测地线怎样一起偏离：Jacobi 场与二阶变分

第五章只要给一个非零初速度，就能射出一条测地线。若把出发方向拨动一点，两条路线有时分得越来越开，有时又在前方碰到一起。要描述这种现象，不能只比较地图上坐标的二阶导数：把同一个点换一种坐标，连直路都可能出现非零的坐标加速度。本章先线性化测地方程，再找一份沿线求导的方法，使留下的「相对加速」不依赖坐标。最后用同一个算子写出能量的二阶变分，说明它怎样同时控制邻近轨道与共轭点。

## 10.1 从测地初值到一条线性方程

设 $F$ 是光滑强凸的 Finsler 度量，所有计算都在删去零速度的切丛上进行。令 $E=\frac12F^2$，$g_{ij}=E_{v^i v^j}$，把相应正定型写成 $g_v$。第五章的 Euler–Lagrange 方程在坐标 $x$ 下可写为
$$
\ddot x+2G(x,v)=0,\qquad v=\dot x,\qquad
2G^i=g^{ij}\bigl(E_{v^j x^k}v^k-E_{x^j}\bigr).
\tag{10.1}
$$
这里 $g^{ij}$ 是矩阵 $g$ 的逆，重复坐标指标求和。$G$ 在速度上正二次齐次；它是描述测地喷流的坐标系数，不主张 $G$ 本身是一个向量场。

设 $\gamma_s(t)$ 是一族用能量参数给出的非零速测地线，$J(t)=\partial_s\gamma_s(t)|_{s=0}$ 称为其 **Jacobi 场**。沿原测地线 $\gamma=\gamma_0$，对 (10.1) 求参数导数，得
$$
\ddot J+2N\dot J+2G_x J=0,\qquad
N^i{}_j=\frac{\partial G^i}{\partial v^j},\qquad
(G_x)^i{}_j=\frac{\partial G^i}{\partial x^j}.
\tag{10.2}
$$
反之，线性方程的任意指定初值 $(J(t_0),\dot J(t_0))$ 都可由局部测地变分得到：在 $t_0$ 的一个坐标图内，分别按这两份导数改变出发点和速度，再用非零速度处的光滑初值依赖。这样得到的变分导数与指定方程解有同一初值，故相同。若沿一个已定义的紧时间区间做这件事，给初值的扰动足够小就可保持各解在该区间内存在；原解的速度不碰到零，因而这里不需要指数映射在零速度处具有二阶光滑性。

**命题 10.1（沿测地线的协变求导）。** 定义
$$
\mathcal D_t J=\dot J+NJ,\qquad
R_v=2G_x-\dot N-N^2 ,
\tag{10.3}
$$
其中 $\dot N$ 是随原测地线的 $(x(t),v(t))$ 求导。则 $\mathcal D_tJ$ 是沿线的向量，$R_v$ 是 $T_xM$ 的线性自同态；Jacobi 方程可内在地写成
$$
\mathcal D_t^2J+R_vJ=0.
\tag{10.4}
$$

**证明。** 换坐标 $\widetilde x=\psi(x)$，令 $A=D\psi$。速度与变分向量在新坐标里为 $\widetilde v=Av,\widetilde J=AJ$；加速度满足 $\ddot{\widetilde x}=A\ddot x+D^2\psi(v,v)$。因此新喷流系数为
$$
\widetilde G(\widetilde x,\widetilde v)
=A G(x,v)-\tfrac12 D^2\psi(v,v).
$$
在固定 $x$ 时对 $v$ 求导，得 $\widetilde N A=AN-\dot A$，这里 $\dot A(w)=D^2\psi(v,w)$。所以
$$
\dot{\widetilde J}+\widetilde N\widetilde J
=A\dot J+\dot A J+(AN-\dot A)J=A(\dot J+NJ).
$$
再求一次 $\mathcal D_t$，展开 $\mathcal D_t^2J=\ddot J+2N\dot J+(\dot N+N^2)J$，即得 (10.4)。而任意曲线的残量 $\ddot x+2G$ 在换图时恰乘 $A$；沿一条残量为零的曲线将其线性化时，$A$ 的变分乘上零，故 (10.2) 左边在换图时也恰乘 $A$。与 $\mathcal D_t^2J$ 的换图式比较，便有 $\widetilde R_{\widetilde v}(AJ)=A R_v J$。沿测地线的 $\dot N$ 由 $(x,v)$ 决定，因为 $\dot x=v$、$\dot v=-2G(x,v)$。所以给定非零速度 $v$，式 (10.3) 已确定 $R_v$。

另有两个随手可检验的事实。正齐次性给 $Nv=2G$，故 $\mathcal D_tv=0$；原曲线作时间平移得到的变分场就是 $v$ 本身，所以 $R_vv=0$。后一句只需局部作时间平移，不需要测地线全局存在。

## 10.2 用能量二阶变分检查对称性

**定理 10.2（度量相容与指标型）。** 沿任一非零速测地线，
$$
\frac{d}{dt}g_v(J,K)
= g_v(\mathcal D_tJ,K)+g_v(J,\mathcal D_tK).
\tag{10.5}
$$
能量作用量在固定两端的变分场 $J,K$ 上的二阶变分为
$$
I(J,K)
=\int\left[g_v(\mathcal D_tJ,\mathcal D_tK)-g_v(J,R_vK)\right]\,dt .
\tag{10.6}
$$
特别地，$R_v$ 关于 $g_v$ 自伴。

**证明。** 在一张坐标图内记 $C_{ij}=E_{v^i x^j}$、$B_{ij}=E_{x^i x^j}$，并把变分向量写成列。动量 $E_v$ 的变分是 $g\dot J+CJ$，而 $E_x$ 的变分是 $C^{\mathsf T}\dot J+BJ$。因此 Euler–Lagrange 残量 $\frac d{dt}E_v-E_x$ 的线性化是
$$
g\ddot J+(\dot g+C-C^{\mathsf T})\dot J+(\dot C-B)J.
\tag{10.7}
$$
但残量本来就是 $g(\ddot x+2G)$，在原测地线上括号为零，故其线性化也等于 $g$ 乘 (10.2) 的左边。比较 $\dot J$ 系数得 $2gN=\dot g+C-C^{\mathsf T}$；与其转置相加，得到 $\dot g=gN+N^{\mathsf T}g$。代入 $\frac d{dt}(J^{\mathsf T}g K)$ 就是 (10.5)。

对固定两端的变分，能量的一阶变分是在 $\delta x$ 上求值的负 Euler–Lagrange 残量积分。沿测地线求第二次导数，残量为零使变分场本身的导数不贡献，得到
$$
-\int g_v(J,\mathcal D_t^2K+R_vK)\,dt .
$$
这一步可逐图计算：一阶残量与紧支撑的变分场配对是坐标无关的，因此可以把沿线的试探场用时间分片单位分开再相加。用 (10.5) 做一次分部积分，固定端点给边界项 $[g_v(J,\mathcal D_tK)]=0$，便得 (10.6)。因为作用量在给定测地线处有对称的二阶变分，(10.6) 的反对称部分必须为零。其第一项本来就对称，故对每一对支撑在内部小区间的试探场，
$$
\int\bigl[g_v(J,R_vK)-g_v(K,R_vJ)\bigr]\,dt=0.
$$
在时刻 $t_0$ 任取两个向量并光滑延拓，若被积差在 $t_0$ 非零，则它会在足够小的邻域保持严格同号；把两场乘上支撑在其中的同一非零截断，积分就不能为零。故对称性逐点成立。端点处由连续性也成立。

## 10.3 什么时候不同初速度撞到同一个一阶终点

给定从 $x$ 出发、初速度 $v_0\ne0$ 的测地线。在这里说 $\gamma(T)$ 沿这条测地线与起点**共轭**，指存在非零 Jacobi 场满足 $J(0)=J(T)=0$。这是一项沿指定测地线的判断；不能只由终点位置推断与别的路径是否共轭。

**命题 10.3（共轭与指数映射）。** 若这条测地线在 $[0,T]$ 上存在且 $T>0$，则上述共轭条件等价于
$$
d(\exp_x)_{Tv_0}:T_xM\longrightarrow T_{\gamma(T)}M
$$
有非零核，核维数等于两端均为零的 Jacobi 场空间的维数。

**证明。** 固定 $x$ 并将初速度改为 $v_0+s h$。正二次齐次性使相应的测地线在 $T$ 处等于 $\exp_x(T(v_0+s h))$。它的变分场满足 $J(0)=0$、$\mathcal D_tJ(0)=h$，且终点导数为 $d(\exp_x)_{Tv_0}(T h)$。反之，每个 $J(0)=0$ 的 Jacobi 场由这一初始导数唯一决定，也正可用这个初速度变分实现。因为乘 $T$ 可逆，得到核与场空间的线性同构。

**例题 10.4（换坐标产生加速度，不产生曲率）。** 实直线取欧氏长度并改用 $y=e^x$，$w=\dot y$。原来 $\ddot x=0$，所以 $\ddot y=w^2/y$。于是在新坐标中 $G(y,w)=-w^2/(2y)$、$N=-w/y$。沿测地线 $w/y$ 恒定，故 $\dot N=0$，而 $2G_y=w^2/y^2=N^2$，从而 $R_v=0$。一份原本表现为仿射函数的 Jacobi 场，换图后可有非零的坐标二阶导数；用 $\mathcal D_t^2$ 而不是 $\frac{d^2}{dt^2}$ 才能看出真实的相对加速仍为零。

对喷流曲率的标准坐标公式，可对照 [Shen, *Funk Metrics and R-Flat Sprays*](https://arxiv.org/abs/math/0109037) 的预备部分。下一章只用这里已推出的 $R_v$，从两维切平面读出旗曲率。

## 习题

[查看本章题解](SOLUTIONS.md#第十章)

<div data-mb-exercise="ch10-ex01">

**练习 10.1。** 在向量空间上给一个与位置无关的光滑强凸 Minkowski 范数，允许它不可逆。求 $G,N,R_v$ 和沿非零速直线的 Jacobi 场，判定有无共轭点，并给固定端点非零变分场的 $I(J,J)$ 的符号。

</div>

<div data-mb-exercise="ch10-ex02">

**练习 10.2。** 沿例题 10.4 的 $y(t)=e^{x_0+at}$（$a\ne0$），把欧氏 Jacobi 场 $c+dt$ 换成 $y$ 坐标。直接计算它的两次协变导数，并给出一个普通二阶坐标导数不为零的例子。

</div>

<div data-mb-exercise="ch10-ex03">

**练习 10.3。** 在区间取黎曼度量 $h(x)^2\,dx^2$，$h>0$ 光滑。由 (10.1) 求 $G,N$，直接核对 (10.5)，再用 (10.3) 计算 $R_v$。为什么这个结果不要求 $h$ 为常数？

</div>

<div data-mb-exercise="ch10-ex04">

**练习 10.4。** 对任一非零速测地线 $\gamma$，构造实际的测地变分，其 Jacobi 场是 $(a+bt)v$。用方程独立核对，并解释非零切向 Jacobi 场为什么不能在两个不同时间同时为零。

</div>

<div data-mb-exercise="ch10-ex05">

**练习 10.5。** 对黎曼能量 $E(x,y;v_x,v_y)=\frac12(v_x^2+\cosh^2 x\,v_y^2)$，检验 $(x,y)=(0,t)$ 是测地线。在此线上算 $N$ 和 $R_v$，写出法向 Jacobi 方程并判定共轭点。

</div>
