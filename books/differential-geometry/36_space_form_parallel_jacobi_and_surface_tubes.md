# 第三十六章　空间本身也弯曲时，薄壳体积怎样分辨环境曲率与曲面拓扑

在 Euclidean 空间中，平行曲面的面积变化来自原曲面的形算子，双侧管体积在三维时是一个只含一次项和三次项的多项式。若整个空间本身具有正或负曲率，沿法线的相邻测地线还会受到环境曲率影响。我们将用横向 Jacobi 方程替代 Euclidean 线性行列式，证明闭曲面的双侧管仍然只需面积、Euler 示性数和环境曲率就能精确计算。

## 36.1 常曲率环境的两种基本 Jacobi 解

设环境 $M^n$ 是完备黎曼流形，截面曲率恒为 $c\in\mathbb R$。定义两个标量函数

$$
s_c(t)=
\begin{cases}
\sin(\sqrt c\,t)/\sqrt c,&c>0,\\
t,&c=0,\\
\sinh(\sqrt{-c}\,t)/\sqrt{-c},&c<0,
\end{cases}
\qquad k_c(t)=s_c'(t).
$$

它们满足 $s_c'=k_c$、$k_c'=-cs_c$、$k_c^2+cs_c^2=1$；$s_c$ 为奇函数，$k_c$ 为偶函数。最后一个等式来自求导后等于零，再利用 $t=0$ 的初始值。

令 $\Sigma^{n-1}\subset M$ 为光滑紧嵌入无边界超曲面，假设给定全局单位法向 $\nu$，按[第三十四章](34_parallel_hypersurfaces_and_symmetric_tube_volume.md)的符号记形算子 $S=-\nabla\nu$。法向指数映射

$$
F(p,t)=\exp_p(t\nu_p)
$$

在零截面的微分为 $(v,a)\mapsto v+a\nu_p$，因此在统一足够小的区间内是微分同胚到其像。这里仍使用紧性与逆函数定理排除不同法线在任意小距离的相交；完备性及紧性保证最近点存在，最近点的最短连线与超曲面正交。因此在进一步缩小的法向单射半径内，像为真正的度量管。

固定 $p$ 及 $v\in T_p\Sigma$，由过 $p$ 的曲线引出的法向测地线变分给出 Jacobi 场 $Y(t)$，初值为 $Y(0)=v$、$\nabla_tY(0)=-S_pv$。该场及其导数均正交于法线测地速度：与速度的内积满足二阶导数为零并有两个零初值。以 $P_t$ 表示法线上的平行搬运，常曲率 Jacobi 方程（见[第十一章](11_geodesic_variations_and_jacobi_fields.md)）于是化为 $y''+cy=0$，从而

$$
Y(t)=P_t\big(k_c(t)I-s_c(t)S_p\big)v.
\tag{36.1}
$$

若 $v$ 是初始主方向，特征值为 $\kappa_i$，则横向系数为 $h_i(t)=k_c(t)-s_c(t)\kappa_i$。在足够小的区间内各 $h_i>0$，故法向坐标体积密度为

$$
dV=\prod_{i=1}^{n-1}h_i(t)\,dA\,dt.
\tag{36.2}
$$

这是完整的局部形变公式，而非在 $t=0$ 处的有限阶 Taylor 近似。

## 36.2 Riccati 方程与环境焦点

在法向坐标中，平行曲面的单位法向为 $\partial_t F$。测地线变分的两个参数方向交换，因此 $\nabla_Y\partial_t F=\nabla_tY$。由形算子负号约定，沿平行搬运后的主方向有

$$
\kappa_i(t)=-\frac{h_i'(t)}{h_i(t)}
=\frac{c\,s_c(t)+k_c(t)\kappa_i}{k_c(t)-s_c(t)\kappa_i}.
\tag{36.3}
$$

由于 $h_i''=-c h_i$，直接求导可得

$$
\kappa_i'(t)=c+\kappa_i(t)^2.
\tag{36.4}
$$

当 $c=0$ 就是 Euclidean 平行曲率分式。当 $c>0$，即使原超曲面的一条主方向平直（$\kappa_i=0$），沿法线仍会在 $k_c(t)=0$ 处遇到焦点；这次聚焦来自环境而不是初始曲率。若 $c<0$ 且 $\kappa_i=0$，横向长度反而按双曲余弦增长。以上述因子判断的是局部微分退化，不代替全局法向单射半径条件。

## 36.3 三维闭曲面的对称管体积

现在 $n=3$。令 $\Sigma$ 的内在 Gauss 曲率为 $K$。Gauss 方程为

$$
K=c+\kappa_1\kappa_2.
$$

为核对环境项和符号，可取主方向正交单位基 $e_1,e_2$。环境联络分解为切联络加 $\langle Su,v\rangle\nu$，且 $\nabla_u\nu=-Su$。将这一分解两次代入环境曲率，切向曲率收缩给 $K=\langle R^M(e_1,e_2)e_2,e_1\rangle+\langle Se_1,e_1\rangle\langle Se_2,e_2\rangle-\langle Se_1,e_2\rangle^2$，即上式。

于是横向 Jacobian 可写为

$$
\begin{aligned}
h_1h_2
&=k_c^2-(\kappa_1+\kappa_2)k_cs_c+(K-c)s_c^2\\
&=(k_c^2-cs_c^2)-(\kappa_1+\kappa_2)k_cs_c+Ks_c^2.
\end{aligned}
$$

对 $-\varepsilon<t<\varepsilon$ 积分，第二项奇性消去，而第一项恰是 $(s_ck_c)'$。记 $A=\operatorname{Area}(\Sigma)$，用 [Gauss–Bonnet](19_gauss_bonnet_with_boundary_and_corners.md) 得

$$
\boxed{
\operatorname{Vol}(\operatorname{Tube}_\varepsilon\Sigma)
=2A\,s_c(\varepsilon)k_c(\varepsilon)
+4\pi\chi(\Sigma)\int_0^\varepsilon s_c(t)^2\,dt.}
\tag{36.5}
$$

这里 $\varepsilon$ 只在统一法向单射半径内使用。它对常曲率环境给出精确等式。即使同一环境内两张曲面的局部外曲率差异很大，只要面积和 Euler 示性数一致，在二者共同允许的小半径内便有相同的对称管体积。

作小半径展开，$s_c(t)=t-ct^3/6+O(t^5)$，$k_c(t)=1-ct^2/2+O(t^4)$。因此

$$
\operatorname{Vol}(\operatorname{Tube}_\varepsilon\Sigma)
=2A\varepsilon+\frac43(\pi\chi(\Sigma)-cA)\varepsilon^3
+O(\varepsilon^5).
$$

所以在三维空间形中，即使仍能从体积恢复 Euler 示性数，也必须把环境曲率乘面积的贡献分离掉。若 $c=0$，退回第三十四章的精确三次多项式。

## 36.4 赤道与测地球面的检验

取单位三维球面 $S^3$，$\Sigma=S^2$ 为一个大球面赤道。它全测地，故 $\kappa_1=\kappa_2=0$，并且 $A=4\pi,\chi=2$。由 (36.2)，在 $0<\varepsilon<\pi/2$ 时体积等于 $4\pi\int_{-\varepsilon}^{\varepsilon}\cos^2t\,dt=4\pi(\varepsilon+\sin\varepsilon\cos\varepsilon)$；式 (36.5) 给出相同结果。

在曲率 $c$ 的单连通空间形中，测地球面半径 $R$ 若位于正常极坐标范围内，其外法线沿径向，面积为 $4\pi s_c(R)^2$，主曲率为 $-k_c(R)/s_c(R)$。将其代入 (36.2)，体积因子等于 $s_c(R+t)^2/s_c(R)^2$，故管体积正是两个同心测地球体积之差。这里用到的加法恒等式

$$
s_c(R+t)=s_c(R)k_c(t)+k_c(R)s_c(t)
$$

可视为同一常系数 Jacobi 方程的两个不同初值表达。

## 习题

<div data-mb-exercise="ch36-ex01">

**练习 36.1。** 令 $c=-1$、初始主曲率 $\kappa=0$。求 $h(t),\kappa(t)$，并检查 Riccati 方程。若 $\kappa$ 改为一，又会发生什么？

</div>

<div data-mb-exercise="ch36-ex02">

**练习 36.2。** 对曲率 $c=1$ 的环境，设 $\kappa=1$。计算离零最近的正向焦点位置，说明它不能直接当作整个曲面的法向单射半径。

</div>

<div data-mb-exercise="ch36-ex03">

**练习 36.3。** 在曲率 $-1$ 的三维双曲空间形中取半径 $R$ 的测地球面，求双侧厚度 $\varepsilon<R$ 的管体积明式，并核对 (36.5)。

</div>

<div data-mb-exercise="ch36-ex04">

**练习 36.4。** 对曲率 $c=1$ 的单位球面环境中的闭曲面，若两次不同正的小半径测量已知，怎样由两次对称管体积唯一确定面积和 Euler 示性数？证明所用两个函数在任意两种允许的 $0<\varepsilon_1<\varepsilon_2<\pi/2$ 上的系数行列式不为零。

</div>

<div data-mb-exercise="ch36-ex05">

**练习 36.5。** 写出曲面两侧各自厚度 $\varepsilon$ 的管体积之差（以正法向一侧减负法向一侧），用 $\int_\Sigma(\kappa_1+\kappa_2)dA$ 表示。检查法向反转后的符号。

</div>

[查看本章题解](SOLUTIONS.md#第三十六章)
