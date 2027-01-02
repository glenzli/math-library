# 第三十六章　常曲率环境中的法向 Jacobi 场与曲面管体积

在欧氏空间中，平行超曲面的面积变化由初始形算子决定，对称双侧管体积在三维情形为三次多项式。常曲率黎曼流形中，环境曲率也影响法向测地线的横向 Jacobi 变化。本章推导相应形算子演化及体积密度公式，并将闭曲面的对称管体积表示为面积、Euler 示性数和环境曲率的函数。

## 36.1　常曲率环境中的法向 Jacobi 方程

设环境 $M^n$ 是连通、无边界的完备黎曼流形，$n\ge2$，截面曲率恒为 $c\in\mathbb R$。定义两个标量函数

$$
s_c(t)=
\begin{cases}
\sin(\sqrt c\,t)/\sqrt c,&c>0,\\
t,&c=0,\\
\sinh(\sqrt{-c}\,t)/\sqrt{-c},&c<0,
\end{cases}
\qquad k_c(t)=s_c'(t).
$$

它们满足 $s_c'=k_c$、$k_c'=-cs_c$、$k_c^2+cs_c^2=1$；其中 $s_c$ 为奇函数，$k_c$ 为偶函数。最后一个恒等式由左侧导数为零及 $t=0$ 的初值推出。

令 $\Sigma^{n-1}\subset M$ 为光滑紧嵌入无边界超曲面，假设给定全局单位法向 $\nu$，按[第三十四章](34_parallel_hypersurfaces_and_symmetric_tube_volume.md)的符号记形算子 $S=-\nabla\nu$。法向指数映射

$$
F(p,t)=\exp_p(t\nu_p)
$$

在零截面的微分为 $(v,a)\mapsto v+a\nu_p$，由紧性可取统一小区间使微分处处可逆。若在任意小区间仍非单射，选取两列不同原像，法向参数均趋于零且像相同；取紧子列使底点收敛，由指数映射连续性知底点极限相同，遂违反该零截面点附近的逆函数定理。故在统一小区间内，法向指数映射是到其像的微分同胚。对距 $\Sigma$ 足够近的点 $x$，紧性保证距离在某 $p\in\Sigma$ 处取得，由 Hopf–Rinow 定理有从 $p$ 到 $x$ 的最短测地线。若距离非零，长度的第一变分、起点可沿超曲面任意方向变动而终点固定，给出该测地线与超曲面正交；距离为零时取零参数。因此 $x=F(p,t)$，其中 $|t|$ 等于距离。反之对任一单射区间内的法向表示 $F(p,t)$，距离至多为 $|t|$，其最近点也给出区间内的法向表示；由单射性知最近点与距离分别为 $p$ 和 $|t|$。故像恰为度量管。

固定 $p$ 和 $v\in T_p\Sigma$，由经过 $p$ 的曲线引出的法向测地线变分给出 Jacobi 场 $Y(t)$，其初值为 $Y(0)=v$、$\nabla_tY(0)=-S_pv$。该场及其导数均正交于法向测地线速度，因为该场与测地速度的内积满足二阶导数为零及两个零初值；再求一阶导数即得 $\nabla_tY$ 与速度也正交。初始导数公式使用 $\nabla_v\nu=-Sv$ 及无挠联络的变分导数交换关系。记 $P_t$ 为沿法向测地线的平行移动，常曲率情形的 Jacobi 方程（见[第十一章](11_geodesic_variations_and_jacobi_fields.md)）化为 $y''+cy=0$，从而

$$
Y(t)=P_t\big(k_c(t)I-s_c(t)S_p\big)v.
\tag{36.1}
$$

若 $v$ 是初始主方向，特征值为 $\kappa_i$，则横向系数为 $h_i(t)=k_c(t)-s_c(t)\kappa_i$。在足够小的区间内各 $h_i>0$，由紧性可统一取这样的区间。平行移动后的主方向仍为正交单位基，且与法向速度正交；微分的列分别为 $h_iP_te_i$ 及法向单位向量。故法向坐标体积密度为

$$
dV=\prod_{i=1}^{n-1}h_i(t)\,dA\,dt.
\tag{36.2}
$$

该式给出精确的局部面积与体积变换律，而非在 $t=0$ 处的有限阶 Taylor 近似。

## 36.2　形算子的 Riccati 方程与焦点

在法向坐标中，平行曲面的单位法向为 $\partial_t F$。测地线变分的两个参数方向交换，因此 $\nabla_Y\partial_t F=\nabla_tY$。由形算子负号约定，因 $Y=h_iP_te_i$ 且 $\nabla_tY=h_i'P_te_i$，沿平行移动后的主方向有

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

当 $c=0$ 时，式 (36.3) 退化为欧氏平行曲率公式。当 $c>0$ 时，即使初始主曲率为零（$\kappa_i=0$），该主方向的法向 Jacobi 场仍在 $k_c(t)=0$ 处为零（最小正根为 $\pi/(2\sqrt c)$），对应法向指数映射的局部微分退化，此处退化由环境曲率导致。当 $c<0$ 且 $\kappa_i=0$ 时，横向长度倍率按双曲余弦函数增长。以上因子只判定局部微分退化，不能替代全局法向单射半径条件。

## 36.3　三维闭曲面的对称管体积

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

对 $-\varepsilon<t<\varepsilon$ 积分，第二项为奇函数，积分为零；第一项为 $(s_ck_c)'$，其积分为 $2s_c(\varepsilon)k_c(\varepsilon)$。记 $A=\operatorname{Area}(\Sigma)$，由 [Gauss–Bonnet](19_gauss_bonnet_with_boundary_and_corners.md) 得

$$
\boxed{
\operatorname{Vol}(\operatorname{Tube}_\varepsilon\Sigma)
=2A\,s_c(\varepsilon)k_c(\varepsilon)
+4\pi\chi(\Sigma)\int_0^\varepsilon s_c(t)^2\,dt.}
\tag{36.5}
$$

此处 $\varepsilon$ 必须小于一致法向单射半径。该式是常曲率环境中的精确等式；同一环境中，面积和 Euler 示性数均相同的两张闭曲面，在共有的允许半径范围内具有相同的对称管体积。

作小半径展开，$s_c(t)=t-ct^3/6+O(t^5)$，$k_c(t)=1-ct^2/2+O(t^4)$。因此

$$
\operatorname{Vol}(\operatorname{Tube}_\varepsilon\Sigma)
=2A\varepsilon+\frac43(\pi\chi(\Sigma)-cA)\varepsilon^3
+O(\varepsilon^5).
$$

因此，在三维空间形中，利用对称管体积恢复 Euler 示性数时须分离环境曲率与面积的乘积所产生的项。当 $c=0$ 时，该式退化为第三十四章的精确三次多项式。

## 36.4　赤道与测地球面的体积公式

取单位三维球面 $S^3$，$\Sigma=S^2$ 为一个大球面赤道。它全测地，故 $\kappa_1=\kappa_2=0$，并且 $A=4\pi,\chi=2$。由 (36.2)，在 $0<\varepsilon<\pi/2$ 时体积等于 $4\pi\int_{-\varepsilon}^{\varepsilon}\cos^2t\,dt=4\pi(\varepsilon+\sin\varepsilon\cos\varepsilon)$；式 (36.5) 给出相同结果。

在曲率 $c$ 的单连通空间形中，测地球面半径 $R$ 若位于正常极坐标范围内，其外法线沿径向，面积为 $4\pi s_c(R)^2$，主曲率为 $-k_c(R)/s_c(R)$。将其代入 (36.2)，体积因子等于 $s_c(R+t)^2/s_c(R)^2$，若 $R-\varepsilon>0$ 且 $R+\varepsilon$ 仍处在原球心的正常极坐标半径内，则相应管体积正是两个同心测地球体积之差。特别地，正曲率的完整单连通空间形还须保持 $R+\varepsilon<\pi/\sqrt c$；不应将公式解释为越过球心或对跖点仍有单射法向坐标。这里用到的加法恒等式

$$
s_c(R+t)=s_c(R)k_c(t)+k_c(R)s_c(t)
$$

该加法恒等式由两侧满足相同的常系数 Jacobi 方程及相同初值推出。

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
