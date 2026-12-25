# 第三十二章　随落体一起走，邻近两条轨道为什么径向拉长、横向挤近

只看一条自由落体的测地线，它自己的加速度为零；把两条很近的自由落体轨道放在一起，它们的间距却会加速改变。要把这个差别解释清楚，需要随参考落体带着一组不自行转动的尺，再在这组尺上比较近邻。上一章用穿越地平线的坐标报告光的频率，本章沿用这张图，但不逐项展开曲率张量：时间平移和球面旋转已经给出三支几何上可见的分离场，足以读出整张潮汐算子。

## 1　沿径向落体带着一架正交尺

沿用[第十三章](13_schwarzschild_radial_light_and_regular_horizon_coordinates.md)的 $r_s>0$、$F=1-r_s/r$，取光速为一、时空符号为 $(+,-,-,-)$：
$$
 g=F\,dv^2-2\,dv\,dr-r^2(d\vartheta^2+\sin^2\vartheta\,d\varphi^2).
$$
令 $U=\dot v\,\partial_v+\dot r\,\partial_r$ 是由外部向内的单位径向类时测地线切向量，点表示固有时导数。沿轨道，以 $T=\partial_v$ 为时间平移 Killing 场，
$$
 E=g(T,U)=F\dot v-\dot r>0,\qquad
 \dot r^2=E^2-F,\qquad \dot v=\frac1{E-\dot r}.
$$
角位置固定，可用球面对称性取 $\vartheta=\pi/2$。定义
$$
 e_1=\dot v\,\partial_v+E\,\partial_r,\qquad
 e_2=r^{-1}\partial_\vartheta,\qquad e_3=r^{-1}\partial_\varphi .
$$

**命题 32.1（过地平线的平行正交架）。** 在参考测地线的每个 $r>0$ 上，$(U,e_1,e_2,e_3)$ 是正交归一架，且 $\nabla_U e_i=0$；在 $r=r_s$ 的穿越点上仍有意义。

**证明。** 径向两矢量的配对是
$$
 g(U,e_1)=\dot v(F\dot v-E-\dot r)=0,\qquad
 g(e_1,e_1)=\dot v(F\dot v-2E)=-1 .
$$
角向两矢量的归一性由球面块直接得到。沿径向轨道，角基的唯一相应连接系数为 $\Gamma^\vartheta_{r\vartheta}=\Gamma^\varphi_{r\varphi}=1/r$，与 $r^{-1}$ 的导数抵消，所以 $e_2,e_3$ 平行。$e_1$ 的协变导数没有角分量，因为径向块与角坐标无关。又由 $\nabla_U U=0$ 和内积不变性，$\nabla_U e_1$ 同时正交于 $e_1$ 与 $U$，故它也为零。最后在穿越点 $\dot r=-E,\ \dot v=1/(2E)$；度量、向量及架的分量都没有奇性。$\square$

这里 $e_1$ 是参考落体的径向空间尺，而不是用 Schwarzschild 外部静态观察者继续硬穿到内部。两种架的归一方式不同。

## 2　测地线族的导数满足一个线性方程

对一族用固有时参数化的测地线 $X(\tau,s)$，记 $U=\partial_\tau X$、$Y=\partial_s X$。在参考线 $s=0$ 上，$Y$ 是一阶分离向量。采用
$$
 R(A,B)C=\nabla_A\nabla_B C-\nabla_B\nabla_A C-\nabla_{[A,B]}C .
$$
由于两个参数方向交换、联络无挠，$\nabla_UY=\nabla_YU$。再微分一次，用 $\nabla_UU=0$ 得到 Jacobi 方程
$$
 \nabla_U^2Y=R(U,Y)U .
$$
我们只比较空间分离。若起初 $Y$ 正交于 $U$，相对速度也与 $U$ 正交，则 $g(Y,U)$ 及其导数一直为零：二阶导数是 $g(R(U,Y)U,U)=0$。因此可将 $Y$ 放进平行的三把空间尺，用普通固有时导数记录分量。

## 3　不展开所有曲率分量，只找三条实际的变化

时间平移是等距变换，沿平移方向移动参考测地线会得到附近测地线。因此 $T$ 限制在参考线上是 Jacobi 场。再减去同样满足 Jacobi 方程的切向场 $EU$，得空间 Jacobi 场
$$
 T-EU=-\dot r\,e_1 .
$$
恒等式可由 $1-E\dot v=-\dot r\,\dot v$ 验证。沿径向线有
$$
 \ddot r=-\frac{r_s}{2r^2},\qquad
 \dddot r=\frac{r_s}{r^3}\dot r .
$$
所以在 $\dot r\ne0$ 处，关于 $e_1$ 的项满足 $R(U,e_1)U=(r_s/r^3)e_1$。若轨道从一个有限半径静止释放，等式从下落区间连续延到起点；不用在 $\dot r=0$ 的点上做除法。

两支独立的角向变化来自恒定的空间旋转。选旋转轴使参考角点的切向量分别是 $\partial_\vartheta$、$\partial_\varphi$，沿径向参考线便得到 Jacobi 场 $r e_2,r e_3$。它们的二阶导数为 $\ddot r e_2,\ddot r e_3$，所以
$$
 R(U,e_2)U=-\frac{r_s}{2r^3}e_2,\qquad
 R(U,e_3)U=-\frac{r_s}{2r^3}e_3 .
$$

**结论。** 在该径向自由落体的平行架上，将任意空间 Jacobi 场写成 $Y=x e_1+y e_2+z e_3$，精确的一阶分离方程是
$$
 \ddot x=\frac{r_s}{r^3}x,\qquad
 \ddot y=-\frac{r_s}{2r^3}y,\qquad
 \ddot z=-\frac{r_s}{2r^3}z. \tag{32.1}
$$
证明并没有先假定潮汐矩阵对角；上面的三个独立几何变化，逐支给出了特征方向及系数。三个系数的和为零，但不等于各方向都没有相对加速度。地平线处的系数分别是 $1/r_s^2,-1/(2r_s^2),-1/(2r_s^2)$，有限而不为零；$r\downarrow0$ 的发散则不依赖于外部时标的选择。

在这个径向族里，固定 $r$ 时潮汐本征值不依赖 $E$，但沿时钟看到的函数 $r(\tau)$ 依赖初值。换成有角动量的参考线，不能借这个论证把 (32.1) 原样搬过去。平行架投影在圆参考轨道上的另一种做法可参见 [Philipp 等人的圆轨测地偏离计算](https://arxiv.org/abs/1508.06457)。

## 习题

<div data-mb-exercise="ch32-ex01">

**32.1　为什么 $U$ 本身的加速度不等于潮汐。** 由测地线族交换两个参数的关系推导 Jacobi 方程。说明把场 $Y$ 选成恒定倍数的 $U$ 时为什么给不出空间潮汐。

</div>

<div data-mb-exercise="ch32-ex02">

**32.2　在地平线直接核对架的归一。** 令 $r=r_s$、$\dot r=-E$。求 $\dot v$，并用这一点的径向度量 $-2\,dv\,dr$ 分别计算 $g(U,U)$、$g(U,e_1)$ 和 $g(e_1,e_1)$。

</div>

<div data-mb-exercise="ch32-ex03">

**32.3　同半径、不同落体能量。** 证明两个正能量径向落体在同一 $r$ 上测得相同的三个潮汐本征值；举例说明这不意味着两者的潮汐谱随固有时完全相同。

</div>

<div data-mb-exercise="ch32-ex04">

**32.4　时间平移为何要减去切向分量。** 核对 $T-EU=-\dot r e_1$ 并证明该场是 Jacobi 场。若起初由静止释放，这支场在起点会不会为零？它的导数呢？

</div>

<div data-mb-exercise="ch32-ex05">

**32.5　换回静态参照尺时发生什么。** 在 $r>r_s$ 的外部，用 $u_0=F^{-1/2}\partial_t$、$u_1=F^{1/2}\partial_r$ 作静态正交架。把 $U,e_1$ 写成其线性组合，核对这是一个径向 Lorentz 推动，并比较 $r\downarrow r_s$ 时这组分量和入射坐标分量的行为。

</div>

[查看习题解答](SOLUTIONS.md#第三十二章)
