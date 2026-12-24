# 第三十二章　测地线互相远离时，为什么仍有一半扰动会收缩

负曲率让两条起点相近、初始方向稍有偏差的测地线迅速分开。但若同时调整起始位置与初始速度，有些扰动向前反而变小。两句话并不矛盾，因为测地流的变量不只有位置，还包含选择的方向。把位置和速度放在同一张相空间表里，Jacobi 方程就能告诉我们：哪些起始数据会收缩，哪些会扩张，哪些只是把钟拨快一点。

## 32.1 把单位切丛上的变分写成两个向量

设 $M$ 为完备黎曼流形，$SM$ 为单位切丛；单位速测地流记为 $\phi_t(x,v)=(\gamma(t),\dot\gamma(t))$。在 $(x,v)$ 处，一个切向量由一族单位初速度 $(x(s),v(s))$ 产生，记作
$$
(u,w)=\left(x'(0),\frac{D}{ds}v(s)\bigg|_{s=0}\right),\qquad
w\perp v.
$$
正交条件来自 $|v(s)|=1$。用联络把这两个分量视作水平与竖直分量，Sasaki 范数在此写为 $\|(u,w)\|^2=|u|^2+|w|^2$。

令 $Y$ 为相应测地变分的 [Jacobi 场](11_geodesic_variations_and_jacobi_fields.md)。交换变分的协变导数可得
$$
d\phi_t(u,w)=(Y(t),D_tY(t)),\quad
Y(0)=u,\quad D_tY(0)=w.
\tag{32.1}
$$
Jacobi 方程中曲率项垂直于 $\dot\gamma$，因此 $\langle Y,\dot\gamma\rangle$ 的二阶导数为零，其一阶导初值又是 $\langle w,v\rangle=0$。所以切向分量只是一个常数乘 $\dot\gamma$，对应测地流本身的方向。横截扰动位于不变子空间
$$
\mathcal C_{(x,v)}=\{(u,w):u,w\perp v\}.
$$

## 32.2 常负曲率把横截数据拆成两种指数

取截面曲率恒等于 $-\kappa^2$，$\kappa>0$。沿测地线用平行移动 $P_t$ 将垂直空间认回起点，Jacobi 方程化为 $D_t^2Y=\kappa^2Y$。因而对 $u,w\perp v$，
$$
Y(t)=P_t\bigl(e^{\kappa t}u_++e^{-\kappa t}u_-\bigr),\qquad
u_\pm=\tfrac12\bigl(u\pm w/\kappa\bigr).
\tag{32.2}
$$

**定理 32.1（常负曲率的稳定与不稳定分裂）。** 在单位切丛上，
$$
T(SM)=E^-\oplus\mathbb R( v,0)\oplus E^+,\qquad
E^\pm_{(x,v)}=\{(u,\pm\kappa u):u\perp v\}.
\tag{32.3}
$$
三项都由测地流保持；沿 $E^-$ 向前恰以 $e^{-\kappa t}$ 缩小 Sasaki 范数，沿 $E^+$ 向后恰以 $e^{-\kappa t}$ 缩小。

**证明。** 先用 $u$ 在 $v$ 上的投影拆出流向分量，其余由 (32.2) 唯一分成两个指数项。若 $w=\pm\kappa u$，则在任意时刻 $D_tY=\pm\kappa Y$，所以流保持对应子空间，且 $P_t$ 保持范数，给出精确指数。对流方向，$Y(t)=\dot\gamma(t)$，$D_tY=0$，范数不变。反过来看，横截数据若含有非零的正指数分量，就不会向前有界；因而不能把任意位置扰动都叫作稳定扰动。

例如同时出发且只把初速度轻转一点，$u=0$ 而 $w\ne0$，两种分量都非零，远看主导的是扩张项。这正是熟悉的负曲率分离。若特意选择 $w=-\kappa u$，扩张项起初就被抵消；收缩描述的是另一类初始扰动。

## 32.3 成对的收缩与扩张保留一个交错配对

对两个横截 Jacobi 场 $Y,Z$，定义
$$
\mathcal W(Y,Z)=\langle Y,D_tZ\rangle-\langle D_tY,Z\rangle.
$$
由曲率算子的对称性，此表达式沿测地线不变：求导时一阶项抵消，余下的两个二阶项借 Jacobi 方程互相抵消。在初始数据上它是 $\langle u,w'\rangle-\langle w,u'\rangle$，在横截空间非退化。常曲率下，两个同属稳定的初始向量配对为零，两个同属不稳定的也为零；稳定向量 $(u,-\kappa u)$ 与不稳定向量 $(u',\kappa u')$ 的配对为 $2\kappa\langle u,u'\rangle$。收缩与扩张的指数相抵，正好保住这个配对。下一章将去掉曲率常数，用随轨道变化的斜率代替 $\pm\kappa$。

## 习题

[查看本章题解](SOLUTIONS.md#第三十二章)

<div data-mb-exercise="ch32-ex01">

**练习 32.1。** 给定横截数据 $(u,w)$，直接将它写成一个稳定向量加一个不稳定向量。验证这组分解唯一，不必先解微分方程。

</div>

<div data-mb-exercise="ch32-ex02">

**练习 32.2。** 若只扰动起始位置，即 $w=0$、$u\ne0$，求 $Y(t),D_tY(t)$。解释为什么起始方向不改也仍有扩张分量。

</div>

<div data-mb-exercise="ch32-ex03">

**练习 32.3。** 闭定向曲面上，设一条单位速周期测地线的周期为 $L$。在常曲率 $-\kappa^2$ 情形，求 $d\phi_L$ 在两个横截方向和流方向上的三个乘子。

</div>

<div data-mb-exercise="ch32-ex04">

**练习 32.4。** 直接对 $\mathcal W(Y,Z)$ 求导，复核它在任意曲率的测地线上仍恒定。再分别计算常负曲率下两个稳定数据之间的配对，以及一个稳定和一个不稳定数据之间的配对。

</div>

<div data-mb-exercise="ch32-ex05">

**练习 32.5。** 速度取反 $R(x,v)=(x,-v)$ 怎样改变 $(u,w)$？验证 $R\phi_t R=\phi_{-t}$，并说明它怎样处理两份横截子空间。

</div>
