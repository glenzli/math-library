# 第三十二章　常负曲率测地流的 Jacobi 稳定分裂

常负曲率空间的测地流在单位切丛上具有稳定与不稳定方向。通过将切向数据分解为初始位置变分、速度的协变变分以及流方向，可以由 Jacobi 方程显式计算两类横截变分的指数变化，并研究沿流保持的 Wronskian 交替配对。

## 32.1　单位切丛的水平与竖直分解

设 $M$ 为维数 $n\ge2$ 的完备无边界黎曼流形，$SM=\{(x,v)\in TM:g_x(v,v)=1\}$ 为单位切丛；单位速测地流记为 $\phi_t(x,v)=(\gamma(t),\dot\gamma(t))$。在 $(x,v)$ 处，一个切向量由一族单位初速度 $(x(s),v(s))$ 产生，记作
$$
(u,w)=\left(x'(0),\frac{D}{ds}v(s)\bigg|_{s=0}\right),\qquad
w\perp v.
$$
正交条件来自 $|v(s)|=1$。此识别为切空间的线性同构：在局部坐标中，$w^i=(v^i)'(0)+\Gamma^i_{jk}u^jv^k$，给定 $u,w$ 可唯一求出速度坐标的一阶变分，并且 $g(w,v)=0$ 恰是单位约束的微分条件。该约束是正则水平集条件（沿纤维径向的导数非零），故每组满足条件的数据都由其中一条光滑曲线实现。用联络把这两个分量视作水平与竖直分量，Sasaki 范数在此写为 $\|(u,w)\|^2=|u|^2+|w|^2$。

令 $Y$ 为相应测地变分的 [Jacobi 场](11_geodesic_variations_and_jacobi_fields.md)。交换变分的协变导数可得
$$
d\phi_t(u,w)=(Y(t),D_tY(t)),\quad
Y(0)=u,\quad D_tY(0)=w.
\tag{32.1}
$$
Jacobi 方程的曲率项垂直于 $\dot\gamma$，故 $\langle Y,\dot\gamma\rangle$ 的二阶导数为零，且其一阶导数初值为 $\langle w,v\rangle=0$。因此切向分量为 $\dot\gamma$ 的常数倍，对应测地流方向。特别地，若 $u,w\perp v$，则 $Y,D_tY$ 始终垂直于 $\dot\gamma$，故横截变分数据构成不变子空间
$$
\mathcal C_{(x,v)}=\{(u,w):u,w\perp v\}.
$$

## 32.2　常负曲率下的稳定与不稳定子丛

设截面曲率恒为 $-\kappa^2$，其中 $\kappa>0$。沿测地线以平行移动 $P_t$ 识别各垂直切空间，Jacobi 方程化为 $D_t^2Y=\kappa^2Y$。因此对 $u,w\perp v$，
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
三个子丛均光滑（它们由光滑法空间子丛及固定倍数构成），并在测地流下不变；沿 $E^-$ 向前恰以 $e^{-\kappa t}$ 缩小 Sasaki 范数，沿 $E^+$ 向后恰以 $e^{-\kappa t}$ 缩小。

**证明。** 先取 $u$ 在 $v$ 方向的投影以分离流方向，其余横截分量由 (32.2) 唯一分为两个指数项。若 $w=\pm\kappa u$，则在任意时刻 $D_tY=\pm\kappa Y$，故测地流保持相应子空间。对于初始数据 $(u,\pm\kappa u)$，时刻 $t$ 的数据为 $(e^{\pm\kappa t}P_tu,\pm\kappa e^{\pm\kappa t}P_tu)$；其 Sasaki 范数平方为 $e^{\pm2\kappa t}(1+\kappa^2)|u|^2$，由此给出所述精确指数变化律。对于流方向，$Y(t)=\dot\gamma(t)$，$D_tY=0$，故范数不变。反之，若横截数据含有非零正指数分量，则由 $|Y(t)|\ge e^{\kappa t}|u_+|-e^{-\kappa t}|u_-|$ 知其向前演化不可能有界。

例如固定初始点而仅改变初速度方向时，$u=0$ 而 $w\ne0$，对应的两个指数分量均非零，因此充分大的正时间下扩张项占主导。反之，选择 $w=-\kappa u$ 时，扩张项为零，从而得到稳定扰动。

![常负曲率横截数据的稳定与不稳定分解](figures/32_jacobi_stable_unstable_decomposition.svg)

在平行单位法向坐标中取 $\kappa=1$。初始数据 $(u,w)=(1,0)$ 分解为 $(1/2,-1/2)+(1/2,1/2)$；在 $t=\log2$ 时，稳定分量变为 $(1/4,-1/4)$，不稳定分量变为 $(1,1)$，其和为 $(5/4,3/4)$，亦即 $(\cosh t,\sinh t)$。图中两坐标均相对于同一平行法向标架。

## 32.3　横截 Jacobi 场的 Wronskian 配对

对两个横截 Jacobi 场 $Y,Z$，定义
$$
\mathcal W(Y,Z)=\langle Y,D_tZ\rangle-\langle D_tY,Z\rangle.
$$
由曲率算子的自伴性，该表达式沿测地线恒定：求导后，一阶项相消，余下二阶项由 Jacobi 方程相消。在初始数据上，该配对为 $\langle u,w'\rangle-\langle w,u'\rangle$，且在横截空间非退化：若 $(u,w)$ 与所有横截数据的配对均为零，分别取 $(0,u)$ 和 $(w,0)$ 即得 $|u|^2=|w|^2=0$。这里曲率算子的自伴性来自曲率张量的首末对反对称性及对换对称性。常曲率下，同属稳定子空间的任意两个初始向量的配对为零，同属不稳定子空间时亦然；稳定向量 $(u,-\kappa u)$ 与不稳定向量 $(u',\kappa u')$ 的配对为 $2\kappa\langle u,u'\rangle$。由于两指数因子相乘为一，该配对在流下保持。下一章将以沿轨道变化的斜率代替常数 $\pm\kappa$。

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

**练习 32.5。** 求速度反向映射 $R(x,v)=(x,-v)$ 对切向数据 $(u,w)$ 的作用。验证 $R\phi_t R=\phi_{-t}$，并说明它在稳定与不稳定子空间之间的作用。

</div>
