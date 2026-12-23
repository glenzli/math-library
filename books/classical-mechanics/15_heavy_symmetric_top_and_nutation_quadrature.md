# 第十五章　重陀螺怎样只剩下一条章动曲线

把一只转动的对称陀螺放在固定支点上。轴尖除了绕竖直线打转，还可能一会儿抬高、一会儿垂下。加上重力以后，第十三章的空间角动量不再整个守恒，但它仍保有两个投影：沿竖直方向的一个，沿陀螺自身对称轴的一个。两个数固定后，轴倾角只在一条有效势曲线上运动。我们就从这两个守恒量算出章动的范围和周期。

## 15.1 两个角度对应两个不同的角动量

令 $\mathbf e_z$ 为向上的空间单位向量，$\mathbf n=Re_3$ 为从支点指向质心的单位轴，$R$ 把机体坐标送到空间坐标。横向、轴向转动惯量分别记 $I,J>0$，重力势能为 $\kappa\,\mathbf e_z\cdot\mathbf n$，其中 $\kappa>0$。取姿态参数
$$
R=R_z(\varphi)R_y(\theta)R_z(\psi),\qquad
0<\theta<\pi,\quad
\mathbf n=(\sin\theta\cos\varphi,\sin\theta\sin\varphi,\cos\theta).
$$
这里 $R_y$ 与 $R_z$ 都按右手定则转动；这套参数仅在轴不竖直的区域使用。空间角速度 $\boldsymbol\omega$ 满足 $\dot{\mathbf n}=\boldsymbol\omega\times\mathbf n$。它的垂直于 $\mathbf n$ 的分量模长就是 $|\dot{\mathbf n}|$。把三次旋转分别求导，则
$$
\boldsymbol\omega=\dot\varphi\,\mathbf e_z+\dot\theta R_z(\varphi)e_2+\dot\psi\,\mathbf n .
$$
第二项垂直于 $\mathbf n$，故轴向角速度为 $\dot\psi+\dot\varphi\cos\theta$。于是 Lagrange 函数为
$$
\mathcal L=
\frac I2(\dot\theta^2+\sin^2\theta\,\dot\varphi^2)
+\frac J2(\dot\psi+\dot\varphi\cos\theta)^2-\kappa\cos\theta .
\tag{15.1}
$$

**命题 15.1（两份循环动量与姿态重建）。** 下列两数守恒：
$$
\sigma=J(\dot\psi+\dot\varphi\cos\theta),\qquad
\mu=I\sin^2\theta\,\dot\varphi+\sigma\cos\theta .
\tag{15.2}
$$
$\sigma$ 是角动量沿机体轴的投影，$\mu$ 是沿空间竖直线的投影。当 $\theta(t)$ 已知且远离两极，另外两个角由
$$
\dot\varphi=\frac{\mu-\sigma\cos\theta}{I\sin^2\theta},
\qquad
\dot\psi=\frac{\sigma}{J}-\cos\theta\,\dot\varphi
\tag{15.3}
$$
积分得到。

**证明。** 式（15.1）不含 $\varphi,\psi$ 本身，它们的 Euler–Lagrange 方程表明共轭动量 $\mu=\partial_{\dot\varphi}\mathcal L$、$\sigma=\partial_{\dot\psi}\mathcal L$ 为常量。来自 $\dot R R^{\mathsf T}$ 的角速度对 $\dot\varphi$ 与 $\dot\psi$ 的导数分别是 $\mathbf e_z$ 与 $\mathbf n$；而动能对空间角速度的梯度是空间角动量 $\mathbf L$。故这两个导数正是所称投影。将式（15.2）先解出 $\dot\varphi$，再解 $\dot\psi$，得到式（15.3）。

## 15.2 固定动量后，为什么要减掉两个速度项

**定理 15.2（有效势与三次多项式）。** 在固定 $(\mu,\sigma)$ 后，$\theta$ 满足 $I\ddot\theta=-\frac{d}{d\theta}W(\cos\theta)$，其中
$$
W(u)=\kappa u+\frac{(\mu-\sigma u)^2}{2I(1-u^2)},\qquad -1<u<1 .
\tag{15.4}
$$
记常量 $\mathcal E=I\dot\theta^2/2+W(\cos\theta)$，与原能量只差轴向旋转能 $\sigma^2/(2J)$。倾斜高度 $u=\cos\theta$ 满足
$$
I^2\dot u^2=F(u),\qquad
F(u)=2I(1-u^2)(\mathcal E-\kappa u)-(\mu-\sigma u)^2.
\tag{15.5}
$$

**证明。** 先形成 Routh 函数 $\mathcal L-\mu\dot\varphi-\sigma\dot\psi$，再将式（15.3）代入。求 $\theta,\dot\theta$ 的偏导时，经 $\dot\varphi,\dot\psi$ 传来的链式项分别乘着 $\partial_{\dot\varphi}\mathcal L-\mu$、$\partial_{\dot\psi}\mathcal L-\sigma$，都为零。因而约化函数的 $\theta$ 方程与原方程一致。直接配方，约化函数是 $I\dot\theta^2/2-W(\cos\theta)-\sigma^2/(2J)$，给出所述力学方程。乘以 $\dot\theta$ 立即得到 $\mathcal E$ 守恒；将式（15.3）放回原动能与势能给原能量与 $\mathcal E$ 的差。最后用 $\dot u^2=(1-u^2)\dot\theta^2$ 整理即得式（15.5）。

只将 $\dot\varphi,\dot\psi$ 塞回原 $\mathcal L$ 就对 $\theta$ 求导，会错过固定动量时的链式项。一个可自检的地方是排斥转向极点的正能量项：它在有效势中应取正号，而非负号。

## 15.3 章动周期不等于姿态周期

**推论 15.3（两个简单端点之间的章动）。** 若 $F$ 在 $-1<u_-<u_+<1$ 处有两个相邻简单零点，且在两点之间为正，则在这一区间内运动的轴高度往返振动。一个完整往返的时间及其间积累的方位角分别为
$$
T=2I\int_{u_-}^{u_+}\frac{du}{\sqrt{F(u)}},\qquad
\Delta\varphi=
2\int_{u_-}^{u_+}\frac{\mu-\sigma u}{(1-u^2)\sqrt{F(u)}}\,du .
\tag{15.6}
$$

**证明。** 从式（15.5）得单程时间元 $dt=I\,|du|/\sqrt{F(u)}$。两端是简单零点，故时间元只有可积的逆平方根型奇点。到达端点时，$\theta$ 方程中的恢复加速度非零：在内部 $F=2I(1-u^2)(\mathcal E-W(u))$，简单零点的导数等价于 $W'$ 非零。光滑方程的唯一性使速度从零反转，而不是停住或任意拼接，故完整往返为两倍单程。方位角速度由式（15.3）给出，它在回程仍是 $u$ 的同一个函数，乘时间元再积分得第二式。

$\theta$ 返回原状只表示轴高度复原。还要把 $\dot\psi$ 在同一周期积分，得到自旋参数增量 $\Delta\psi$。在此不穿极点的角度图上，经过一次章动周期回到同一姿态当且仅当两个角的增量均为 $2\pi$ 的整数倍。两个极点也不能直接放进式（15.3）；例如 $(\mu-\sigma)^2>0$ 时，$W(u)$ 在 $u\uparrow1$ 发散，有限能量根本到不了北极。下一章再讨论动量恰好互相吻合时，竖直旋转能否守住。

## 习题

[本章习题解答](SOLUTIONS.md#第十五章)

<div data-mb-exercise="ch15-ex01">

**练习 15.1。** 不用 Euler–Lagrange 方程，以 $\boldsymbol\omega$ 和 $\mathbf n$ 直接写出空间角动量，并核对其两个投影恰为式（15.2）。

</div>

<div data-mb-exercise="ch15-ex02">

**练习 15.2。** 在 $I=\kappa=1,\sigma=0,\mu=\sqrt3,\mathcal E=3/2$ 时，分解 $F$，求章动区间，判断方位角推进还是倒退，并写出一周期积分。

</div>

<div data-mb-exercise="ch15-ex03">

**练习 15.3。** 证明有限能量轨道要接近北极必须有 $\mu=\sigma$，要接近南极必须有 $\mu=-\sigma$。在各自动量满足条件时，求有效势在对应极点的有限极限，并讨论 $\mathcal E$ 严格大于该极限时是否仍有一道局部势垒。

</div>

<div data-mb-exercise="ch15-ex04">

**练习 15.4。** 作自由球形陀螺的退化检验：取 $\kappa=0$、$J=I$，且 $L=|\mathbf L|>0$。用式（15.5）把 $F$ 配成平方差，求非恒定轴高度的正弦频率，再用空间向量方程核对。

</div>

<div data-mb-exercise="ch15-ex05">

**练习 15.5。** 设 $I=\kappa=\sigma=1$、$\mu=0,\mathcal E=1$。证明存在穿过 $u=0$ 的章动区间，其中 $\dot\varphi$ 会变号，而不只是推进速率改变。

</div>
