# 第十七章　同一片平面，换能量后为什么有时聚焦、有时不聚焦

固定能量看轨道时，平面上的欧氏背景仍然平坦，但乘上 $2(E-V)$ 后，测量轨道的 Jacobi 度量未必平坦。它的曲率同时看势能的二阶变化和一阶梯度。即便换的是同一种势能，调整能量也可能让曲率换号。这一章先把曲率公式里的两个贡献分开，再看一簇同能量测地轨道的法向偏离，最后在谐振子与开普勒势里算出可直接复核的例子。

## 17.1　共形因子如何进入高斯曲率

设 $Q$ 是定向黎曼曲面，沿用上一章 $\rho=2(E-V)>0$ 与 $g_J=\rho g$，记 $\Delta_g=\operatorname{div}_g\operatorname{grad}_g$。两度量的高斯曲率记为 $K_g,K_J$。

**定理 17.1（Jacobi 度量的高斯曲率）。** 在 $U_E$ 内，
$$
K_J=\frac1\rho\left(K_g-\frac12\Delta_g\log\rho\right)
=\frac{K_g}{\rho}+\frac{\Delta_g V}{\rho^2}
+\frac{2|\operatorname{grad}_g V|_g^2}{\rho^3}.
\tag{17.1}
$$

**证明。** 局部取 $g$ 的正交余标架 $(\theta_1,\theta_2)$，其对偶正交标架为 $(E_1,E_2)$。约定连接一形式 $\omega$ 由 $\nabla E_1=\omega E_2,\ \nabla E_2=-\omega E_1$ 给出。无挠性给 $\mathrm d\theta_1=\omega\wedge\theta_2$、$\mathrm d\theta_2=-\omega\wedge\theta_1$。取曲率约定 $R(X,Y)=[\nabla_X,\nabla_Y]-\nabla_{[X,Y]}$，对标架直接求导得 $\mathrm d\omega=-K_g\,\theta_1\wedge\theta_2$：$R(E_1,E_2)E_1$ 的 $E_2$ 分量是 $\mathrm d\omega(E_1,E_2)$，而高斯曲率是 $R(E_1,E_2)E_2$ 的 $E_1$ 分量，符号相反。

写 $u=\tfrac12\log\rho$，新正交余标架为 $e^u\theta_i$。设星号作用为 $*\theta_1=\theta_2,\ *\theta_2=-\theta_1$。把新标架的导数展开，可核对新连接形式为 $\omega+*\mathrm du$：第一条结构方程中增加的 $\mathrm du\wedge\theta_1$ 恰为 $*\mathrm du\wedge\theta_2$，第二条也同样成立。因 $*\mathrm du$ 是 $\operatorname{grad}_g u$ 插入原面积形式所得的一形式，所以 $\mathrm d(*\mathrm du)=(\Delta_g u)\theta_1\wedge\theta_2$。新面积形式是 $\rho\theta_1\wedge\theta_2$，从新连接形式的外微分读出
$$
K_J\,\rho=K_g-\Delta_g u.
$$
再由 $\Delta_g\log\rho=(\Delta_g\rho)/\rho-|\operatorname{grad}_g\rho|^2/\rho^2$ 和 $\rho=2(E-V)$ 得第二个等式。$\square$

只看势能的 Hessian 不能判定这个曲率。例如平面上匀强势 $V=ky$ 的 Laplacian 是零，但 $K_J=2k^2/\rho^3>0$，曲率全来自梯度项。

## 17.2　怎样在固定能量的测地族中读出聚焦

让 $q(s)$ 是 $g_J$ 的单位速测地线，$s$ 仍是 Jacobi 弧长而不是物理时间。沿曲线平行移动一根单位法向量 $N(s)$。如果 $Y$ 是通过一族 $g_J$ 测地线作变分得到的 Jacobi 场，则法向分量 $j(s)=g_J(Y,N)$ 满足
$$
j''(s)+K_J(q(s))\,j(s)=0.
\tag{17.2}
$$
确切地说，对测地条件 $\nabla_s\dot q=0$ 求变分，用无挠性将参数方向的导数交换，再用曲率的定义，得 $\nabla_s^2Y+R^J(Y,\dot q)\dot q=0$。因为 $N$ 平行且单位，拿这式与 $N$ 配对恰得到（17.2）；切向分量则满足二阶导数为零。

若 $j(0)=0$、$j'(0)>0$，且所讨论段上的 $K_J\le0$，则此段内部不会再有一个零。因为在第一次回零之前 $j$ 为正，式（17.2）给 $j''\ge0$，所以 $j$ 的导数不会降到零，更不可能回到零。这给出该段内没有与起点共轭的点：若一个 Jacobi 场在两端为零，切向分量必须全为零，法向又不可能非平凡地两次为零。反之，若 $K_J$ 沿某条测地线是正常量 $\kappa$，法向解在首次正零点 $s=\pi/\sqrt\kappa$ 聚焦，前提是整段仍在度量的定义区内。

这说的是**同能量的几何轨道**在 Jacobi 弧长下的共轭问题。不同轨道上的物理时间与 $s$ 的换算随位置而变，不能把（17.2）直接认成在共同物理时间下的所有动力学扰动方程，也不能只凭一个局部曲率符号下全局稳定性的结论。

## 17.3　两个可以完整复核的系统

**平面谐振子。** 设 $V(q)=\tfrac12\omega^2|q|^2$，$E>0$。由于 $\Delta V=2\omega^2$、$|\nabla V|^2=\omega^4|q|^2$，而 $\rho=2E-\omega^2|q|^2$，式（17.1）给
$$
K_J=\frac{4E\omega^2}{\rho^3}.
$$
以原点为心的圆形物理轨道半径 $R=\sqrt E/\omega$：匀速圆周运动角速度为 $\omega$，动能和势能各为 $E/2$。该圆上 $\rho=E$，故曲率为 $4\omega^2/E^2$。由（17.2），第一共轭长度是 $\pi E/(2\omega)$；式（16.3）在这一条圆轨道上恰是常速换时，物理时间差为 $\pi/(2\omega)$，即物理周期的四分之一。

**平面开普勒势。** 以 $r=|q|>0$ 记距中心的距离，取 $V=-\mu/r$、$\mu>0$。在 $\rho=2(E+\mu/r)>0$ 的部分，极坐标下 $\Delta V=-\mu/r^3$、$|\nabla V|^2=\mu^2/r^4$。因此
$$
K_J=-\frac{2\mu E}{\rho^3 r^3}.
\tag{17.3}
$$
同一个势在三个能量区的曲率分别为：$E<0$ 正，$E=0$ 零，$E>0$ 负。零能量时，令 $R=2\sqrt{2\mu r}$，则
$$
g_J=\frac{2\mu}{r}(\mathrm dr^2+r^2\mathrm d\theta^2)
=\mathrm dR^2+\frac{R^2}{4}\mathrm d\theta^2.
$$
新角 $\theta/2$ 周期为 $\pi$，所以局部虽平，补上 $R=0$ 后是总角 $\pi$ 的平锥，而不是整张欧氏平面。这是 Jacobi 度量描述，不自行延拓碰撞处的物理方程。关于这个度量的几何背景，可对照 [Moeckel 的原论文](https://www-users.cse.umn.edu/~rmoeckel/research/EmbeddingKepler3.pdf#page=1)。

## 习题

[查看本章题解](SOLUTIONS.md#第十七章)

<div data-mb-exercise="ch17-ex01">

**17.1** 对平面势 $V(x,y)=ky$（$k>0$），计算 $K_J$，并求它在逼近允许区域的边界 $y=E/k$ 时的阶。为什么仅由 $\Delta V=0$ 不可推出 $K_J=0$？

</div>

<div data-mb-exercise="ch17-ex02">

**17.2** 对单位质量的平面谐振子，给定圆形轨道半径 $R$ 和角速度 $\omega$。分别求能量、圆上的 Jacobi 速率、曲率及第一次法向聚焦的物理时间，并与一周时间比较。

</div>

<div data-mb-exercise="ch17-ex03">

**17.3** 直接用二维径向 Laplacian 核对（17.3）。零能量时，计算 $r=r_0$ 的整圈长度与到补入锥尖的径向距离之比，用此比值独立辨认锥角。

</div>

<div data-mb-exercise="ch17-ex04">

**17.4** 在半径 $R$ 的圆球面取常势 $V_0$，能量 $E>V_0$。计算 Jacobi 曲率、沿大圆从一点到第一共轭点的 Jacobi 弧长与物理时间。

</div>

<div data-mb-exercise="ch17-ex05">

**17.5** 改成平面排斥势 $V(q)=-\tfrac12\omega^2|q|^2$，固定 $E>0$。计算 $K_J$，判断是否可能沿一条测地段出现与起点共轭的点；解释这一结论没有直接求出物理时间下相邻轨道的相对距离。

</div>
