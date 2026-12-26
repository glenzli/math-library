# 第一章　Mohr 圆与正压下的库仑屈服

在一个静止的理想斜坡上，平行坡面的截面承担由重力分解得到的法向应力和剪应力。试着转动这个截面，剪应力的大小会改变，限制它的法向压力也会改变。这样一来，即使坡面平行截面还留有摩擦余量，另一方向的切面也可能已经超过同一条屈服线。

本章用一个二维对称应力矩阵记录所有切面的应力。Mohr 圆把切面转动化成圆上的运动，因而可直接计算所有方向中最大的屈服超量。再把判据放回斜坡反例，就能区分截面受力平衡与各方向的摩擦约束。

## 1.1 主应力和任意切面的坐标

采用压应力为正的约定，记二维应力矩阵为对称矩阵 $S$。取有向单位法向 $\nu$ 与单位切向 $t$，定义法向压应力和有符号剪应力
$$
p_\nu=\nu^{\mathsf T}S\nu,\qquad \tau_\nu=t^{\mathsf T}S\nu .
$$
矩阵 $S$ 的两个主应力记作 $\sigma_1\ge\sigma_2$。本节先假设 $\sigma_2>0$，于是所有方向的法向压应力都正。在主轴基中取 $\nu=(\cos\theta,\sin\theta)$、$t=(-\sin\theta,\cos\theta)$，定义
$$
m=\tfrac12(\sigma_1+\sigma_2),\qquad r=\tfrac12(\sigma_1-\sigma_2).
$$
直接计算得
$$
p_\nu=m+r\cos(2\theta),\qquad \tau_\nu=-r\sin(2\theta).
$$
因此点 $(p_\nu,\tau_\nu)$ 遍历圆 $(p_\nu-m)^2+\tau_\nu^2=r^2$。这个圆以 $(m,0)$ 为圆心，半径为 $r$，称为 Mohr 圆。法向转过 $\theta$ 时，圆参数转过两倍角。

## 1.2 所有切面上的库仑条件

取摩擦系数 $\mu\ge0$，摩擦角 $\phi=\arctan\mu$，并以 $c\ge0$ 记屈服线的截距。干燥无黏聚的抽象模型取 $c=0$。任一切面的 Mohr–Coulomb 可行条件是
$$
|\tau_\nu|\le c+\mu p_\nu.
$$
在正压范围内，等号表示该切面达到屈服阈值。它给的是应力的代数条件，要得到越过阈值后的运动还需要另行规定流动关系。

**命题 1.1（全切面屈服判据）。** 若 $\sigma_2>0$，则所有切面都满足库仑条件，当且仅当
$$
r\le m\sin\phi+c\cos\phi .
$$
在 $r>0$ 且等号成立时，达到阈值的切面法向满足 $\cos(2\theta)=-\sin\phi$、$|\sin(2\theta)|=\cos\phi$。

**证明。** 对切面角 $\theta$，把不等式左侧减去 $\mu p_\nu$，得
$$
|\tau_\nu|-\mu p_\nu
=-\mu m+r\bigl(|\sin(2\theta)|-\mu\cos(2\theta)\bigr).
$$
向量 $(\cos(2\theta),|\sin(2\theta)|)$ 遍历上单位半圆。与 $(-\mu,1)$ 的最大内积为 $\sqrt{1+\mu^2}$，并在方向 $(-\mu,1)/\sqrt{1+\mu^2}$ 取到。于是最大超量等于 $r\sqrt{1+\mu^2}-\mu m$。要求它至多为 $c$，再除以 $\sqrt{1+\mu^2}$，就得判据与相切方向。$\square$

对 $c=0$，可将判据写成
$$
\frac{\sigma_1-\sigma_2}{\sigma_1+\sigma_2}\le\sin\phi,\qquad
\text{等价于}\qquad
\frac{\sigma_1}{\sigma_2}\le\frac{1+\sin\phi}{1-\sin\phi}.
$$
例如 $\sigma_1=3,\sigma_2=1$ 且 $\mu=1/\sqrt3$ 时，$m=2,r=1,\phi=\pi/6$。在 $\theta=\pi/3$ 的截面，$p_\nu=3/2$、$|\tau_\nu|=\sqrt3/2$，恰达阈值。在剪应力模长最大的 $\theta=\pi/4$ 处，剪压比却为 $1/2$，仍小于摩擦系数。

## 1.3 一个坡面平衡不足以检验全部切面

取 $x$ 沿理想斜面下行，$z$ 为从自由表面向内的无量纲深度。设体力密度沿这两个坐标的分量为 $(\sin\alpha,\cos\alpha)$，其中 $0<\alpha<\pi/2$。压正约定下，静力平衡是 $\operatorname{div}S=(\sin\alpha,\cos\alpha)$。在只随深度变化的状态中，取
$$
S(z)=z\cos\alpha\begin{pmatrix}K&t\\t&1\end{pmatrix},\qquad t=\tan\alpha.
$$
其散度只对第二列取 $z$ 导数，恰是给定体力，且在 $z=0$ 自由表面应力为零。平行坡面的切面上，剪压比为 $t$，与沿坡方向的正应力系数 $K$ 无关。

例如取 $t=1/4,\mu=1/2$，两种候选分别令 $K=1$ 与 $K=3$。对 $z>0$，二者都严格受压，因为无量纲截面矩阵的行列式 $K-t^2>0$。忽略共同的正因子 $z\cos\alpha$，两种候选的 $r/m$ 分别是 $1/4$ 与 $\sqrt{17}/8$。而 $\sin\phi=1/\sqrt5$，前者符合全切面约束，后者超过它。两种候选都满足同样的力平衡与坡面平行切面摩擦约束，因此只检查该切面不足以判定全部应力方向可行。

## 练习

<div data-mb-exercise="granular-principal-stresses-critical-friction">

**练习 1.1.** 取主应力 $\sigma_1=5,\sigma_2=1$、$c=0$。求满足全切面约束的最小 $\mu$，并求恰达到阈值时的切面法向压应力和剪应力模长。

</div>

<div data-mb-exercise="granular-offdiagonal-minimum-cohesion">

**练习 1.2.** 取 $S=\left(\begin{smallmatrix}4&1\\1&2\end{smallmatrix}\right)$ 且 $\mu=1/2$。求主应力，检查 $c=0$ 时是否满足全切面条件，并求满足该条件的最小截距 $c$。

</div>

<div data-mb-exercise="granular-zero-confinement-ratio">

**练习 1.3.** 取 $S=\operatorname{diag}(2,0)$ 且 $c=0$。只在法向压应力严格为正的方向上计算 $|\tau_\nu|/p_\nu$，并说明是否有一个有限的 $\mu$ 约束这些方向。指出本章正压假设中被改变的条件。

</div>

<div data-mb-exercise="granular-cohesive-stress-scaling">

**练习 1.4.** 令 $S=\lambda\operatorname{diag}(5,1)$，其中 $\lambda>0$，并保持 $\mu=1/2,c=1/2$。求所有满足全切面约束的 $\lambda$，指出何时达到屈服。

</div>

<div data-mb-exercise="granular-slope-lateral-stress-range">

**练习 1.5.** 在第 1.3 节中仍取 $t=1/4,\mu=1/2,c=0$，但将 $K$ 视为参数。求同时满足严格正压和全切面屈服约束的全部 $K$。

</div>
