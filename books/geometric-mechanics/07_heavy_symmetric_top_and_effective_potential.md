# 第七章　重对称陀螺：倾角为什么只在两道坎之间动

有重力的陀螺不再守恒整条空间角动量。可是若它绕一根对称轴自转，竖直方向和体对称轴各留下一份守恒动量。把这两份动量定下来，原来要联立三个角的运动，可以先画出只有一个自变量的势能曲线：曲线最低处给出匀速进动，两侧的能量界限定倾角能够摆到哪里。最小值不是有摩擦的停靠点；本模型没有耗散，偏离最低点的解通常会往复摆动。

## 7.1 三个角里，有两个只以角速度出现

设陀螺有固定支点，质心在从支点指向体第三轴正向的直线上。相对于支点，横向主惯量均为 $I_\perp>0$，轴向主惯量为 $I_\parallel>0$。令 $\mu>0$ 为重量与支点到质心距离之积。把对称轴和空间向上竖直方向的夹角记为 $\theta$，势能为 $\mu\cos\theta$，因此 $\theta=0$ 是质心在上面的直立姿态。

只在 $0<\theta<\pi$ 处用 Euler 角 $R=R_z(\phi)R_y(\theta)R_z(\psi)$；右边旋转先作用。这三个时间变化的空间瞬时转轴分别为固定竖直轴、中间的横轴以及当前体第三轴。中间轴与另外两轴都垂直；竖直轴在体第三轴上的投影为 $\cos\theta$，垂直分量长为 $\sin\theta$。所以轴向角速度为 $\dot\psi+\dot\phi\cos\theta$，横向角速度模平方为 $\dot\theta^2+\dot\phi^2\sin^2\theta$。Lagrange 函数为
$$
L=\frac{I_\perp}{2}(\dot\theta^2+\dot\phi^2\sin^2\theta)
  +\frac{I_\parallel}{2}(\dot\psi+\dot\phi\cos\theta)^2
  -\mu\cos\theta.
\tag{7.1}
$$
$\phi,\psi$ 不直接出现，由它们的 Euler–Lagrange 方程，以下两量守恒：
$$
s=I_\parallel(\dot\psi+\dot\phi\cos\theta),\qquad
j=I_\perp\dot\phi\sin^2\theta+s\cos\theta .
\tag{7.2}
$$
$s$ 是体轴方向的动量，$j$ 是空间竖直方向的动量；它们不是同一方向的分量。给定 $\theta$ 后，式（7.2）可以恢复两角速度：
$$
\dot\phi=\frac{j-s\cos\theta}{I_\perp\sin^2\theta},\qquad
\dot\psi=s/I_\parallel-\dot\phi\cos\theta .
\tag{7.3}
$$

## 7.2 固定两份动量，把倾角看作一维质点

定义**有效势**
$$
V(\theta)=\frac{(j-s\cos\theta)^2}{2I_\perp\sin^2\theta}+\mu\cos\theta .
\tag{7.4}
$$
把两角速度从总能量中消去，再去掉常数轴向动能 $s^2/(2I_\parallel)$，得到约化能量
$$
E_{\rm red}=\frac{I_\perp}{2}\dot\theta^2+V(\theta).
\tag{7.5}
$$
式（7.4）的第一项不是新加的势能；它来自维持给定竖直动量所需的横向运动。若保持 $\theta$ 不变而改动 $j,s$，那条有效势曲线也会改变。

**命题 7.1（有效势方程与规则进动）。** 在 $0<\theta<\pi$ 内，
$$
I_\perp\ddot\theta=-V'(\theta).
$$
固定倾角 $\theta$ 的解具有常数进动角速度 $\Omega=\dot\phi$，并满足
$$
I_\perp\Omega^2\cos\theta-s\Omega+\mu=0,
\qquad
j=I_\perp\Omega\sin^2\theta+s\cos\theta .
\tag{7.6}
$$

**证明。** 直接由式（7.1）的倾角方程，
$$
I_\perp\ddot\theta
=I_\perp\dot\phi^2\sin\theta\cos\theta-s\dot\phi\sin\theta+\mu\sin\theta .
$$
对式（7.4）求导并以式（7.3）代入，即得 $-V'(\theta)$。这不是把能量等式求导后除以 $\dot\theta$，所以结论也覆盖转折点和恒定倾角。若 $\theta$ 恒定，式（7.3）使 $\dot\phi$ 恒定；在倾角方程中令左侧为零并除以 $\sin\theta>0$，得式（7.6）。反过来，按式（7.6）给定 $\theta,\Omega,j,s$，以式（7.3）取两角的常速度，三个 Euler–Lagrange 方程都满足。证毕。

**例 7.2（两个进动速率不等于同一个动量层有两个极小）。** 给定 $s>0,\mu>0$ 和一个 $0<\theta<\pi/2$，若 $s^2>4I_\perp\mu\cos\theta$，式（7.6）的第一个方程有两个正根，
$$
\Omega_\pm=\frac{s\pm\sqrt{s^2-4I_\perp\mu\cos\theta}}{2I_\perp\cos\theta}.
$$
两根的 $j$ 不同，因为在固定的 $\theta$ 下，式（7.6）的第二式严格随 $\Omega$ 增长。若已定好 $j,s$，便不能从两根随意挑一根。

## 7.3 倾角改用余弦以后，势曲线的曲率更清楚

令 $z=\cos\theta\in(-1,1)$，记 $U(z)=V(\arccos z)$。将式（7.4）拆开，可写成
$$
U(z)=\frac{(j-s)^2}{4I_\perp(1-z)}
+\frac{(j+s)^2}{4I_\perp(1+z)}
-\frac{s^2}{2I_\perp}+\mu z .
\tag{7.7}
$$
两分式的分母分别在北极与南极趋零。这个变换有助于判定势能极值，但动能仍由式（7.5）给出；直接把 $z$ 当成质量为 $I_\perp$ 的直线坐标会写错时间尺度。

**定理 7.3（固定动量下的稳定倾角）。** 若 $j\ne s$ 且 $j\ne -s$，有效势在 $0<\theta<\pi$ 恰有一个临界点，是严格极小。更一般地，只要内部临界点存在，便有 $V''(\theta)>0$。对固定 $j,s$ 的小倾角扰动，该规则进动在约化的一维运动中稳定，线性化的摆动角频率是 $\sqrt{V''(\theta)/I_\perp}$。

**证明。** 对式（7.7）两次求导：
$$
U''(z)=\frac{(j-s)^2}{2I_\perp(1-z)^3}
+\frac{(j+s)^2}{2I_\perp(1+z)^3}.
$$
除非 $j=s=0$，它在内部严格为正；而 $j=s=0$ 时 $U(z)=\mu z$ 无临界点。在 $j\ne\pm s$ 时势能向两端都趋于无穷，所以连续性给出一个内部最小点，严格凸性给出唯一性。对任意内部临界点，$V'=-(\sin\theta)U'=0$ 推得 $U'=0$，于是 $V''=(\sin^2\theta)U''>0$。用式（7.5）的守恒性，小初始倾角偏离与小角速度给出靠近极小值的能量，过不了两侧任取充分近的势垒，因此倾角一直留在所取邻域。将倾角方程在极小点线性化得到所述频率。这里的稳定性只谈固定 $j,s$ 后的倾角，不约束两个循环角的相位差。证毕。

## 7.4 直立极点要单独算

$\theta=0$ 时 Euler 角奇异；从非零倾角逼近它而保持有限能量，必须有 $j=s$，否则式（7.7）的第一项发散。于这个扇区，$U(1)=\mu$ 为连续延拓，且
$$
U(z)-U(1)=(1-z)\left[\frac{s^2}{2I_\perp(1+z)}-\mu\right].
\tag{7.8}
$$
若 $s^2>4I_\perp\mu$，直立点附近有正势垒；若 $s^2<4I_\perp\mu$，在充分小的正倾角内势能随倾角下降。在后一情形，从任意小的正倾角静止释放，倾角方程给出朝外的加速度；只要还在这个严格下降区间，能量使运动不再转回，故可离开固定的小邻域。边界值 $s^2=4I_\perp\mu$ 时，
$$
U(z)-U(1)=\mu\frac{(1-z)^2}{1+z}>0\qquad(z<1)
$$
在极点附近仍给出严格极小，但不再有二次回复项。它在**固定动量的约化倾角**中仍有势垒，不能用正的线性化频率解释；也不能由此推出允许改变动量后完整姿态的稳定性。对耦合刚体系统的一般对称性与约化，可进一步读 Marsden 和 Ratiu 的 [Introduction to Mechanics and Symmetry](https://doi.org/10.1007/978-0-387-21792-5)。

## 习题

[查看本章题解](SOLUTIONS.md#第七章)

<div data-mb-exercise="ch07-ex01">

**练习 7.1。** 取 $I_\perp=2,I_\parallel=1,\ s=3,\ j=5$。在倾角经过 $\theta=\pi/3$ 的瞬间，计算 $\dot\phi,\dot\psi$，并核对其轴向角速度。仅由这些数能断定此时倾角恒定吗？

</div>

<div data-mb-exercise="ch07-ex02">

**练习 7.2。** 取 $I_\perp=1,\mu=1,s=3,\theta=\pi/3$，求两种匀速进动角速度及其各自的 $j$。它们为什么不反驳同一动量层上规则进动倾角的唯一性？

</div>

<div data-mb-exercise="ch07-ex03">

**练习 7.3。** 假设 $j=0,\ s\ne0$，说明固定动量层的唯一匀速进动倾角必大于 $\pi/2$。若只观察到倾角有小幅摆动，写出用 $U''$ 表示的线性化角频率。

</div>

<div data-mb-exercise="ch07-ex04">

**练习 7.4。** 取 $I_\perp=2,\mu=1$，在 $j=s$ 的扇区分别令 $s=2,\sqrt8,3$。判定直立点附近的约化势形，求临界情形的首个非零倾角幂次和系数。说明该判定的稳定性范围。

</div>

<div data-mb-exercise="ch07-ex05">

**练习 7.5。** 若 $j\ne\pm s$ 且 $E_{\rm red}$ 严格高于有效势的最小值，说明方程 $V(\theta)=E_{\rm red}$ 恰有两个根 $\theta_-<\theta_+$，并写出倾角往返一次的时间积分。为什么端点奇异可积，而这个时间不能直接当成完整姿态的周期？

</div>
