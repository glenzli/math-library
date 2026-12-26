# 第一章　Gross–Pitaevskii 方程的密度和相位

在圆周上取一个处处非零的复波。它的模长可以恒定，相位却随位置连续转动一整周。若只记录模长，就看不出这个波是否有流量。若把相位强行写成周期的实函数，又会漏掉相位转过整周的情况。

本章从复场本身定义密度和流量，再在复场远离零的局部区域引入相位。这样可以先得到对所有光滑解成立的连续性方程，再确定哪些速度和压力公式需要正密度。

## 1.1 复场、密度与流量

在时间开区间 $I$ 和空间开集 $\Omega\subseteq\mathbb R^d$ 上，取光滑复场 $\psi:I\times\Omega\to\mathbb C$。本册使用无量纲 Gross–Pitaevskii 方程
$$
\mathrm i\partial_t\psi=-\tfrac12\Delta\psi+g|\psi|^2\psi ,
\qquad g\in\mathbb R .
$$
$\nabla$、$\Delta$ 只作用在空间变量上。$g>0$ 称为排斥型，$g<0$ 称为吸引型。也可在平坦环面上使用同一个局部方程，那里全场和空间导数采用周期条件。

对任意这样的场，定义密度与流量
$$
\rho=|\psi|^2,\qquad j=\operatorname{Im}(\bar\psi\nabla\psi).
$$
在 $\psi=0$ 的节点上，$j$ 仍有定义，且取零值。速度 $v=j/\rho$ 先只在 $\rho>0$ 的区域定义。

**命题 1.1（质量连续性）。** 光滑解在整个定义域满足
$$
\partial_t\rho+\nabla\cdot j=0.
$$
在周期空间 $\mathbb T^d$ 上，$\int_{\mathbb T^d}\rho(t,x)\,dx$ 与 $t$ 无关。

**证明。** 原方程给出 $\partial_t\psi=(\mathrm i/2)\Delta\psi-\mathrm i g|\psi|^2\psi$。故
$$
\partial_t\rho
=2\operatorname{Re}(\bar\psi\partial_t\psi)
=-\operatorname{Im}(\bar\psi\Delta\psi).
$$
非线性项对实部没有贡献，因为 $g|\psi|^4$ 为实数。另一方面，
$$
\nabla\cdot j
=\operatorname{Im}\bigl(\nabla\bar\psi\cdot\nabla\psi+\bar\psi\Delta\psi\bigr)
=\operatorname{Im}(\bar\psi\Delta\psi).
$$
这两项相消。对环面积分时，每对周期面的法向通量相抵，得到总质量守恒。$\square$

## 1.2 正密度区域的 Madelung 方程

在每个 $\psi\ne0$ 的时空点附近，可以取足够小的开邻域，使得 $\psi/|\psi|$ 落在单位圆的一段开弧内。沿该弧选取光滑实辐角 $\theta$，写
$$
\psi=R\mathrm e^{\mathrm i\theta},\qquad
R=\sqrt\rho>0,\qquad
v=\nabla\theta=\operatorname{Im}(\nabla\psi/\psi).
$$
在连通的重叠区域上，两个相位选择相差常数 $2\pi m$，其中 $m$ 为整数。空间梯度以及 $j=\rho v$ 与这些选择无关。

**命题 1.2（局部幅相等价）。** 在有光滑相位 $\theta$ 且 $\rho>0$ 的区域，$\psi=\sqrt\rho\,\mathrm e^{\mathrm i\theta}$ 求解原方程，当且仅当
$$
\begin{aligned}
\partial_t\rho+\nabla\cdot(\rho\nabla\theta)&=0,\\
\partial_t\theta+\tfrac12|\nabla\theta|^2+g\rho+Q(\rho)&=0,\qquad
Q(\rho)=-\frac{\Delta\sqrt\rho}{2\sqrt\rho}.
\end{aligned}
$$
其中 $Q$ 是量子压强项在相位方程里的势。令 $v=\nabla\theta$，则
$$
\partial_t v+(v\cdot\nabla)v+\frac{1}{\rho}\nabla p(\rho)
=\tfrac12\nabla\left(\frac{\Delta\sqrt\rho}{\sqrt\rho}\right),
\qquad p(\rho)=\tfrac g2\rho^2 .
$$

**证明。** 乘去公共相位并逐项求导，得到
$$
\begin{aligned}
\mathrm e^{-\mathrm i\theta}\mathrm i\partial_t\psi
  &=\mathrm i\partial_t R-R\partial_t\theta,\\
\mathrm e^{-\mathrm i\theta}\Delta\psi
  &=\Delta R-R|\nabla\theta|^2
    +\mathrm i\bigl(2\nabla R\cdot\nabla\theta+R\Delta\theta\bigr).
\end{aligned}
$$
将虚部等式乘 $2R$，用 $\nabla\rho=2R\nabla R$ 和 $\partial_t\rho=2R\partial_t R$ 合并为散度形式。将实部等式除以 $-R$ 整理即得相位方程。这两步在 $R>0$ 时可逆。最后对相位方程取空间梯度。由于 $\partial_i v_j=\partial_j v_i$，逐分量有 $\nabla(|v|^2/2)=(v\cdot\nabla)v$。又有 $\nabla p(\rho)/\rho=g\nabla\rho$，故得速度方程。$\square$

$p(\rho)$ 由一点处的密度决定，而 $Q(\rho)$ 还取决于幅度的空间曲率。两项对速度的贡献分别是 $-\nabla p/\rho$ 和 $-\nabla Q$。速度方程只涉及相位的空间梯度，习题 1.4 说明如何在适当的连通区域上恢复相位中的时间项。

## 1.3 环面上的相位绕行

取 $2\pi$ 周期圆周、$\rho_0=2$、$g=1$ 和波数 $k=1$。平面波
$$
\psi(t,x)=\sqrt{2}\,\mathrm e^{\mathrm i(x-5t/2)}
$$
满足原方程，因为 $\mathrm i\partial_t\psi=(5/2)\psi$，动能项给 $(1/2)\psi$，非线性项给 $2\psi$。其 $\rho=2$、$v=1$、$j=2$，故总质量为 $4\pi$。由于幅度恒定，$Q=0$。

如果存在一个周期的实相位 $\theta$ 表示此波，其导数就必须是 $1$。但周期性给出 $\int_0^{2\pi}\partial_x\theta\,dx=0$，实算该积分却为 $2\pi$。因此局部实相位可以覆盖整个圆周，单个周期实相位无法覆盖。此处的障碍来自环路，波在每一点都具有正密度。

## 1.4 有节点时仍可计算的量

在 $g=0$、一维周期空间上，$\psi(t,x)=\mathrm e^{-\mathrm it/2}\sin x$ 也满足原方程。此时 $\rho=\sin^2 x$，且 $\bar\psi\partial_x\psi=\sin x\cos x$ 为实数，故 $j=0$。质量连续性方程在 $x=0$ 依旧成立。幅度 $\sqrt\rho=|\sin x|$ 在这里有尖点，商 $j/\rho$ 与量子压强项的经典公式均无定义。在 $\sin x$ 变号的两侧，可以分别选相位，相位值模 $2\pi$ 相差 $\pi$。第三章将处理排斥型方程里同样零流量而且有节点的光滑复波。

## 练习

<div data-mb-exercise="superfluid-plane-wave-mass-current">

**练习 1.1.** 在 $2\pi$ 周期圆周上令 $g=2$，取平面波 $\psi=\sqrt{3}\,\mathrm e^{\mathrm i(-2x-\omega t)}$。求使它满足原方程的 $\omega$，再算密度、流量、总质量和一次正向绕行的速度积分。

</div>

<div data-mb-exercise="superfluid-amplitude-curvature">

**练习 1.2.** 在实线上取一份空间幅度数据 $R(x)=1+x^2$，假设相位在该时刻空间恒定。求密度、速度、$Q$ 以及量子压强贡献 $-\partial_xQ$。比较 $x=0$ 的 $Q$ 与常幅度 $R\equiv1$ 的 $Q$，说明密度在一点的值能否决定它。

</div>

<div data-mb-exercise="superfluid-kinetic-energy-density-split">

**练习 1.3.** 在正密度区域证明 $|\nabla\psi|^2=|\nabla R|^2+\rho|v|^2$。对空间剖面 $\psi(x)=(1+x^2)\mathrm e^{2\mathrm i x}$，求 $x=1$ 的两项并用直接求导核对总和。

</div>

<div data-mb-exercise="superfluid-phase-time-recovery">

**练习 1.4.** 设 $\Omega$ 连通，$\rho>0$ 与实相位 $\theta$ 在 $I\times\Omega$ 上光滑，$v=\nabla\theta$，且 $(\rho,v)$ 满足命题 1.2 的连续性与速度方程。证明可以给 $\theta$ 加一个只依赖 $t$ 的函数，使对应复场满足原方程。若同一个 $\theta$ 有两种这样的改法，两者相差什么？

</div>

<div data-mb-exercise="superfluid-modulus-at-repeated-node">

**练习 1.5.** 在 $g=0$ 的实线上取 $\psi(t,x)=\mathrm e^{-2\mathrm it}\cos(2x)$。验证它是解，计算 $\rho,j$，并求 $\sqrt\rho$ 在 $x=\pi/4$ 的左右导数。用这个例子说明连续性方程与幅相方程分别能在什么地方直接使用。

</div>
