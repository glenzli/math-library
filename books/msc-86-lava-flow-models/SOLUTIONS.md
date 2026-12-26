# 习题解答

以下使用正文的无量纲变量。通量都按单位横向宽度计，正负相对于各题的 $x$ 正向。

## 第一章

<div data-mb-solution="column-velocity-and-flux-answer" data-mb-for="column-velocity-and-flux">

**1.1** 由 $\tau(z)=G(h-z)$ 得底部应力 $\tau(0)=3\cdot2=6$。由 (1.2) 得 $u(h)=Gh^2/(2\mu)=3$。式 (1.3) 给出 $q=Gh^3/(3\mu)=4$，所以平均速度 $q/h=2$。

</div>

<div data-mb-solution="pressure-gradient-reverses-slope-drive-answer" data-mb-for="pressure-gradient-reverses-slope-drive">

**1.2** $G=1/3-2/3=-1/3$，因此 $q=Gh^3/(3\mu)=-1/9$。对 $h=1$ 的牛顿薄层，$q=0$ 当且仅当 $G=0$，即 $h_x=a/b=1/3$。此时斜面体力恰好由反向的压力梯度平衡。

</div>

<div data-mb-solution="surface-shear-counterflow-zero-flux-answer" data-mb-for="surface-shear-counterflow-zero-flux">

**1.3** 改变表面条件后，$\tau(z)=G(h-z)+\sigma$。用 $u(0)=0$ 积分得

$$
u(z)=\frac{G}{\mu}(hz-z^2/2)+\frac{\sigma z}{\mu},
\qquad q=\frac{Gh^3}{3\mu}+\frac{\sigma h^2}{2\mu}.
$$

$q=0$ 给出 $\sigma=-2Gh/3$。此时 $u_z(0)=Gh/(3\mu)>0$，所以底面上方充分靠近底面的流体向正向流动。表面速度是 $Gh^2/(2\mu)-2Gh^2/(3\mu)=-Gh^2/(6\mu)<0$。两部分在积分通量中抵消。

</div>

<div data-mb-solution="two-no-slip-walls-flux-answer" data-mb-for="two-no-slip-walls-flux">

**1.4** $\mu u_{zz}=-G$，故 $u=-Gz^2/(2\mu)+Cz+C_0$。两个边界条件依次给 $C_0=0$、$C=Gh/(2\mu)$。所以

$$
u(z)=\frac{G}{2\mu}z(h-z),\qquad
q=\frac{G}{2\mu}\bigl(h^3/2-h^3/3\bigr)=\frac{Gh^3}{12\mu}.
$$

这等于相同 $h,G,\mu$ 下自由表面通量的四分之一。

</div>

<div data-mb-solution="linearized-slope-height-equation-answer" data-mb-for="linearized-slope-height-equation">

**1.5** $G=a-b\varepsilon\eta_x$，而 $h^3=H^3+3H^2\varepsilon\eta+O(\varepsilon^2)$。因此

$$
q=\frac{aH^3}{3\mu}+
\varepsilon\left(\frac{aH^2}{\mu}\eta
-\frac{bH^3}{3\mu}\eta_x\right)+O(\varepsilon^2).
$$

常通量的导数为零。取守恒式中一阶的部分，得到

$$
\eta_t+\frac{aH^2}{\mu}\eta_x=\frac{bH^3}{3\mu}\eta_{xx}.
$$

沿面平移的速度为 $aH^2/\mu$，正扩散系数为 $bH^3/(3\mu)$。

</div>

## 第二章

<div data-mb-solution="power-law-similarity-exponents-answer" data-mb-for="power-law-similarity-exponents">

**2.1** 质量的时间因子是 $t^{\beta-\alpha}$，所以 $\alpha=\beta$。扩散项的时间因子是 $t^{-(m+1)\alpha-2\beta}$，时间导数项的是 $t^{-\alpha-1}$。令幂次相同，得 $1=m\alpha+2\beta$，故 $\alpha=\beta=1/(m+2)$。

偶剖面在内部满足 $-\alpha(F+\xi F')=\kappa(F^mF')'$，在原点用 $F'(0)=0$ 积分，得 $\kappa F^mF'=-\alpha\xi F$。由于正在 $F>0$ 的区间，可以除以 $F$，由 $(F^m)'=mF^{m-1}F'$ 得

$$
F(\xi)^m=A-\frac{m}{2\kappa(m+2)}\,\xi^2 .
$$

</div>

<div data-mb-solution="exact-mass-normalization-and-radius-answer" data-mb-for="exact-mass-normalization-and-radius">

**2.2** $\kappa=3/10$ 使 $B=1$，$M=C_*$ 又使 $A=1$。因此 $R(t)=t^{1/5}$，峰高为 $t^{-1/5}$。在 $t=1$ 时二者均为 $1$，在 $t=32=2^5$ 时半宽为 $2$、峰高为 $1/2$。右前沿速度 $R'(32)=2/(5\cdot32)=1/80$。

</div>

<div data-mb-solution="positive-time-shift-initial-profile-answer" data-mb-for="positive-time-shift-initial-profile">

**2.3** $g(0,x)=h_M(1,x)=(1-x^2)_+^{1/3}$，它的积分为 $C_*$。当 $t\downarrow0$，$g(t,x)$ 逐点趋向 $g(0,x)$。对 $0\le t\le1$，各剖面均由 $1$ 控制，且都支撑在 $[-2^{1/5},2^{1/5}]$，故支配收敛给出 $L^1$ 收敛。右前沿位于 $(t+1)^{1/5}$，令其等于 $2$ 得 $t=31$。在到达的正好这一刻 $g(t,2)=0$，随后 $x=2$ 才进入正厚度的区域。

</div>

<div data-mb-solution="front-flux-and-average-speed-answer" data-mb-for="front-flux-and-average-speed">

**2.4** 在右前沿内部，用 $R^2=(A/B)t^{2/5}$ 写出

$$
h_M^3=\frac{B}{t}(R^2-x^2)
=\frac{B}{t}(R+x)(R-x).
$$

所以 $h_M\sim(2BR/t)^{1/3}(R-x)^{1/3}$。由 (2.5)，$q=(x/(5t))h_M\to0$，因为 $h_M\to0$。而从湿区一侧求 $q/h_M$ 的极限得到 $R/(5t)=R'(t)$。这里消失的是截面通过的物质量，单位厚度所对应的平均速度仍有正极限。

</div>

<div data-mb-solution="linear-diffusion-has-full-support-answer" data-mb-for="linear-diffusion-has-full-support">

**2.5** 对 $g$ 求导得到

$$
g_t=\left(-\frac1{2t}+\frac{x^2}{4Dt^2}\right)g,\qquad
Dg_{xx}=\left(-\frac1{2t}+\frac{x^2}{4Dt^2}\right)g.
$$

置 $y=x/(2\sqrt{Dt})$，则 $g(t,x)\,dx=(M/\sqrt\pi)e^{-y^2}\,dy$，积分为 $M$。对任一有界连续测试函数 $\psi$，同样换元后 $\psi(2\sqrt{Dt}\,y)\to\psi(0)$，支配收敛给出 $\int g(t,x)\psi(x)\,dx\to M\psi(0)$。高斯函数对每个 $t>0$、每个 $x$ 都为正，而 (2.3) 在 $|x|\ge R(t)$ 时为零。

</div>

## 第三章

<div data-mb-solution="bingham-yielded-thickness-and-plug-speed-answer" data-mb-for="bingham-yielded-thickness-and-plug-speed">

**3.1** 底部应力为 $Gh=6$，超过阈值。剪切区厚 $d=h-\tau_y/G=2$，上层速度 $Gd^2/(2\mu)=4$。总通量按 (3.2) 为 $2\cdot4\cdot(9-2)/6=28/3$。

</div>

<div data-mb-solution="drive-threshold-and-sign-reversal-answer" data-mb-for="drive-threshold-and-sign-reversal">

**3.2** $G=\pm1/2$ 时，$|G|h=1=\tau_y$，所以二者都整层静止且 $q=0$。$G=\pm1$ 时，$|G|h=2>\tau_y$，$d=1$，总通量分别为 $5/12$ 与 $-5/12$。在这两个截面中都有剪切流动区和随动的塞状层。

</div>

<div data-mb-solution="quadratic-flux-near-yield-answer" data-mb-for="quadratic-flux-near-yield">

**3.3** 把 (3.3) 除以 $(s-s_c)^2$，从 $s>s_c$ 取极限，得到 $h^3/(2\mu s_c)$。为算导数，可以展开

$$
|q|=\frac{h^3}{3\mu}
\left(s-\frac32s_c+\frac{s_c^3}{2s^2}\right),\qquad
\frac{d|q|}{ds}=\frac{h^3}{3\mu}
\left(1-\frac{s_c^3}{s^3}\right).
$$

由于 $s>s_c>0$，导数严格为正，并在 $s\downarrow s_c$ 时趋于零。阈值以下通量一直为零，所以左右一阶斜率在阈值处相接。

</div>

<div data-mb-solution="largest-static-profile-amplitude-answer" data-mb-for="largest-static-profile-amplitude">

**3.4** 湿区内 $h_x=-4Ax(1-x^2)$，故 $h|h_x|=4A^2|x|(1-x^2)^3$。令 $r=|x|\in[0,1]$，则 $(r(1-r^2)^3)'=(1-r^2)^2(1-7r^2)$。端点值均为零，正的最大值在 $r=1/\sqrt7$，因此

$$
\max_x h|h_x|=\frac{4A^2}{\sqrt7}\left(\frac67\right)^3 .
$$

由 $G=-h_x$ 和定理 3.1，静止当且仅当这个最大值不超过 $\tau_y$，所以

$$
A_{\max}=\sqrt{\frac{\tau_y\sqrt7}{4(6/7)^3}}.
$$

</div>

<div data-mb-solution="uniform-newtonian-limit-in-drive-answer" data-mb-for="uniform-newtonian-limit-in-drive">

**3.5** 在同一 $\tau(z)=G(h-z)$ 下，牛顿模型有 $(u_N)_z=\tau/\mu$，Bingham 模型由 (3.1) 给出 $u_z$。两者之差的绝对值等于 $\min\{|\tau|,\tau_y\}/\mu\le\tau_y/\mu$，这个估计不依赖 $G$。两个速度都在底面为零，向上积分得 $|u_N(z)-u(z)|\le\tau_y z/\mu$。再对截面积分，

$$
|q_N-q|\le\int_0^h\frac{\tau_y z}{\mu}\,dz
=\frac{\tau_y h^2}{2\mu}.
$$

因此对固定 $h,\mu$，当 $\tau_y\to0^+$ 时通量对所有 $G$ 一致收敛。

</div>
