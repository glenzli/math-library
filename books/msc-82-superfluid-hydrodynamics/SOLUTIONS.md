# 习题解答

## 第一章　Gross–Pitaevskii 方程的密度和相位

<div data-mb-solution="superfluid-plane-wave-mass-current-proof" data-mb-for="superfluid-plane-wave-mass-current">

**练习 1.1 解。** 有 $\mathrm i\partial_t\psi=\omega\psi$、$-\tfrac12\partial_{xx}\psi=2\psi$、$g|\psi|^2\psi=6\psi$，故 $\omega=8$。又有 $\rho=3$，$\operatorname{Im}(\bar\psi\partial_x\psi)=\operatorname{Im}(-2\mathrm i\rho)=-6$，于是 $v=-2$。总质量为 $3\cdot2\pi=6\pi$，正向绕行的速度积分为 $-2\cdot2\pi=-4\pi$。

</div>

<div data-mb-solution="superfluid-amplitude-curvature-proof" data-mb-for="superfluid-amplitude-curvature">

**练习 1.2 解。** 密度为 $(1+x^2)^2$，空间恒定的相位给 $v=0$。因为 $R''=2$，
$$
Q=-\frac{1}{1+x^2},\qquad -\partial_xQ=-\frac{2x}{(1+x^2)^2}.
$$
在 $x=0$，此剖面与常幅度剖面的密度同为 $1$，但 $Q$ 分别为 $-1$、$0$。点处的密度值给出分母所需的幅度，还需要幅度的二阶导数才能确定 $Q$。

</div>

<div data-mb-solution="superfluid-kinetic-energy-density-split-proof" data-mb-for="superfluid-kinetic-energy-density-split">

**练习 1.3 解。** $\nabla\psi=\mathrm e^{\mathrm i\theta}(\nabla R+\mathrm i Rv)$，括号里的实部与虚部均为实向量，所以取平方模时没有实交叉项。由此得到 $|\nabla\psi|^2=|\nabla R|^2+R^2|v|^2$。在给定剖面的 $x=1$ 处，$R=2$、$R'=2$、$v=2$，两项分别为 $4$ 和 $16$。直接有 $\psi'(1)=\mathrm e^{2\mathrm i}(2+4\mathrm i)$，平方模为 $20$，与和相同。

</div>

<div data-mb-solution="superfluid-phase-time-recovery-proof" data-mb-for="superfluid-phase-time-recovery">

**练习 1.4 解。** 记
$$
S(t,x)=\partial_t\theta+\tfrac12|\nabla\theta|^2
       +g\rho-\frac{\Delta\sqrt{\rho}}{2\sqrt{\rho}}.
$$
由 $v=\nabla\theta$ 以及速度方程，$\nabla S=0$。每个时刻的空间区域连通，故 $S(t,x)=h(t)$，其中 $h(t)=S(t,x_*)$ 可用任意固定点 $x_*\in\Omega$ 来定义。选 $t_*\in I$，令 $\eta(t)=-\int_{t_*}^t h(s)\,ds$。以 $\theta+\eta$ 代替 $\theta$ 后，相位方程左端变为 $S+\eta'=0$，而速度和连续性方程保持原值。由局部幅相等价，对应复场满足原方程。两种可行改法都满足 $\eta'=-h$，故其差为实常数。

</div>

<div data-mb-solution="superfluid-modulus-at-repeated-node-proof" data-mb-for="superfluid-modulus-at-repeated-node">

**练习 1.5 解。** $\mathrm i\partial_t\psi=2\psi$，且 $-\tfrac12\partial_{xx}\psi=2\psi$，所以它解 $g=0$ 的方程。$\rho=\cos^2(2x)$ 不随时间变，$\bar\psi\partial_x\psi=-2\cos(2x)\sin(2x)$ 为实，故 $j=0$。于是 $\partial_t\rho+\partial_xj=0$ 在整个实线上逐点成立。靠近 $x=\pi/4$，左侧的 $R=\cos(2x)$ 给左导数 $-2$，右侧的 $R=-\cos(2x)$ 给右导数 $2$。幅相方程可在每段无零点的开区间上使用，在节点上经典幅相公式的分母为零，而且 $R$ 在此不可微。

</div>

## 第二章　均匀态的 Bogoliubov 色散

<div data-mb-solution="superfluid-linear-acoustic-from-density-proof" data-mb-for="superfluid-linear-acoustic-from-density">

**练习 2.1 解。** 写 $\rho=\rho_0+\varepsilon r$、$v=\varepsilon V$。一阶上 $\rho v=\varepsilon\rho_0V+O(\varepsilon^2)$，而
$$
\frac{\Delta\sqrt\rho}{\sqrt\rho}=\frac{\varepsilon}{2\rho_0}\Delta r+O(\varepsilon^2).
$$
速度方程中的对流项是二阶，故线性系统为
$$
r_t=-\rho_0\nabla\cdot V,\qquad
V_t=-g\nabla r+\frac{1}{4\rho_0}\nabla\Delta r .
$$
再对第一式取时间导数并代入第二式，得 $r_{tt}=g\rho_0\Delta r-\Delta^2r/4$。代入余弦模式得到 $u''+(g\rho_0|k|^2+|k|^4/4)u=0$，与复场计算相同。

</div>

<div data-mb-solution="superfluid-mode-positive-invariant-proof" data-mb-for="superfluid-mode-positive-invariant">

**练习 2.2 解。** 对模式系统求导得
$$
\frac{d}{dt}(Bu^2+Aw^2)=2Bu(Aw)+2Aw(-Bu)=0.
$$
排斥型的 $A,B$ 都正，因此记初值下的守恒量为 $C$，有 $|u(t)|\le\sqrt{C/B}$、$|w(t)|\le\sqrt{C/A}$。在增长区间，增长特征向量可取 $(1,\sigma/A)$，其中 $\sigma^2=-AB$。其二次量取 $B+\sigma^2/A=0$，乘以任意实指数因子仍为零。这时守恒量为不定二次型，沿该方向给不出振幅上界。

</div>

<div data-mb-solution="superfluid-critical-attractive-mode-proof" data-mb-for="superfluid-critical-attractive-mode">

**练习 2.3 解。** $A=4$、$B=4-4=0$。于是 $w'=-Bu=0$ 给 $w=1$，而 $u'=Aw=4$ 给 $u=4t$。该模式的矩阵平方为零，矩阵本身却含有非零的 $A$。零特征频率允许这一线性时间项。

</div>

<div data-mb-solution="superfluid-zero-frequency-density-drift-proof" data-mb-for="superfluid-zero-frequency-density-drift">

**练习 2.4 解。** 乘去背景相位后的场为
$$
\sqrt{\rho_0+\varepsilon d}\,\mathrm e^{-\mathrm i g\varepsilon d t}
=\sqrt{\rho_0}+\varepsilon\left(\frac{d}{2\sqrt{\rho_0}}
   -\mathrm i gdt\sqrt{\rho_0}\right)+O(\varepsilon^2)
$$
其中展开在固定 $t$ 下进行。故 $a=d/(2\sqrt{\rho_0})$、$b=-gdt\sqrt{\rho_0}$。它们满足 $a_t=0$、$b_t=-gd\sqrt{\rho_0}=-2g\rho_0 a$，同时有 $b(0)=0$。这正是均匀解族改变密度后产生的零波数线性漂移。

</div>

<div data-mb-solution="superfluid-periodic-attractive-band-proof" data-mb-for="superfluid-periodic-attractive-band">

**练习 2.5 解。** $\mu=-2$，增长区间为 $0<|k|<2\sqrt2$，整数解只有 $\pm1,\pm2$。对 $|k|=1$，$A=1/2$、$B=-7/2$、$-AB=7/4$，故增长速率为 $\sqrt7/2$。对 $|k|=2$，$A=2$、$B=-2$，$\sigma=2$，这是最大值。对 $k=0$，$A=0$、$B=-4$，所以 $u'=0$、$w'=4u$，最多线性漂移。其余整数有 $|k|\ge3$，从 $A\ge9/2$ 得 $B>0$，各模式振荡。

</div>

## 第三章　驻暗孤波的节点与相对能量

<div data-mb-solution="superfluid-dark-density-deficit-proof" data-mb-for="superfluid-dark-density-deficit">

**练习 3.1 解。** 令 $c=\sqrt{g\rho_0}$、$s=c(x-x_0)$。有 $\rho_0-F^2=\rho_0\operatorname{sech}^2 s$，故
$$
\int_{\mathbb R}(\rho_0-F^2)\,dx
=\frac{\rho_0}{c}\bigl[\tanh s\bigr]_{-\infty}^{+\infty}
=2\sqrt{\rho_0/g}.
$$
当 $g=\rho_0=2$，$c=2$，亏损等于 $2$。同组参数的相对能量为 $\tfrac43\sqrt2\cdot 2^{3/2}=16/3$。

</div>

<div data-mb-solution="superfluid-dark-width-and-tails-proof" data-mb-for="superfluid-dark-width-and-tails">

**练习 3.2 解。** 半密度对应 $\tanh s=\pm1/\sqrt2$。令 $c=\sqrt{g\rho_0}$，两点是 $x_0\pm c^{-1}\operatorname{artanh}(1/\sqrt2)$，间距为 $2c^{-1}\operatorname{artanh}(1/\sqrt2)$。对亏损使用
$$
\operatorname{sech}^2 s=\frac{4\mathrm e^{-2|s|}}{(1+\mathrm e^{-2|s|})^2}.
$$
因此 $(\rho_0-\rho)\mathrm e^{2|s|}=4\rho_0/(1+\mathrm e^{-2|s|})^2$，极限为 $4\rho_0$。

</div>

<div data-mb-solution="superfluid-dark-slope-energy-balance-proof" data-mb-for="superfluid-dark-slope-energy-balance">

**练习 3.3 解。** 此时 $F(x)=2\tanh(2x)$。当 $x=(\log 3)/4$，有 $\tanh(2x)=(3-1)/(3+1)=1/2$，故 $F=1$。由一阶式得 $F'=4-F^2=3$。两项能量密度分别为 $\tfrac12(3)^2=9/2$ 与 $\tfrac12(1-4)^2=9/2$。该点远离节点，$\rho=1$ 且 $Q=g(\rho_0-\rho)=3$。

</div>

<div data-mb-solution="superfluid-dark-splice-residual-proof" data-mb-for="superfluid-dark-splice-residual">

**练习 3.4 解。** 在两侧 $R=\pm F$，且 $F''=2(F^2-1)F$，故 $R''=2(R^2-1)R$ 逐侧成立。$R'$ 的两侧极限为 $R'(0+)=1$、$R'(0-)=-1$，所以分布二阶导数为 $2(R^2-1)R+2\delta_0$。因此残差 $\tfrac12R''-(R^2-1)R=\delta_0$。另一方面 $R^2=F^2$ 且几乎处处 $(R')^2=(F')^2$，所以二者相对能量都为 $4/3$。绝对值剖面的两端均趋于 $+1$，它的端点条件与命题 3.2 的实连接类不同。

</div>

<div data-mb-solution="superfluid-dark-scaled-trial-energy-proof" data-mb-for="superfluid-dark-scaled-trial-energy">

**练习 3.5 解。** $H_\lambda'=\sqrt{\rho_0}\lambda\operatorname{sech}^2(\lambda x)$，$H_\lambda^2-\rho_0=-\rho_0\operatorname{sech}^2(\lambda x)$。积分用 $\int_\mathbb R\operatorname{sech}^4(\lambda x)\,dx=4/(3\lambda)$，得到动能 $\tfrac23\rho_0\lambda$，势能 $\tfrac23 g\rho_0^2/\lambda$。两正项之和至少为它们乘积的平方根的两倍，等号要求 $\lambda^2=g\rho_0$。因而唯一最小参数为 $\lambda=\sqrt{g\rho_0}$，所得最小值为 $\tfrac43\sqrt g\,\rho_0^{3/2}$。

</div>
