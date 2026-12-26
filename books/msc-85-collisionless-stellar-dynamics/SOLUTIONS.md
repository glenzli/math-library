# 习题解答

## 第一章　哈密顿特征与平稳分布

<div data-mb-solution="stellar-harmonic-orbit-integrals-proof" data-mb-for="stellar-harmonic-orbit-integrals">

**练习 1.1 解。** $\ddot{\mathbf x}=-\mathbf x$，因此
$$
\mathbf x(t)=(\cos t,2\sin t,0),\qquad
\mathbf v(t)=(-\sin t,2\cos t,0).
$$
在 $t=\pi/2$，位置为 $(0,2,0)$，速度为 $(-1,0,0)$。在这两个时刻，$|\mathbf v|^2$ 与 $|\mathbf x|^2$ 分别为 $4,1$ 和 $1,4$，故 $E$ 都是 $5/2$。角动量第三分量在初时是 $1\cdot2=2$，后时是 $-2(-1)=2$，其余两分量均为零。

</div>

<div data-mb-solution="stellar-time-dependent-force-energy-proof" data-mb-for="stellar-time-dependent-force-energy">

**练习 1.2 解。** 沿轨道，
$$
\frac{dH}{dt}=\mathbf v\cdot\dot{\mathbf v}+\nabla_{\mathbf x}\Phi\cdot\dot{\mathbf x}+\partial_t\Phi
=\partial_t\Phi=\tfrac12\alpha'(t)|\mathbf x(t)|^2 .
$$
两项空间运动的贡献在 $\dot{\mathbf x}=\mathbf v$、$\dot{\mathbf v}=-\nabla\Phi$ 下相消。相空间向量场 $(\mathbf v,-\alpha(t)\mathbf x)$ 对位置、速度求对应的散度仍给零。初始能量变化率为 $\alpha'(0)|\mathbf x(0)|^2/2=2$。

</div>

<div data-mb-solution="stellar-gaussian-tracer-normalization-proof" data-mb-for="stellar-gaussian-tracer-normalization">

**练习 1.3 解。** 速度部分是 $(4\pi)^{-3/2}\mathrm e^{-|\mathbf v|^2/4}$，它的积分为一，故 $\rho_f=\mathrm e^{-r^2}$，三个分量在归一条件分布下的方差均为 $2$。再对位置积分，$\int_{\mathbb R^3}\mathrm e^{-r^2}\,d^3\mathbf x=(\sqrt\pi)^3=\pi^{3/2}$。而 $\Delta(2r^2)=12$ 恒定，$4\pi G\mathrm e^{-r^2}$ 随半径变化，无法恒等于 $12$。这份分布可以作为给定势中的示踪星。

</div>

<div data-mb-solution="stellar-angular-momentum-biased-gaussian-proof" data-mb-for="stellar-angular-momentum-biased-gaussian">

**练习 1.4 解。** 取速度分量 $v_r,v_1,v_2$，有 $L^2=r^2(v_1^2+v_2^2)$。固定该位置后，分布是
$$
A\mathrm e^{-\phi(r)/s^2}
\exp\left(-\frac{v_r^2}{2s^2}
          -\frac{(1+\gamma r^2)(v_1^2+v_2^2)}{2s^2}\right).
$$
三个高斯积分的积是 $(2\pi s^2)^{3/2}/(1+\gamma r^2)$，乘上外面的空间系数就是 $\rho_f$。每个速度分量均值为零，方差分别为 $s^2$、$s^2/(1+\gamma r^2)$、$s^2/(1+\gamma r^2)$。

</div>

<div data-mb-solution="stellar-rotating-distribution-density-proof" data-mb-for="stellar-rotating-distribution-density">

**练习 1.5 解。** $\mathbf x=(a,0,0)$ 给 $\mathbf L=(0,-av_3,av_2)$，因此 $L_3=av_2$。记基底高斯为 $f_0=A\mathrm e^{-E/s^2}$。在速度积分中保持 $v_1,v_3$ 不动而反号 $v_2$，$f_0$ 不变，$f_0\tanh(av_2/\ell_*)$ 变号，所以修正项对密度的贡献为零。平均 $v_2$ 的分子中，基底的 $\int v_2f_0\,d^3\mathbf v$ 同样为零。新增积分的被积函数 $\varepsilon f_0 v_2\tanh(av_2/\ell_*)$ 在 $v_2\ne0$ 上严格为正，且可积。除以正密度后得到正平均速度。

</div>

## 第二章　球对称 Jeans 方程与速度各向异性

<div data-mb-solution="stellar-jeans-isotropic-gaussian-proof" data-mb-for="stellar-jeans-isotropic-gaussian">

**练习 2.1 解。** 各向同性给 $\beta=0$，所以
$$
p_r(r)=\kappa\rho_0\int_r^\infty u\mathrm e^{-u^2/a^2}\,du
=\frac{\kappa a^2}{2}\rho_0\mathrm e^{-r^2/a^2}.
$$
因此 $\sigma_r^2=\kappa a^2/2$。微分得到 $p_r'=(\kappa a^2/2)(-2r/a^2)\rho=-\rho\phi'$，且 $p_r\to0$，符合两个所需条件。

</div>

<div data-mb-solution="stellar-jeans-integrating-factor-family-proof" data-mb-for="stellar-jeans-integrating-factor-family">

**练习 2.2 解。** $2\beta/r=2\gamma r/(1+\gamma r^2)$，其原函数为 $\log(1+\gamma r^2)$，所以所要求的 $B$ 是 $1+\gamma r^2$。代入 $\rho=\mathrm e^{-r^2}$ 与 $\phi'=2r(1-\gamma/(1+\gamma r^2))$，
$$
B\rho\phi'=2r(1-\gamma+\gamma r^2)\mathrm e^{-r^2}
          =-\frac{d}{dr}\bigl[(1+\gamma r^2)\mathrm e^{-r^2}\bigr].
$$
括号内的量在无穷远为零。从 $r$ 积到无穷远给 $B(r)\mathrm e^{-r^2}$，再除以 $B(r)$ 即得 $p_r(r)=\mathrm e^{-r^2}$。速度积分给出的 $p_r=\rho s^2$ 恰为这个值。

</div>

<div data-mb-solution="stellar-jeans-two-enclosed-masses-proof" data-mb-for="stellar-jeans-two-enclosed-masses">

**练习 2.3 解。** 在 $r=2$，$\beta_0=0$ 而 $\beta_1=4/5$。由于 $p_r=\rho=\mathrm e^{-r^2}$，有 $p_r'/\rho=-2r$。质量公式化为
$$
M(r)=\frac{r^2}{G}\left(2r-\frac{2\beta}{r}\right).
$$
在 $r=2$ 时分别为 $16/G$ 与 $64/(5G)$，即同一个径向矩剖面对应不同的源质量。

</div>

<div data-mb-solution="stellar-jeans-source-density-sign-proof" data-mb-for="stellar-jeans-source-density-sign">

**练习 2.4 解。** 化成同分母得到
$$
\Delta\Phi_\gamma=6-\frac{2(3+r^2)}{(1+r^2)^2}
=\frac{2r^2(5+3r^2)}{(1+r^2)^2}.
$$
它在 $r=0$ 的值是零，展开给 $10r^2+O(r^4)$。因此源密度在原点是零，首项为 $5r^2/(2\pi G)$。示踪密度在原点为指定的正数 $\rho_0$，由此也可看出这一势的源密度与示踪密度不相等。

</div>

<div data-mb-solution="stellar-jeans-finite-shell-boundary-proof" data-mb-for="stellar-jeans-finite-shell-boundary">

**练习 2.5 解。** 此时 $2\beta/r=1/r$，取 $B=r$。积分 $\int_r^2 B(u)\rho(u)\phi'(u)\,du=\int_r^2 u^{-2}\,du=1/r-1/2$，所以
$$
p_r(r)=\frac{2p_r(2)+1/r-1/2}{r},\qquad
\sigma_r^2(r)=1+\left(2p_r(2)-\tfrac12\right)r .
$$
若 $p_r(2)=1/4$，方差恒为 $1$。若 $p_r(2)=0$，方差是 $1-r/2$，在 $r=1$ 处为 $1/2$，在外边界为零。这里求解的是已给定 $\rho,\beta,\phi'$ 的一次矩边值问题，尚未为这两个壳层构造相空间分布。

</div>

## 第三章　Plummer 球的分布、引力与速度色散

<div data-mb-solution="stellar-plummer-half-mass-radius-proof" data-mb-for="stellar-plummer-half-mass-radius">

**练习 3.1 解。** $M(r)=M/2$ 等价于 $(r^2/(r^2+a^2))^{3/2}=1/2$，故 $r^2/(r^2+a^2)=2^{-2/3}$，解得
$$
r_{1/2}=\frac{a}{\sqrt{2^{2/3}-1}}.
$$
于是 $a^2/(r_{1/2}^2+a^2)=1-2^{-2/3}$，所以 $\Psi(r_{1/2})=\Psi_0\sqrt{1-2^{-2/3}}$，单分量方差为该值的六分之一。

</div>

<div data-mb-solution="stellar-plummer-potential-density-factor-proof" data-mb-for="stellar-plummer-potential-density-factor">

**练习 3.2 解。** 当 $G=M=a=1$，有 $\Delta\Phi=3/(1+r^2)^{5/2}$ 和 $\rho_P=3/[4\pi(1+r^2)^{5/2}]$。在 $r=0$ 依次为 $3$ 与 $3/(4\pi)$，最大束缚速率的上确界是 $\sqrt{2\Psi_0}=\sqrt2$。当 $r=\sqrt3$，分母中的 $(1+r^2)^{5/2}=32$，因此 $\Delta\Phi=3/32$、$\rho_P=3/(128\pi)$，速率的上确界为 $1$。两处的 $\Delta\Phi/\rho_P$ 均为 $4\pi=4\pi G$。

</div>

<div data-mb-solution="stellar-plummer-rescaled-distribution-proof" data-mb-for="stellar-plummer-rescaled-distribution">

**练习 3.3 解。** 固定势下的无碰撞方程对 $f$ 线性，所以乘以 $2$ 后仍然平稳。对速度积分也线性，故新密度为 $2\rho_P$，在空间积出的质量为 $2M$。原势满足 $\Delta\Phi=4\pi G\rho_P$，新密度却需要 $\Delta\Phi=8\pi G\rho_P$。由于 $\rho_P$ 正，这两个方程无法同时满足。

</div>

<div data-mb-solution="stellar-plummer-jeans-quadrature-proof" data-mb-for="stellar-plummer-jeans-quadrature">

**练习 3.4 解。** 记 $C=\rho_0/\Psi_0^5$。用 $\beta=0$ 以及 $\Psi(\infty)=0$，
$$
p_r(r)=\int_r^\infty C\Psi(u)^5\bigl(-\Psi'(u)\bigr)\,du
      =\frac{C}{6}\Psi(r)^6.
$$
除以 $\rho_P(r)=C\Psi(r)^5$，得到 $\sigma_r^2=\Psi/6$。给定参数时 $\Psi(\sqrt3)=2/\sqrt{4}=1$，故各方向方差为 $1/6$，标准差为 $1/\sqrt6$。

</div>

<div data-mb-solution="stellar-plummer-power-law-selection-proof" data-mb-for="stellar-plummer-power-law-selection">

**练习 3.5 解。** 令 $u=v^2/(2\Psi)$，速度体积元含因子 $\Psi^{3/2}$，而 $f_p$ 含因子 $\Psi^p$，所以
$$
\rho_f=4\pi\sqrt2\,A\,B(3/2,p+1)\Psi^{p+3/2}.
$$
速率平方的平均值是 $2\Psi B(5/2,p+1)/B(3/2,p+1)$。以 Beta 递推简化，再除以三个相同的速度分量，得单分量方差 $\Psi/(p+5/2)$。因为 $\Psi$ 随半径取到不同正值，密度幂要与 $\Psi^5$ 一致，必须 $p=7/2$，并取命题 3.1 的振幅。$p=3/2$ 给 $\Psi^3$ 的密度和 $\Psi/4$ 的单分量方差。

</div>
