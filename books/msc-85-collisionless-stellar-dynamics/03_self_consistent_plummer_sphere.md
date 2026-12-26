# 第三章　Plummer 球的分布、引力与速度色散

前两章可以先指定引力，再让一群示踪星在这个势里处于平衡。若要求这些星产生它们自己所处的引力，还要将分布对速度积分，并用所得密度重新计算势。这两个步骤只有互相吻合，才构成一个自洽的无碰撞系统。

Plummer 球提供了完整可算的例子。先从给定的平滑球势求出每一层的源密度与包围质量，再选择一个依赖束缚能量的分布。它在每个半径都有有限的速度范围，速度积分可以化为一维多项式幂积分，最后还能用第二章的 Jeans 方程核对色散。

## 3.1 从球势求出源密度

取尺度 $a>0$、总质量参数 $M>0$、引力常数 $G>0$，设
$$
\phi(r)=-\frac{GM}{\sqrt{r^2+a^2}},\qquad
\Psi(r)=-\phi(r)>0,\qquad
\Psi_0=GM/a .
$$
这里势在无穷远趋零，$\Psi$ 是相对势。对于 $r>0$，
$$
\phi'(r)=\frac{GMr}{(r^2+a^2)^{3/2}},\qquad
\Delta\Phi=\frac1{r^2}\frac{d}{dr}\bigl(r^2\phi'(r)\bigr)
          =\frac{3GM a^2}{(r^2+a^2)^{5/2}} .
$$
原点处 $\Phi$ 关于 $\mathbf x$ 光滑，后一式由连续性成立。Poisson 方程规定的源密度为
$$
\rho_P(r)=\frac{3M a^2}{4\pi(r^2+a^2)^{5/2}}
         =\rho_0\left(\frac{\Psi(r)}{\Psi_0}\right)^5,\qquad
\rho_0=\frac{3M}{4\pi a^3}.
$$
又因为 $\bigl(r^2\phi'(r)\bigr)'=4\pi G r^2\rho_P(r)$，从零半径积分得
$$
M(r)=4\pi\int_0^r u^2\rho_P(u)\,du
    =\frac{r^2\phi'(r)}{G}=\frac{Mr^3}{(r^2+a^2)^{3/2}} .
$$
令 $r\to\infty$ 得总质量 $M$。中心处密度有限，外部密度按 $r^{-5}$ 衰减。

## 3.2 由束缚能量构造自洽分布

定义单位质量束缚能量 $\mathcal E=\Psi(r)-|\mathbf v|^2/2=-E$，并记 $w_+=\max(w,0)$。在固定 Plummer 势里取
$$
f(\mathbf x,\mathbf v)=A(\mathcal E_+)^{7/2}.
$$
它是 $C^1$ 非负函数，沿特征不变，且每点的速度仅在 $|\mathbf v|<\sqrt{2\Psi}$ 时有正密度。振幅 $A$ 仍需由 Poisson 方程确定。

**命题 3.1（自洽 Plummer 分布与等向色散）。** 取
$$
A=\frac{64\rho_0}{7\sqrt2\,\pi^2\Psi_0^5},
$$
则 $f$ 产生的空间密度恰为 $\rho_P$，所以 $(f,\Phi)$ 满足稳态无碰撞 Boltzmann–Poisson 系统。每个方向的速度分量均具有方差 $\Psi/6$。

**证明。** 在速度积分中用速率 $v=|\mathbf v|$，令 $u=v^2/(2\Psi)$。于是 $v^2\,dv=\sqrt2\,\Psi^{3/2}u^{1/2}\,du$，密度为
$$
\int_{\mathbb R^3}f\,d^3\mathbf v
=4\pi\sqrt2\,A\Psi^5 I_0,\qquad
I_0=\int_0^1u^{1/2}(1-u)^{7/2}\,du=\frac{7\pi}{256}.
$$
这里用 Beta 积分 $B(x,y)=\int_0^1u^{x-1}(1-u)^{y-1}\,du$。分部积分给 $B(x+1,y)=x B(x,y)/(x+y)$ 以及交换两个自变量后的递推式。由代换 $u=\sin^2\theta$ 有 $B(1/2,1/2)=\pi$，递推得 $I_0=B(3/2,9/2)=7\pi/256$。代入 $A$，上面的密度就是 $\rho_0(\Psi/\Psi_0)^5$。结合第一章的平稳性和本章的 Poisson 计算，得到所需的自洽性。

求 $\langle v^2\rangle$ 时，在速度积分的分子多乘 $v^2=2\Psi u$。所以
$$
\langle v^2\rangle
=2\Psi\,\frac{B(5/2,9/2)}{B(3/2,9/2)}
=2\Psi\,\frac{3/2}{6}=\frac{\Psi}{2}.
$$
速度各向同性使三个坐标方差相同，且各自均值为零，因此每个方向的方差为 $\Psi/6$。$\square$

## 3.3 从径向矩复查平衡

取各向同性的 $\beta=0$。上面的速度积分给 $p_r=\rho_P\Psi/6$。由于 $\rho_P=(\rho_0/\Psi_0^5)\Psi^5$，有 $p_r'=\rho_P\Psi'=-\rho_P\phi'$，正好是径向 Jeans 方程。$p_r$ 随 $r\to\infty$ 趋于零，所以也符合第二章积分公式所需的远端条件。

取合成参数 $G=M=a=1$，在 $r=\sqrt3$ 处有
$$
\Psi=\tfrac12,\qquad
\rho_P=\frac{3}{128\pi},\qquad
M(r)=\frac{3\sqrt3}{8},\qquad
\sigma_r^2=\tfrac1{12}.
$$
此处速度仅在 $|\mathbf v|<1$ 有正密度。若把 $\mathcal E$ 的幂改成 $3/2$，所得分布仍在固定势中保持平稳。但把 $v^2/(2\Psi)$ 代入速度积分后，密度与 $\Psi^3$ 成正比，无法用单一常量配成 Poisson 方程所需的 $\Psi^5$。因此按轨道积分构造平衡和核对自洽引力是两个各自要完成的步骤。

## 练习

<div data-mb-exercise="stellar-plummer-half-mass-radius">

**练习 3.1.** 求 Plummer 球的半质量半径 $r_{1/2}$。用这个半径计算相对势 $\Psi(r_{1/2})$ 和任一速度分量的方差。

</div>

<div data-mb-exercise="stellar-plummer-potential-density-factor">

**练习 3.2.** 取 $G=M=a=1$，在 $r=0$ 和 $r=\sqrt3$ 分别求 $\Delta\Phi$、质量密度和非零分布所允许的速率上限。核对在这两个位置 Poisson 方程给出的系数。

</div>

<div data-mb-exercise="stellar-plummer-rescaled-distribution">

**练习 3.3.** 将命题 3.1 的 $f$ 在固定 Plummer 势中乘以 $2$。判断它是否仍满足平稳无碰撞方程。求空间密度与总质量，并检查它与同一个势能否构成自洽对。

</div>

<div data-mb-exercise="stellar-plummer-jeans-quadrature">

**练习 3.4.** 从 $\rho_P\propto\Psi^5$、$\phi=-\Psi$ 和各向同性 Jeans 积分公式直接计算 $\sigma_r^2$。对 $G=1,M=2,a=1,r=\sqrt3$ 的参数，求 $\sigma_r^2$ 与每个方向的速度标准差。

</div>

<div data-mb-exercise="stellar-plummer-power-law-selection">

**练习 3.5.** 在同一个固定 Plummer 势中，令 $f_p=A(\mathcal E_+)^p$，其中 $p>1$。求对应 $\rho_f$ 对 $\Psi$ 的幂次以及单方向速度方差，说明哪个指数能与 Plummer 势的 Poisson 源相符。用 $p=3/2$ 核对幂次与色散。

</div>
