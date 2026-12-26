# 第一章　哈密顿特征与平稳分布

在球形星团的固定引力势中，可以给两颗星相同的速率与相反的切向速度。它们可能具有相同能量与角动量大小，却绕着同一个轴向相反方向运动。只记录空间密度会把这两种运动合在一起。若在六维相空间记录位置和速度，则可以比较两种轨道在平衡模型中的权重。

本章把已有的无碰撞特征流用于引力系统。沿一个轨道不变的量，可以用来构造整片相空间上不随时间变动的分布。我们先给出这条充分条件，再用两个可手算的平衡说明它怎样限制密度、速度和自洽引力。

## 1.1 单星轨道与分布的输运

记 $\mathbf x,\mathbf v\in\mathbb R^3$ 为位置与速度。给定实的引力势 $\Phi(t,\mathbf x)$，以单位质量的能量
$$
H(t,\mathbf x,\mathbf v)=\tfrac12|\mathbf v|^2+\Phi(t,\mathbf x)
$$
作哈密顿量。设 $\Phi$ 对时间连续、对空间有连续的二阶导数。单星特征满足
$$
\dot{\mathbf x}=\mathbf v,\qquad
\dot{\mathbf v}=-\nabla_{\mathbf x}\Phi .
$$
以下出现时间导数时，所需的时间光滑性另行假定。用 $f(t,\mathbf x,\mathbf v)\ge0$ 表示单位相空间体积的质量。位置上的质量密度为 $\rho_f(t,\mathbf x)=\int_{\mathbb R^3} f(t,\mathbf x,\mathbf v)\,d^3\mathbf v$。在平均场无碰撞模型中，给定势内的经典分布满足无碰撞 Boltzmann 方程
$$
\partial_t f+\mathbf v\cdot\nabla_{\mathbf x} f
-\nabla_{\mathbf x}\Phi\cdot\nabla_{\mathbf v} f=0.
$$

**命题 1.1（沿特征输运与体积）。** 对 $C^1$ 分布，该方程等价于在每条特征的存在区间内 $f(t,\mathbf x(t),\mathbf v(t))$ 恒定。相空间流在有定义的区域保持六维体积。

**证明。** 沿轨道使用链式法则，上式的左边即 $d[f(t,\mathbf x(t),\mathbf v(t))]/dt$。势的正则性保证过任一相点有局部特征，因此也能从沿轨道恒定得到逐点方程。记相空间速度为 $b(t,\mathbf x,\mathbf v)=(\mathbf v,-\nabla_{\mathbf x}\Phi)$，则 $\operatorname{div}_{(\mathbf x,\mathbf v)}b=0$，因为第一组分与位置无关，第二组分与速度无关。流对初值的导数矩阵满足线性变分方程，其行列式的导数等于行列式乘 $\operatorname{div}b$。初始行列式为一，故此后恒为一。$\square$

在特征流可逆且 $f$ 可积的区间上，沿特征恒定和体积保持还给出总相空间质量守恒。给定势时，可以用 $f$ 计算示踪星如何分布。若要求这些星本身产生整个势，还须满足 $\Delta\Phi=4\pi G\rho_f$ 以及指定的引力边界条件，其中 $G>0$ 是引力常数。

## 1.2 固定球势中的轨道积分

设 $\Phi(\mathbf x)=\phi(r)$，$r=|\mathbf x|$，且 $\Phi$ 与时间无关。单位质量能量 $E$ 与单位质量角动量 $\mathbf L$ 定义为
$$
E=\tfrac12|\mathbf v|^2+\Phi,\qquad
\mathbf L=\mathbf x\times\mathbf v .
$$
沿特征，
$$
\dot E=\mathbf v\cdot(-\nabla\Phi)+\nabla\Phi\cdot\mathbf v=0,\qquad
\dot{\mathbf L}=\mathbf x\times(-\nabla\Phi)=0.
$$
后一式使用球势的力和 $\mathbf x$ 平行，在势能光滑延伸到原点时也成立。故 $L^2=|\mathbf L|^2$ 也是轨道积分。

**命题 1.2（用轨道积分构造平衡）。** 若 $F$ 为所取积分值范围上的非负 $C^1$ 函数，则 $f(\mathbf x,\mathbf v)=F(E,L^2)$ 是无碰撞 Boltzmann 方程的平稳解。它在位置和速度同时作空间旋转时不变，对 $\mathbf v\mapsto-\mathbf v$ 也不变。若只依赖 $E$，它在每个固定位置对速度的旋转不变。

**证明。** 两个自变量沿特征都不变，所以 $F(E,L^2)$ 沿特征不变，由命题 1.1 得平稳性。空间旋转保持 $|\mathbf x|$、$|\mathbf v|$、$|\mathbf x\times\mathbf v|$，速度反号同样保持这三个量。固定位置时，$E$ 中关于速度的部分只有 $|\mathbf v|^2/2$，给最后一条。$\square$

例如在 $\Phi=\tfrac12\Omega^2 r^2$、$\Omega>0$ 的固定球势中，取 $f=A\exp(-E/s^2)$，其中 $A,s>0$。三维高斯积分给
$$
\rho_f(r)=A(2\pi s^2)^{3/2}
             \exp\left(-\frac{\Omega^2 r^2}{2s^2}\right),
\qquad
\frac{\int_{\mathbb R^3}v_i^2 f\,d^3\mathbf v}{\rho_f(r)}=s^2
\quad (i=1,2,3).
$$
取 $\Omega=s=1$、$A=(2\pi)^{-3/2}$，则 $\rho_f(0)=1$、$\rho_f(\sqrt{2\log2})=1/2$。而 $\Delta\Phi=3$ 是常量，所以这份示踪密度无法产生所给谐振势。第三章将同时核对平稳性和 Poisson 方程。

## 1.3 只记录角动量模长会遗漏什么

固定一个旋转轴，记 $L_3$ 为 $\mathbf L$ 沿这条轴的分量。它也在固定球势的每条轨道上恒定。仍在谐振势中取正的参数 $\ell_*$ 与 $0<\varepsilon<1$，可以构造
$$
f(\mathbf x,\mathbf v)=A\mathrm e^{-E/s^2}
      \left(1+\varepsilon\tanh\left(\frac{L_3}{\ell_*}\right)\right).
$$
这份分布光滑、正且沿特征恒定。取 $\mathbf x=(1,0,0)$，令 $\mathbf v_\pm=(0,\pm1,0)$。两个相点的 $E,L^2$ 各自相等，但 $L_3$ 分别为 $1,-1$，所以分布值不同。在每个固定位置，括号中的新增项对速度反号变号，积分后消失，因此两模型的空间密度相同。命题 1.2 给出一类平衡分布的充分条件，角动量的方向也可以参与构造平衡。

## 练习

<div data-mb-exercise="stellar-harmonic-orbit-integrals">

**练习 1.1.** 对 $\Phi=r^2/2$，从 $\mathbf x(0)=(1,0,0)$、$\mathbf v(0)=(0,2,0)$ 出发。写出轨道，求 $t=\pi/2$ 的位置与速度，并直接核对两个时刻的 $E$ 和 $\mathbf L$。

</div>

<div data-mb-exercise="stellar-time-dependent-force-energy">

**练习 1.2.** 设 $\Phi(t,\mathbf x)=\alpha(t)|\mathbf x|^2/2$，其中 $\alpha$ 是光滑函数。求沿轨道的 $dH/dt$，并检查此时相空间散度。若 $\alpha'(0)=1$ 且 $|\mathbf x(0)|=2$，求初始的能量变化率。

</div>

<div data-mb-exercise="stellar-gaussian-tracer-normalization">

**练习 1.3.** 取 $\Phi=2r^2$、$s^2=2$、$A=(4\pi)^{-3/2}$，沿用本章的高斯分布 $f=A\mathrm e^{-E/s^2}$。求空间密度、整体系的质量及每个速度分量的方差，并检查它能否单独产生这个势。

</div>

<div data-mb-exercise="stellar-angular-momentum-biased-gaussian">

**练习 1.4.** 对固定球势取 $f=A\exp[-(E+\gamma L^2/2)/s^2]$，其中 $\gamma\ge0$。在固定 $r>0$ 处分解速度为一个径向分量和两个正交切向分量，求密度以及三个速度分量的方差。

</div>

<div data-mb-exercise="stellar-rotating-distribution-density">

**练习 1.5.** 对第 1.3 节的分布，在位置 $\mathbf x=(a,0,0)$、$a>0$ 处求 $L_3$ 与 $v_2$ 的关系。证明其密度仍等于没有角动量修正时的密度，但平均 $v_2$ 严格为正。

</div>
