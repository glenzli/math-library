# 第二章　把连续对称变成一条局部守恒律

把一个波形向右平移，波速不应因为原点选在别处而改变。把两个遵循相同规律的实场在各自的取值平面内同时旋转，方程也可能保持原样。前一种变换移动时空坐标，后一种只改同一点上的场值。把这两种变化统一写进一阶变分，可以明确它们各自产生什么流，也能看清当拉格朗日密度只改变一个总散度时，流中需要补上哪一项。

## 2.1　坐标移动与固定坐标处的场变化

沿用[第一章](01_local_actions_and_compactly_supported_variations.md)的时空坐标和正则性。现在场有 $r\ge1$ 个实分量 $\phi^a$，重复的场指标 $a$ 从 $1$ 求和到 $r$。记 $p_\mu^a=\partial_\mu\phi^a$，对一阶拉格朗日密度 $L(x,\phi,p)$ 定义

$$
\pi_a^\mu=L_{p_\mu^a},\qquad
\mathcal E_a=L_{\phi^a}-\partial_\mu\pi_a^\mu .
$$

这里 $L_{\phi^a}$ 是 $L$ 对场值槽位的偏导，$\mathcal E_a=0$ 是在壳条件。逐分量应用第一章的 (1.3)，对固定坐标变化 $Q^a$ 有

$$
L_{\phi^a}Q^a+\pi_a^\mu\partial_\mu Q^a
=\mathcal E_aQ^a+\partial_\mu(\pi_a^\mu Q^a).
\tag{2.1}
$$

设 $X_\epsilon$ 是局部坐标变换，$\Phi_\epsilon(x,w)$ 是同时改变场值的映射，$w\in\mathbb R^r$ 是独立的场值变量。两者与参数联合 $C^2$，在 $\epsilon=0$ 分别为恒等坐标变换和原场值。对小 $\epsilon$，$X_\epsilon$ 为局部微分同胚，以

$$
\phi_\epsilon(X_\epsilon(x))=\Phi_\epsilon(x,\phi(x))
$$

定义新场。记无穷小坐标生成元为 $\xi^\mu(x)=\partial_\epsilon X_\epsilon^\mu(x)|_0$，场值生成元为 $\eta^a(x,w)=\partial_\epsilon\Phi_\epsilon^a(x,w)|_0$。对定义式求导，固定坐标处的场变化为

$$
Q^a(x)=\left.\frac{\partial}{\partial\epsilon}\phi_\epsilon^a(x)\right|_0
=\eta^a(x,\phi(x))-\xi^\nu(x)\partial_\nu\phi^a(x).
\tag{2.2}
$$

例如采用 $X_\epsilon(x)=x+\epsilon e_\nu$、$\Phi_\epsilon(x,w)=w$，就是让同一个波形向坐标正方向移动；在原坐标处，新场是 $\phi(x-\epsilon e_\nu)$，所以 $Q=-\partial_\nu\phi$。

## 2.2　含散度项的 Noether 恒等式

把变换后的作用量密度拉回原坐标，记

$$
\mathcal L_\epsilon(x)
=L\big(X_\epsilon(x),\phi_\epsilon(X_\epsilon(x)),
      D\phi_\epsilon(X_\epsilon(x))\big)\det DX_\epsilon(x).
$$

导数 $D\phi_\epsilon$ 在变换后的坐标求取，Jacobian 行列式在 $\epsilon=0$ 附近为正。若对于每个场，

$$
\left.\frac{\partial}{\partial\epsilon}\mathcal L_\epsilon(x)\right|_0
=\partial_\mu B^\mu(x,\phi(x),D\phi(x))
\tag{2.3}
$$

成立，其中 $B$ 为给定的 $C^1$ 通量表达式，则称该变化为一阶变分对称，允许密度改变一个散度。边界效应在 (2.3) 的右侧显式保留。

**定理 2.1（离壳 Noether 恒等式）。** 对上述任一变分对称，定义 Noether 流

$$
j^\mu=\pi_a^\mu Q^a+\xi^\mu L-B^\mu .
\tag{2.4}
$$

则任意允许的场都满足

$$
\partial_\mu j^\mu=-\mathcal E_aQ^a .
\tag{2.5}
$$

故流在壳时满足 $\partial_\mu j^\mu=0$。

**证明。** 拉回密度的一阶变化来自三处。固定坐标处的场和场导数变化贡献 $L_{\phi^a}Q^a+\pi_a^\mu\partial_\mu Q^a$。计算点从 $x$ 移到 $X_\epsilon(x)$ 的变化贡献 $\xi^\mu\partial_\mu L$，这里是 $L$ 已代入场之后的总导数。最后，$\det(I+\epsilon D\xi+o(\epsilon))$ 的一阶项是 $\epsilon\partial_\mu\xi^\mu$，给出 $L\partial_\mu\xi^\mu$。后两项相加为 $\partial_\mu(\xi^\mu L)$。对第一处用 (2.1)，得到

$$
\left.\frac{\partial}{\partial\epsilon}\mathcal L_\epsilon\right|_0
=\mathcal E_a Q^a+\partial_\mu(\pi_a^\mu Q^a+\xi^\mu L).
$$

与 (2.3) 相等再移项，便得到 (2.5)。$\square$

这个论证给出局部流的散度。若想把某个空间区域内的流密度积分为守恒量，还需要计算区域边界上的流出量。关于变分恒等式与散度关系的历史来源，可参见 [Noether 1918 年论文，第 1–2 节，Tavel 译本](https://arxiv.org/abs/physics/0503066v3)。

## 2.3　时空平移产生能量与动量流

对坐标方向 $e_\nu$ 的平移，代入 $Q^a=-\partial_\nu\phi^a$、$\xi^\mu=\delta^\mu_\nu$。如 $L$ 对该坐标无显含依赖，则拉回后的密度一阶不变，可以取 $B=0$。令

$$
T^\mu{}_\nu=\pi_a^\mu\,\partial_\nu\phi^a-\delta^\mu_\nu L .
\tag{2.6}
$$

这是按现有坐标与拉格朗日密度定义的正则能量–动量张量。按本节选择的坐标平移方向，(2.4) 给出 $j^\mu=-T^\mu{}_\nu$；若选择反方向的生成元，便给出 $+T^\mu{}_\nu$。

对显含坐标的密度，仍可直接计算。链式法则将 $\partial_\nu L$ 分解为

$$
\partial_\nu^{\mathrm{exp}}L+L_{\phi^a}\partial_\nu\phi^a
+\pi_a^\rho\partial_\nu\partial_\rho\phi^a.
$$

在 $\partial_\mu T^\mu{}_\nu$ 中，最后一项与 $\pi_a^\mu\partial_\mu\partial_\nu\phi^a$ 抵消，由此得到离壳等式

$$
\partial_\mu T^\mu{}_\nu
=-\mathcal E_a\partial_\nu\phi^a-\partial_\nu^{\mathrm{exp}}L.
\tag{2.7}
$$

例如对第一章的单实场，$T^0{}_0=\tfrac12\phi_t^2+\tfrac12|\nabla\phi|^2+\tfrac12m^2\phi^2$，而 $T^i{}_0=-\phi_t\partial_i\phi$。这里能量密度的梯度项带正号，正是 (2.6) 中减去 $L$ 的结果。

## 2.4　两个实场的内部旋转

取 $\phi=(u,v)$。令 $g^{\mu\nu}$ 为对角矩阵 $\operatorname{diag}(1,-1,\ldots,-1)$，记 $\partial^\mu=g^{\mu\nu}\partial_\nu$ 和 $\Box=\partial_t^2-\Delta$。对给定 $V\in C^2(\mathbb R)$，设

$$
L=\frac12\partial_\mu u\,\partial^\mu u
 +\frac12\partial_\mu v\,\partial^\mu v
 -V(u^2+v^2).
$$

取固定坐标处的二维旋转，$u_\epsilon+iv_\epsilon=e^{i\epsilon}(u+iv)$。这个群同构于 $U(1)$。因为旋转保持 $u^2+v^2$，也保持各坐标导数构成的二维向量的长度，故密度不变。此时 $\xi=0$，$Q=(-v,u)$，$B=0$，由 (2.4) 得

$$
j^\mu=u\,\partial^\mu v-v\,\partial^\mu u .
\tag{2.8}
$$

可直接核对 $\partial_\mu j^\mu=u\Box v-v\Box u$。代入 $\mathcal E_u=-\Box u-2uV'(u^2+v^2)$ 和对应的 $\mathcal E_v$，就得到 $v\mathcal E_u-u\mathcal E_v$，与 (2.5) 一致。

**例 2.1（一对带流的平面波）。** 取 $V(s)=m^2s/2$ 和常振幅 $A_0>0$，令 $u=A_0\cos\theta$、$v=A_0\sin\theta$，$\theta=\omega t-\mathbf k\cdot\mathbf x$。当 $\omega^2=|\mathbf k|^2+m^2$，两分量分别满足 Klein–Gordon 方程。由 (2.8)，$j^\mu=A_0^2\partial^\mu\theta$，故 $j^0=A_0^2\omega$、$j^i=A_0^2 k_i$。两个量都为常数，可以直接核对散度为零。

若将势能换成 $(m_u^2u^2+m_v^2v^2)/2$ 且 $m_u,m_v>0$ 不同，同一个式子 (2.8) 的散度在壳时变成 $(m_u^2-m_v^2)uv$。例如取空间常值解 $u=\cos(m_u t)$、$v=\cos(m_v t)$，则 $t=0$ 处的散度非零。内部旋转失去对称性后，即使两条场方程都成立，旧流也可以不守恒。

## 习题

<div data-mb-exercise="constant-field-shift-current">

**2.1　给场值加上同一个常数。** 对无质量自由标量场取固定坐标变换 $\phi_\epsilon=\phi+\epsilon$。求其 Noether 流与离壳散度。若添加势能 $-V(\phi)$，求同一个流在壳时的散度。

</div>

<div data-mb-exercise="quasisymmetry-boundary-current-cancellation">

**2.2　边界项也会参与计算。** 令 $\alpha(t)\in C^3$，并在无质量标量密度中加入 $\partial_t(\alpha(t)\phi)$。对固定坐标的常量平移 $\phi_\epsilon=\phi+\epsilon$，计算 (2.3) 的 $B$，再计算 (2.4) 的流。

</div>

<div data-mb-exercise="internal-charge-and-energy-for-plane-wave">

**2.3　同一个波的两种密度。** 对例 2.1 取 $\omega>0$，用 (2.6) 求能量密度 $T^0{}_0$，再与内部旋转的密度 $j^0$ 作比。

</div>

<div data-mb-exercise="off-shell-time-translation-residual">

**2.4　直接核对一个离壳例子。** 在一维无质量模型中取 $\phi(t,x^1)=t^2 x^1$。分别计算 $T^0{}_0,T^1{}_0$ 及其散度，验证与 (2.7) 中的 $-\mathcal E(\phi)\partial_t\phi$ 相同。

</div>

<div data-mb-exercise="spatially-varying-mass-breaks-translation">

**2.5　时间方向和空间方向的差别。** 对单实场令 $L=\tfrac12\partial_\mu\phi\,\partial^\mu\phi-\tfrac12 b(\mathbf x)\phi^2$，其中 $b>0$ 为 $C^2$ 函数。给出在壳的 $\partial_\mu T^\mu{}_0$ 和 $\partial_\mu T^\mu{}_i$，并说明何时有显含空间坐标引起的散度项。

</div>

[查看习题解答](SOLUTIONS.md#第二章)
