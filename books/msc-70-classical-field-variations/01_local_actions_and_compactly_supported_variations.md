# 第一章　只在内部拨动一下，怎样得到场方程

弦的波峰和波谷随时间移动，作用量却对整个时空区域取一个数。要从这个数恢复每一点的运动方程，可以把场只在一个小邻域内抬高一点，保持别处原样。把这一变化代入作用量，再将导数从试探函数移回原来的场，局部方程就会出现。这个过程也解释了为什么改变作用量的边界项，可以改变边界数据所起的作用，却仍给出同一个内部方程。

## 1.1　局部作用量和它的一阶变化

取 $d\ge1$，用 $x=(x^0,\ldots,x^d)=(t,\mathbf x)$ 表示 $\mathbb R^{1+d}$ 的时空坐标。记 $\partial_\mu=\partial/\partial x^\mu$，重复的时空指标 $\mu$ 从 $0$ 求和到 $d$。在本书涉及传播的模型中取传播速度的单位使 $c=1$，故时间和空间坐标可用同一长度单位。记 $\nabla,\Delta$ 为对 $\mathbf x$ 的空间梯度与 Laplace 算子。

设 $U\subset\mathbb R^{1+d}$ 是有界开集，在需要边界积分时假定 $\partial U$ 分片 $C^1$。实标量场 $\phi$ 在 $\overline U$ 的一个邻域中为 $C^2$。取实值 $C^2$ 函数 $L(x,a,p)$，其中 $a\in\mathbb R$、$p\in\mathbb R^{1+d}$ 分别代表场值和它的一阶偏导数。定义**作用量**

$$
S_U[\phi]=\int_U L(x,\phi(x),D\phi(x))\,\mathrm d^{d+1}x.
$$

这些连续被积函数在紧的闭包上有界。对 $h\in C_c^\infty(U)$，即在 $U$ 内部具有紧支撑的光滑实函数，令 $\phi_\epsilon=\phi+\epsilon h$。一阶变分是 $\delta S_U[\phi](h)=\frac{\mathrm d}{\mathrm d\epsilon}|_{\epsilon=0}S_U[\phi_\epsilon]$。用 $L_a$、$L_{p_\mu}$ 表示对独立槽位 $a,p_\mu$ 的偏导；写到场上时，默认在 $(x,\phi(x),D\phi(x))$ 求值。

**定理 1.1（紧支变分与 Euler–Lagrange 方程）。** 定义

$$
\mathcal E_L(\phi)=L_a-\partial_\mu L_{p_\mu}.
\tag{1.1}
$$

这里 $\partial_\mu L_{p_\mu}$ 是已经代入场之后对 $x^\mu$ 的导数。对所有 $h\in C_c^\infty(U)$，

$$
\delta S_U[\phi](h)=\int_U\mathcal E_L(\phi)h\,\mathrm d^{d+1}x .
\tag{1.2}
$$

因此 $\phi$ 对所有紧支变分都驻定，当且仅当 $\mathcal E_L(\phi)=0$ 在 $U$ 中逐点成立。

**证明。** 在 $\epsilon=0$ 附近，只有 $h$ 及 $Dh$ 的紧支撑会贡献变化。$L$ 的一阶导数在这部分时空以及有界的参数范围内一致有界，因而可将求导移入积分。链式法则得到 $L_a h+L_{p_\mu}\partial_\mu h$。对第二项逐坐标分部积分，因 $h$ 在边界附近为零，得到 (1.2)。

若 $\mathcal E_L=0$，(1.2) 立即为零。反过来，$\mathcal E_L(\phi)$ 连续。若它在一点严格为正，就能在该点附近选一个紧支非负光滑函数，积分严格为正。若它在一点严格为负，同样的构造使积分严格为负。两种情形都与驻定性矛盾。$\square$

满足 $\mathcal E_L=0$ 的场称为**在壳**，而对任意足够光滑的场都成立的恒等式叫**离壳**恒等式。把分部积分前的被积函数原样拆开，可得一个稍后会反复使用的离壳等式，

$$
L_a h+L_{p_\mu}\partial_\mu h
=\mathcal E_L(\phi)h+\partial_\mu(L_{p_\mu}h).
\tag{1.3}
$$

它也适用于在边界上取值非零的 $C^1$ 扰动。此时积分中的最后一项一般有边界贡献。

## 1.2　总散度究竟改变了什么

取 $C^3$ 函数 $B^\mu(x,a)$。在场上计算 $\partial_\mu B^\mu(x,\phi(x))$ 时，由链式法则得

$$
\partial_\mu B^\mu(x,\phi(x))
=(\partial_{x^\mu}^{\mathrm{exp}} B^\mu)(x,\phi(x))
+B_a^\mu(x,\phi(x))\partial_\mu\phi(x).
\tag{1.4}
$$

上标 $\mathrm{exp}$ 表示只对显含的坐标求导。右边仍只含场的一阶偏导数，所以可以作为一阶拉格朗日密度的增量。

**命题 1.2（总散度与内部方程）。** 设 $\widetilde L=L+\partial_\mu B^\mu$，其中增量按 (1.4) 理解。则 $\mathcal E_{\widetilde L}(\phi)=\mathcal E_L(\phi)$ 对每个允许的场成立。若 $\partial U$ 分片 $C^1$，作用量差为

$$
S_{U,\widetilde L}[\phi]-S_{U,L}[\phi]
=\int_{\partial U}B^\mu(x,\phi(x))\,n_\mu\,\mathrm d\sigma.
\tag{1.5}
$$

$n$ 是坐标区域的欧氏外单位法向，$\mathrm d\sigma$ 是坐标边界面积元。

**证明。** (1.5) 是对向量场 $B^\mu(x,\phi(x))$ 应用散度定理。对紧支 $h$，两个场 $\phi+\epsilon h$ 与 $\phi$ 在边界附近一致，故边界积分不随 $\epsilon$ 变化。两个作用量的一阶变分因此相同，由 (1.2) 及其证明所用的局部测试函数论证，得到两边的 Euler–Lagrange 表达式逐点相等。$\square$

例如在 $U=(0,1)\times(0,1)$ 取 $L=0$、$B^0(x,a)=a$、$B^1=0$。则 $\widetilde L=\partial_t\phi$，两个密度对任意场都给出零内部方程，但

$$
S_{U,\widetilde L}[\phi]=\int_0^1\big(\phi(1,x^1)-\phi(0,x^1)\big)\,\mathrm dx^1.
$$

取基场 $\phi=0$，让允许改变端面值的扰动为 $h(t,x^1)=t$。对 $L$ 的一阶变分是零，对 $\widetilde L$ 的一阶变分却是 $1$。所以同一个内部方程可以来自不同的边界变分问题。

## 1.3　从作用量读出传播频率

现在取 $m\ge0$，$m$ 的量纲是逆长度，以传播速度为 $1$ 的单位也等于逆时间。自由实标量场的密度取为

$$
L=\frac12(\partial_t\phi)^2-\frac12|\nabla\phi|^2-\frac12 m^2\phi^2 .
\tag{1.6}
$$

若场的量纲固定，各项都是场量纲的平方乘逆长度平方。将 (1.6) 代入 (1.1)，$L_a=-m^2\phi$、$L_{p_0}=\partial_t\phi$、$L_{p_i}=-\partial_i\phi$，故在壳条件是

$$
\partial_t^2\phi-\Delta\phi+m^2\phi=0 .
\tag{1.7}
$$

$m=0$ 时得到波动方程，$m>0$ 时得到 Klein–Gordon 方程。在 $\mathbb R^{1+d}$ 上取 $\phi(t,\mathbf x)=A_0\cos(\omega t-\mathbf k\cdot\mathbf x)$，其中 $A_0\ne0$、$\mathbf k\in\mathbb R^d$、$\omega\in\mathbb R$。时间二阶导给出 $-\omega^2\phi$，空间 Laplace 算子给出 $-|\mathbf k|^2\phi$。因此该非零场满足 (1.7) 当且仅当

$$
\omega^2=|\mathbf k|^2+m^2.
$$

例如在一维取 $m=3$、$k=4$，频率的绝对值是 $5$；无质量时则是 $4$。同一个作用量也能提供守恒律。[下一章](02_noether_identity_and_classical_currents.md) 将不再随意选择扰动，而是以时空平移或内部旋转作为变分的来源。

## 习题

<div data-mb-exercise="wave-with-variable-spatial-coefficient">

**1.1　介质系数随位置变化。** 在一维取 $L=\tfrac12 p_0^2-\tfrac12 a(x^1)p_1^2-V(\phi)$，其中 $a>0$ 为 $C^2$ 函数，$V\in C^2(\mathbb R)$。写出 Euler–Lagrange 方程，再将含 $a$ 的空间项展开。

</div>

<div data-mb-exercise="linearize-double-well-field">

**1.2　双阱势附近的小变分。** 令 $V(\phi)=\lambda(\phi^2-v^2)^2/4$，$\lambda,v>0$，用它替代 (1.6) 的质量势。求所有常值在壳场，并分别在它们附近写出方程对扰动的一阶线性化。

</div>

<div data-mb-exercise="spatial-divergence-boundary-shift">

**1.3　总散度在空间端点留下什么。** 在 $(0,1)\times(0,1)$ 取 $L=0$、$B^1(x,a)=a^2/2$、$B^0=0$。写出 $\widetilde L$ 和两个作用量的差。对 $\phi=1$ 和非紧支变分 $h(t,x^1)=x^1$，求两种一阶变分。

</div>

<div data-mb-exercise="dirichlet-standing-mode-frequency">

**1.4　固定弦的驻波。** 对区间 $0<x^1<\ell$，设 $\phi(t,x^1)=\sin(n\pi x^1/\ell)\cos(\omega t)$，其中 $\ell>0$、$n\ge1$ 为整数。求使它满足 (1.7) 的非负频率，并核对两端的场值。

</div>

<div data-mb-exercise="natural-spatial-neumann-boundary">

**1.5　允许端点自由变化。** 在 $(0,T)\times(0,\ell)$ 用 (1.6)，设 $\phi$ 已在内部满足 (1.7)。现在让扰动在时间端面附近为零，在两个空间端点可以任意取值。证明对这类扰动驻定的充要条件是两个空间端点的 $\partial_1\phi$ 均为零。

</div>

[查看习题解答](SOLUTIONS.md#第一章)
