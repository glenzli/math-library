# 第二章　移走曲率系数后，标量动能从哪里来

第一章中，度量方程含有 $F$ 的二阶导数。若在 $F$ 为正的区域改变度量的尺度，曲率项前的系数可以化为常数。但是尺度在时空中逐点变化，曲率公式会对此产生响应。跟踪体积、曲率和原来的标量动能三项，可以找到这部分变化究竟进入了动能还是边界。即使原作用量只在曲率项中含有标量，换变量后也可能出现独立的标量动能。

## 2.1　共形缩放只需要哪部分曲率公式

沿用[第一章](01_nonminimal_action_and_field_variations.md)的四维号差及曲率约定。对任意光滑实函数 $u$，设 $\widehat g=e^{2u}g$。由于对四维矩阵每一行都乘以 $e^{2u}$，$\det\widehat g=e^{8u}\det g$，故

$$
\mathrm d\mathrm{vol}_{\widehat g}=e^{4u}\mathrm d\mathrm{vol}_g,\qquad
\widehat g^{\mu\nu}=e^{-2u}g^{\mu\nu}.
$$

以下直接计算作用量需要的标量收缩。令 $u_\mu=\partial_\mu u$、$Y=g^{\mu\nu}u_\mu u_\nu$，联络差记为 $C^\rho{}_{\mu\nu}=\widehat\Gamma^\rho{}_{\mu\nu}-\Gamma^\rho{}_{\mu\nu}$。

**命题 2.1（标量曲率的共形公式）。** 上述缩放给出

$$
R_{\widehat g}=e^{-2u}\bigl(R_g-6\Box_g u-6Y\bigr).
\tag{2.1}
$$

**证明。** 把 $\widehat g_{\mu\nu}=e^{2u}g_{\mu\nu}$ 代入 Christoffel 公式。对 $g$ 求导的部分在乘上 $\widehat g^{\mu\nu}$ 时抵消共形因子，剩下

$$
C^\rho{}_{\mu\nu}=\delta^\rho_\mu u_\nu+\delta^\rho_\nu u_\mu-g_{\mu\nu}u^\rho .
$$

将 $\Gamma+C$ 代入曲率坐标式，交叉项与 $\partial C$ 合成 $\nabla C$，两个二次项仍为 $C$ 的乘积。因此 Ricci 差为

$$
\widehat R_{\mu\nu}-R_{\mu\nu}
=\nabla_\rho C^\rho{}_{\mu\nu}-\nabla_\nu C^\rho{}_{\rho\mu}
 +C^\rho{}_{\rho\lambda}C^\lambda{}_{\mu\nu}
 -C^\rho{}_{\nu\lambda}C^\lambda{}_{\mu\rho} .
$$

在四维，$C^\rho{}_{\rho\mu}=4u_\mu$、$g^{\mu\nu}C^\rho{}_{\mu\nu}=-2u^\rho$。所以用 $g^{\mu\nu}$ 收缩两个导数项得到 $-6\Box_g u$。第一个二次项收缩为 $4u_\lambda(-2u^\lambda)=-8Y$。第二个乘积展开为 $C^\rho{}_{\nu\lambda}C^\lambda{}_{\mu\rho}=6u_\mu u_\nu-2g_{\mu\nu}Y$，其收缩等于 $-2Y$。相减便得二次项的总贡献 $-6Y$。最后用 $\widehat g^{\mu\nu}=e^{-2u}g^{\mu\nu}$ 收缩 Ricci，给出 (2.1)。$\square$

## 2.2　把作用量改写为 Einstein 形式

设场值落入一个连通开区间 $\mathcal I_+\subseteq\mathcal I$，且 $F>0$ 在其上成立。令

$$
\widetilde g=F(\phi)g,\qquad
\sigma=\tfrac12\log F(\phi),\qquad
\widetilde X=\widetilde g^{\mu\nu}\partial_\mu\phi\partial_\nu\phi .
\tag{2.2}
$$

因共形因子为正，$\widetilde g$ 的 Lorentz 号型保持原样。把命题 2.1 应用于从 $\widetilde g$ 回到 $g=e^{-2\sigma}\widetilde g$ 的变换，得到

$$
R_g=F\bigl(R_{\widetilde g}+6\widetilde\Box\sigma
           -6\widetilde g^{\mu\nu}\partial_\mu\sigma\partial_\nu\sigma\bigr).
\tag{2.3}
$$

同时 $\mathrm d\mathrm{vol}_g=F^{-2}\mathrm d\mathrm{vol}_{\widetilde g}$、$X=F\widetilde X$。这两条关系决定了 $F$ 的幂次如何抵消。

**定理 2.2（Einstein 形式及局部驻定性）。** 定义

$$
K(\phi)=\frac{Z(\phi)}{F(\phi)}
        +\frac32\left(\frac{F'(\phi)}{F(\phi)}\right)^2,\qquad
W(\phi)=\frac{V(\phi)}{F(\phi)^2}.
\tag{2.4}
$$

则 (1.1) 在变量 $(\widetilde g,\phi)$ 中精确写成

$$
S_U[g,\phi]=
\int_U \bigl(R_{\widetilde g}-K(\phi)\widetilde X-2W(\phi)\bigr)
      \,\mathrm d\mathrm{vol}_{\widetilde g}
 +6\int_U\widetilde\Box\sigma\,\mathrm d\mathrm{vol}_{\widetilde g}.
\tag{2.5}
$$

对紧支变分，第一项定义的 Einstein 形式与原作用量具有一一对应的驻点。

**证明。** 代入 (2.3) 时，$F R_g\,\mathrm d\mathrm{vol}_g$ 中的两个 $F$ 正好与 $F^{-2}$ 抵消。于是曲率项给出 $\widetilde R$、散度项 $6\widetilde\Box\sigma$ 和动能项 $-6(\widetilde\nabla\sigma)^2$。链式法则给 $\partial_\mu\sigma=\tfrac{F'}{2F}\partial_\mu\phi$，因此后一个动能项为 $-\tfrac32(F'/F)^2\widetilde X$。原动能项变为 $-(Z/F)\widetilde X$，势能项变为 $-2V/F^2$，由此得到 (2.5)。

最后的积分是 $\widetilde\nabla^\mu\sigma$ 的散度。紧支改变 $(\widetilde g,\phi)$ 时，场与它的导数在边界附近保持原值，所以散度积分的变化为零。更具体地，它等于坐标散度 $\partial_\mu(\sqrt{|\det\widetilde g|}\,\widetilde\nabla^\mu\sigma)$ 的积分，变分所得也是紧支散度。

变换的逆是 $g=F^{-1}\widetilde g$。在逆度量变量上，若 $h^{\mu\nu}=\delta g^{\mu\nu}$、$\psi=\delta\phi$，则

$$
\widetilde h^{\mu\nu}=F^{-1}h^{\mu\nu}-F^{-2}F'\psi\, g^{\mu\nu}.
$$

给定任意紧支的 $\widetilde h,\psi$，这一线性式唯一恢复紧支 $h$。故在两边对所有紧支变分驻定是等价的。$\square$

移去曲率系数，并不要求先将标量重参数化。对一般标量–张量作用量的这种变量选择，可对照 [Faraoni 与 Lanahan-Tremblay，§IV，式 (24)–(28)](https://arxiv.org/abs/0808.1943)。

## 2.3　什么时候可以把标量动能规范化

若 $K>0$ 在 $\mathcal I_+$ 成立，选 $\phi_\star\in\mathcal I_+$ 并令

$$
\chi(\phi)=\int_{\phi_\star}^{\phi}\sqrt{2K(s)}\,\mathrm ds.
$$

$\chi'>0$，所以 $\chi$ 在此区间上严格递增，并且在像区间上有光滑的逆。由链式法则，$K(\phi)\widetilde X=\tfrac12\widetilde g^{\mu\nu}\partial_\mu\chi\partial_\nu\chi$。于是 (2.5) 的体积分采用规范化的动能，势能为 $W(\phi(\chi))$。若 $K<0$，任意实可逆重参数化只会让 $K$ 乘以一个严格为正的导数平方，故动能系数保留负号。若 $K=0$，该点无法通过光滑且导数非零的重参数化得到正的常系数。

例如取 $F(\phi)=e^{2a\phi}$、$Z=0$，其中 $a\ne0$。此时 $K=6a^2>0$，可以取 $\chi=\sqrt{12}|a|(\phi-\phi_\star)$。也就是说，原作用量中虽没有写出独立的 $Z X$，缩放时的曲率项仍会给出一个标量动能。在具有 $(-,+,+,+)$ 号差的正交标架中，$-K\widetilde X$ 的时间导数平方系数为 $K$，所以 (2.4) 的符号有明确的局部意义。

下一步可以把两条方程代入最简单的常标量假设。它会把标量方程变成一个关于势能的条件，并在某些动能退化模型中留下完全不同的约束。

## 习题

<div data-mb-exercise="conformal-curvature-time-and-space-sign">

**2.1　空间缩放和时间缩放的号差。** 设 $\widehat g=e^{2u}\eta$，其中 $\eta$ 是四维平直度量。对 $u=kx^1$ 和 $u=kt$ 分别计算 $R_{\widehat g}$，$k$ 为给定的非零实常数。

</div>

<div data-mb-exercise="exponential-couplings-in-einstein-form">

**2.2　三个指数耦合。** 取 $F=e^{a\phi}$、$Z=z_0e^{a\phi}$ 和 $V=V_0e^{b\phi}$。求 $K,W$。在动能可规范化的参数范围内，求以 $\chi(0)=0$ 为归一条件的 $\chi$，并写出以 $\chi$ 表示的势能函数 $W$。

</div>

<div data-mb-exercise="kinetic-zero-for-squared-coupling">

**2.3　共形度量存在，规范动能却退化。** 取 $F=1+\phi^2$、$Z=0$。求 $K$ 并找出它的零点。在 $\phi>0$ 上求一个规范化的场坐标 $\chi$，说明为何不能用导数处处非零的实重参数化跨过该零点来得到规范正动能。

</div>

<div data-mb-exercise="nonzero-conformal-boundary-integral">

**2.4　共形散度项的积分可以非零。** 在 $U=(0,1)^4$ 中取 $\widetilde g=\eta$、$\phi=t^2$，函数 $F=e^{2\phi}$、$Z=V=0$，令 $g=F^{-1}\widetilde g$。求 (2.5) 两端体积分之间的差，并解释它为什么仍不改变紧支变分。

</div>

<div data-mb-exercise="negative-kinetic-under-real-reparametrization">

**2.5　正的曲率系数与负的动能系数。** 设 $F=e^{a\phi}$，其中 $a\ne0$，并取 $Z=-2a^2 F$。求 $K$。若用任意光滑可逆的实场坐标 $\chi=\chi(\phi)$ 且 $\chi'\ne0$，证明以 $\chi$ 表示的动能系数仍为负。

</div>

[查看习题解答](SOLUTIONS.md#第二章)
