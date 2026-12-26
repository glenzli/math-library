# 第一章　曲率前的标量怎样进入两条场方程

考虑一个原本在给定时空中传播的标量场。如果把标量曲率前的常系数换成随场值变化的函数 $F(\phi)$，改变标量时便会直接改变曲率项。改变度量时还有另一种效应：曲率变分中的散度被 $F(\phi)$ 加权，分部积分后会留下 $F$ 的二阶导数。这两种变化要分别求，才能判断一对度量和标量是否共同满足场方程。

## 1.1　作用量与号差

在四维光滑时空上取 Lorentz 度量 $g$，号差 $(-,+,+,+)$。为进行局部计算，取一个坐标图内相对紧的开区域 $U$，并假定度量与场都在其闭包的邻域内光滑。用 $\nabla$ 表示 $g$ 的 Levi-Civita 联络，约定

$$
[\nabla_\mu,\nabla_\nu]v^\rho=R^\rho{}_{\sigma\mu\nu}v^\sigma,\qquad
R_{\sigma\nu}=R^\rho{}_{\sigma\rho\nu},\qquad
R=g^{\mu\nu}R_{\mu\nu}.
$$

令 $G_{\mu\nu}=R_{\mu\nu}-\tfrac12 Rg_{\mu\nu}$、$\Box_g=\nabla_\mu\nabla^\mu$。指标由 $g$ 升降，重复的时空指标从 $0$ 求和到 $3$。在平直坐标中，此号差给 $\Box_g=-\partial_t^2+\Delta$。体积密度为 $\mathrm d\mathrm{vol}_g=\sqrt{|\det g|}\,\mathrm d^4x$。

标量 $\phi$ 取值于开区间 $\mathcal I\subset\mathbb R$，函数 $F,Z,V$ 都在 $\mathcal I$ 上光滑。记 $X=g^{\mu\nu}\partial_\mu\phi\,\partial_\nu\phi$，定义无其他物质项的作用量

$$
S_U[g,\phi]=\int_U\bigl(F(\phi)R-Z(\phi)X-2V(\phi)\bigr)\,\mathrm d\mathrm{vol}_g .
\tag{1.1}
$$

取光速单位 $c=1$，并将共同的正归一因子省去。若将 $\phi,F,Z$ 归一为无量纲量，则 $R,X,V$ 都以逆长度平方为单位。$F$ 非常数时，称曲率项对标量有**非最小耦合**。本章的局部变分容许 $F$ 取零或负值。施加紧支变分时，$\phi$ 在变分支撑上的像是 $\mathcal I$ 内的紧集，小的参数变化仍保持场值在 $\mathcal I$ 内。

## 1.2　固定度量时的标量方程

**命题 1.1（标量变分）。** 固定 $g$，对任意 $\psi\in C_c^\infty(U)$，沿 $\phi+\epsilon\psi$ 的一阶变分为

$$
\delta_\phi S_U(\psi)=\int_U\mathcal P\,\psi\,\mathrm d\mathrm{vol}_g,\qquad
\mathcal P=F'R+Z'X+2Z\Box_g\phi-2V' .
\tag{1.2}
$$

其中撇号表示以场值为变量的导数。对所有紧支 $\psi$ 驻定等价于 $\mathcal P=0$。

**证明。** 直接求导，被积函数的一阶变化为 $(F'R-Z'X-2V')\psi-2Z\nabla^\mu\phi\,\nabla_\mu\psi$。差只出现在紧支撑上，故求导与积分可交换。对任意向量场 $Y$，由联络迹 $\Gamma^\rho{}_{\rho\mu}=\partial_\mu\log\sqrt{|\det g|}$ 有 $\sqrt{|\det g|}\nabla_\mu Y^\mu=\partial_\mu(\sqrt{|\det g|}Y^\mu)$。因此紧支散度的积分为零。对最后一项分部积分，得到 $2\nabla_\mu(Z\nabla^\mu\phi)\psi$；而 $\nabla_\mu(Z\nabla^\mu\phi)=Z\Box_g\phi+Z'X$，合并后即得 (1.2)。若连续函数 $\mathcal P$ 在一点非零，可在该点附近取同号试探函数使积分非零，故得到驻定性的充要条件。$\square$

## 1.3　度量变分中的两次分部积分

用逆度量作变量，记 $h^{\mu\nu}=\delta g^{\mu\nu}$ 为光滑紧支对称张量，令 $h=g_{\mu\nu}h^{\mu\nu}$。由 $g^{\mu\lambda}g_{\lambda\nu}=\delta^\mu_\nu$，有 $\delta g_{\mu\nu}=-h_{\mu\nu}$。Lorentz 号型在非退化度量附近是开条件，小的紧支变分可以取在这一类中。由行列式求导，

$$
\delta\,\mathrm d\mathrm{vol}_g=-\frac12h\,\mathrm d\mathrm{vol}_g .
$$

先算联络差 $C^\rho{}_{\mu\nu}=\delta\Gamma^\rho{}_{\mu\nu}$。令 $k_{\mu\nu}=\delta g_{\mu\nu}$，对度量相容条件变分得 $\nabla_\mu k_{\nu\lambda}=C^\rho{}_{\mu\nu}g_{\rho\lambda}+C^\rho{}_{\mu\lambda}g_{\nu\rho}$。$C$ 的两个下标对称。将以 $\mu,\nu$ 分别为导数指标的式子相加，再减去以 $\lambda$ 为导数指标的式子，解得

$$
C^\rho{}_{\mu\nu}
=-\frac12\bigl(\nabla_\mu h^\rho{}_\nu
             +\nabla_\nu h^\rho{}_\mu-\nabla^\rho h_{\mu\nu}\bigr).
$$

将曲率坐标式中的 $\Gamma$ 换成 $\Gamma+\epsilon C+o(\epsilon)$，一阶项为 $\partial_\mu C^\rho{}_{\nu\sigma}-\partial_\nu C^\rho{}_{\mu\sigma}$ 及原联络和 $C$ 的四个交叉项。合成协变导数就是 $\nabla_\mu C^\rho{}_{\nu\sigma}-\nabla_\nu C^\rho{}_{\mu\sigma}$。收缩得到 $\delta R_{\mu\nu}=\nabla_\rho C^\rho{}_{\nu\mu}-\nabla_\nu C^\rho{}_{\rho\mu}$。再代入

$$
g^{\mu\nu}C^\rho{}_{\nu\mu}=-\nabla_\mu h^{\mu\rho}+\tfrac12\nabla^\rho h,\qquad
C^\rho{}_{\rho\mu}=-\tfrac12\nabla_\mu h
$$

便有

$$
\delta R=R_{\mu\nu}h^{\mu\nu}+\nabla_\mu W^\mu,\qquad
W^\mu=\nabla^\mu h-\nabla_\nu h^{\nu\mu}.
\tag{1.3}
$$

如果曲率的系数是常数，$\nabla_\mu W^\mu$ 只有边界贡献。现在以 $F(\phi)$ 相乘，逐项用乘积法则可得

$$
\begin{aligned}
F\nabla_\mu W^\mu
&=\nabla_\mu\bigl(FW^\mu-h\nabla^\mu F+h^{\nu\mu}\nabla_\nu F\bigr)\\
&\quad +h\Box_g F-h^{\mu\nu}\nabla_\mu\nabla_\nu F .
\end{aligned}
\tag{1.4}
$$

实际计算分两步。先把 $F$ 移入散度，余下 $-(\nabla_\mu F)W^\mu$。再代入 $W^\mu$，将这两项各分部一次，就得到 (1.4) 的第二行。括号中的向量含 $h$ 与它的一阶导数，在紧支变分下仍紧支，其散度积分为零。

**定理 1.2（度量方程）。** 对所有紧支逆度量变分，(1.1) 的一阶变分为 $\delta_g S_U(h)=\int_U\mathcal M_{\mu\nu}h^{\mu\nu}\,\mathrm d\mathrm{vol}_g$，其中

$$
\mathcal M_{\mu\nu}
=FG_{\mu\nu}+g_{\mu\nu}\Box_g F-\nabla_\mu\nabla_\nu F
-Z\left(\partial_\mu\phi\partial_\nu\phi-\tfrac12g_{\mu\nu}X\right)
+Vg_{\mu\nu} .
\tag{1.5}
$$

因此共同驻定的充要条件是 $\mathcal M_{\mu\nu}=0$ 与 $\mathcal P=0$。

**证明。** 在度量变分中固定 $\phi$，故 $F,Z,V$ 不变，且 $\delta X=h^{\mu\nu}\partial_\mu\phi\partial_\nu\phi$。曲率变分 (1.3) 的第一项与它的体积变分合成 $F G_{\mu\nu}h^{\mu\nu}$；(1.4) 在积分中给出其余两个 $F$ 项。将 $-ZX-2V$ 的显式变化与体积变分相加，给出 (1.5) 的最后两项。若其积分配对对所有 $h$ 为零，在任一坐标小邻域中可用只测试某个对称分量的光滑紧支张量，得到 $\mathcal M_{\mu\nu}$ 逐点为零。再由命题 1.1，两个独立的变分共同驻定恰等价于两条场方程。$\square$

对 (1.5) 取迹可得

$$
g^{\mu\nu}\mathcal M_{\mu\nu}=-FR+3\Box_g F+ZX+4V .
\tag{1.6}
$$

这里 $g^{\mu\nu}g_{\mu\nu}=4$，$g^{\mu\nu}G_{\mu\nu}=-R$，所以 $\Box_g F$ 的系数是 $4-1=3$。习题 1.4 会直接计算只固定边界的度量时，(1.4) 的散度为什么仍可贡献一阶变分。

## 1.4　标量方程和共同驻定的差别

取平直度量 $\eta$，令 $F=1$、$Z=1/2$、$V=m^2\phi^2/4$，其中 $m>0$。将场取为 $\phi=A\cos(mt)$，$A\ne0$。此时 $\Box_\eta\phi=m^2\phi$，所以标量方程 $(\Box_\eta-m^2)\phi=0$ 成立。在 $t=0$，场的一阶导数为零，因而 (1.5) 的 $00$ 分量是 $Vg_{00}=-m^2A^2/4$，为非零。固定背景上能传播的标量，并未自动给出耦合变分问题的解。

若 $F>0$，可以让曲率项前的系数变成常数。[第二章](02_conformal_transformation_and_einstein_action.md) 将用度量重标定完成这一步，并计算重新分配给标量的动能。

## 习题

<div data-mb-exercise="field-dependent-scalar-kinetic-variation">

**1.1　动能系数也参与变分。** 设 $F=1+\xi\phi^2$、$Z=1+\lambda\phi^2$、$V=m^2\phi^2/2$，其中 $\xi,\lambda,m$ 为实常数。求 (1.2) 的标量方程，辨认来自 $Z'$ 的项。

</div>

<div data-mb-exercise="pure-trace-inverse-metric-variation">

**1.2　给逆度量一个纯迹变分。** 设 $h^{\mu\nu}=f g^{\mu\nu}$，求 (1.3) 的 $W^\mu$ 和 $\delta R$。同时求 $\delta\,\mathrm d\mathrm{vol}_g$。

</div>

<div data-mb-exercise="trace-eliminates-curvature-in-scalar-equation">

**1.3　用迹消去显式曲率。** 将标量方程乘以 $F$，再加上 (1.6) 乘以 $F'$。在共同驻定时，求所得方程中 $\Box_g\phi$、$X$ 与势能项的系数。计算过程中保持 $F$ 只乘不除。

</div>

<div data-mb-exercise="metric-dirichlet-variation-boundary-example">

**1.4　固定边界度量，散度还能贡献吗？** 在平直单位坐标盒 $U=(0,1)^4$ 上取 $F=1$、$Z=V=0$、$g=\eta$。令 $p(s)=s(1-s)$，$f(x)=\prod_{\mu=0}^3p(x^\mu)$，用 $h^{\mu\nu}=f\eta^{\mu\nu}$ 作变分。验证它在边界取零，并直接求一阶作用量变分。

</div>

<div data-mb-exercise="linear-coupling-flat-check">

**1.5　只由非最小耦合留下的检验。** 在平直度量上取 $F(\phi)=1+\phi$、$Z=V=0$。在 $|x^1|<1/2$ 的坐标区域内，分别用 $\phi=x^1$ 和 $\phi=(x^1)^2$，判断是否满足两条场方程。

</div>

[查看习题解答](SOLUTIONS.md#第一章)
