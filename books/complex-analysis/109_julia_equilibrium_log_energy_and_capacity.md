# 第一百零九章　Julia 集的对数能量变分、平衡测度与容量

上一章建立了连通填充 Julia 集的径向边界测度的全局对数位势公式。本章将通过对数能量的变分刻画，证明该测度为填充集的唯一平衡概率测度。核心论证是零总质量实符号测度的有限对数能量非正：首先采用径向平滑处理对数奇性，再将能量表示为位势的 Dirichlet 能量的相反数。由此确定填充 Julia 集的对数容量，无须对边界施加光滑性条件。

## 109.1 对数能量的符号与归一化

对平面紧集 $K$ 支撑的 Borel 概率测度 $\nu$，定义本章使用的能量

$$
\mathcal E(\nu)=\iint\log|z-w|\,d\nu(z)d\nu(w).
$$

由于支撑紧，距离具有统一上界，故核的正部分积分有限，而负部分可能发散，从而能量允许取值为 $-\infty$。若采用相反的能量核 $\log(1/|z-w|)$，则相应变分问题为最小化；本章采用对数距离作为核，故相应问题为最大化。定义对数容量

$$
\operatorname{cap}(K)=\exp\left(\sup_{\nu\in\mathcal P(K)}\mathcal E(\nu)\right)
$$

（$\exp(-\infty)=0$），其中 $\mathcal P(K)$ 是支撑于 $K$ 的全部 Borel 概率测度。

设 $p$ 是首一且填充集 $K$ 连通的多项式，$\mu$ 为上一章所构造的测度。由于 $U_\mu(z)=0$ 对所有 $z\in K$ 成立，Fubini 的正负部分版本给

$$
\mathcal E(\mu)=0,\qquad
\iint\log|z-w|\,d\nu(z)d\mu(w)=0
\quad(\nu\in\mathcal P(K)).
$$

由对数核正部分的统一上界，以及每个 $z\in K$ 处内层积分恒为零，可知负部分在内层的积分等于正部分积分。再由 Tonelli 定理，交叉积分绝对收敛。

## 109.2 零总质量符号测度的能量平滑

设 $\nu$ 的能量有限，令 $\sigma=\nu-\mu$ 为紧支撑实符号测度，总质量为零。它的能量通过展开定义：

$$
\mathcal E(\sigma)=\mathcal E(\nu)+\mathcal E(\mu)-2
\iint\log|z-w|\,d\nu(z)d\mu(w)=\mathcal E(\nu).
$$

为证明 $\mathcal E(\sigma)\le0$，选取非负径向光滑函数 $\rho$，其支撑包含于单位圆盘且面积积分为一。定义 $\rho_\epsilon(z)=\epsilon^{-2}\rho(z/\epsilon)$，并令 $\sigma_\epsilon=\rho_\epsilon*\sigma$（视为关于面积测度的密度）。

首先证明平滑能量收敛于原能量。该结论可分别对三种正测度配对（$\nu,\nu$；$\nu,\mu$；$\mu,\mu$）建立。对任一配对，记 $\check\rho_\epsilon(z)=\rho_\epsilon(-z)$，则相应平滑核为

$$
L_\epsilon(v)=
\int\log|v-u|(\rho_\epsilon*\check\rho_\epsilon)(u)dA(u).
$$

其中卷积密度非负、径向、总质量一且支撑于半径 $2\epsilon$ 的圆盘。固定 $\epsilon>0$ 时，密度有界；共同紧支撑差集上的 $v$ 满足 $\int\big|\log|v-u|\big| (\rho_\epsilon*\check\rho_\epsilon)(u)dA(u)$ 一致有界（对数奇点局部可积，积分域经平移后仍在某个固定圆盘内）。因此每个有限正测度配对的平滑能量都可用 Fubini 写成 $L_\epsilon$ 的双重积分。由圆周对数平均公式

$$
\frac1{2\pi}\int_0^{2\pi}\log|v-re^{it}|dt
=\log\max(|v|,r)
$$

（该式仅需在除单个半径 $r=|v|$ 外成立，因为点状例外不影响径向面积积分），故 $L_\epsilon(v)\ge\log|v|$，且当 $|v|>2\epsilon$ 时恰等于 $\log|v|$。在 $\nu,\mu$ 的共同紧支撑差集上，当 $0<\epsilon\le1$ 时，$L_\epsilon$ 还具有统一有限上界（由三角不等式及支撑的有界性得到）。由于三种原配对的对数能量均有限，对数核的绝对值在每个配对测度下可积，对角线的配对测度也必为零，否则其负部分积分将发散。由支配收敛定理，逐个配对的平滑能量均趋于其原值；再取相应线性组合，得到

$$
\lim_{\epsilon\downarrow0}\mathcal E(\sigma_\epsilon)=\mathcal E(\sigma).
$$

因此，符号测度的能量计算建立于各正测度配对的绝对可积性之上，不涉及未定义的奇异积分相减。

## 109.3 Dirichlet 能量恒等式及等号条件

对平滑紧支撑密度 $\sigma_\epsilon$ 定义

$$
U_\epsilon(z)=\int\log|z-w|\sigma_\epsilon(w)dA(w).
$$

由对数基本解恒等式，$\Delta U_\epsilon=2\pi\sigma_\epsilon$。作为局部可积核与光滑紧支撑函数的卷积，$U_\epsilon$ 为光滑函数。又因 $\int\sigma_\epsilon=0$，可在积分核中减去 $\log|z|$（$|z|$ 充分大时）；由估计 $\log|z-w|-\log|z|=O(1/|z|)$，得 $U_\epsilon(z)=O(1/|z|)$。对导数同理，减去 $\nabla\log|z|$，再由对数核 Hessian 在远离支撑处的 $O(|z|^{-2})$ 估计，得 $\nabla U_\epsilon(z)=O(|z|^{-2})$。

在半径 $R$ 的大圆盘上使用 Green 公式，

$$
\int_{|z|<R} U_\epsilon\Delta U_\epsilon\,dA
=\int_{|z|=R}U_\epsilon\partial_n U_\epsilon\,ds
-\int_{|z|<R}|\nabla U_\epsilon|^2dA.
$$

令 $R\to\infty$，边界项具有上界 $O(R\cdot R^{-1}\cdot R^{-2})=O(R^{-2})$，因而趋于零。梯度的平方在无穷远处可积，且在紧集上光滑，故

$$
\mathcal E(\sigma_\epsilon)
=\int U_\epsilon \sigma_\epsilon\,dA
=-\frac1{2\pi}\int_{\mathbb C}|\nabla U_\epsilon|^2dA\le0.
$$

令 $\epsilon\downarrow0$，即 $\mathcal E(\sigma)\le0$。

若 $\mathcal E(\sigma)=0$，平滑能量极限与恒等式说明 $\|\nabla U_\epsilon\|_{L^2(\mathbb C)}\to0$。对任意光滑紧支撑函数 $\varphi$，分布基本解和分部积分给

$$
\int\varphi\,\sigma_\epsilon\,dA
=-\frac1{2\pi}\int\nabla\varphi\cdot\nabla U_\epsilon\,dA\longrightarrow0
$$

（由 Cauchy–Schwarz 不等式）。另一方面，$\sigma_\epsilon$ 作为测度在分布意义下趋于 $\sigma$：对连续紧支撑函数的平滑测度测试积分等于原测度对其近似恒等卷积的积分，而卷积一致趋于原函数。因此对任意光滑紧支撑函数均有 $\int\varphi\,d\sigma=0$，由有限测度的唯一性知 $\sigma=0$。故能量非正，且等号仅在 $\nu=\mu$ 时成立。

上述论证还给出适用于一般紧支撑实符号测度的结论。设 $\alpha,\beta$ 为具有共同紧支撑的有限正测度，满足 $\alpha(\mathbb C)=\beta(\mathbb C)$，且 $\iint|\log|z-w||\,d\alpha(z)d\alpha(w)$、$\iint|\log|z-w||\,d\alpha(z)d\beta(w)$、$\iint|\log|z-w||\,d\beta(z)d\beta(w)$ 均有限。则 $\tau=\alpha-\beta$ 满足 $|\tau|\le\alpha+\beta$，故其符号对数能量绝对可积并可通过同样的三项展开定义。109.2 的平滑核支配、一致紧支撑和三种配对的绝对可积性对 $\alpha,\beta$ 仍成立，109.3 的远场估计仅要求 $\tau$ 总质量为零。因此 $\mathcal E(\tau)\le0$，且等号当且仅当 $\tau=0$。此结论不要求支撑连通，也不要求两正测度各自为概率。

## 109.4 平衡测度唯一性及容量

上一章的位势等式给出 $\mathcal E(\mu)=0$。若 $\mathcal E(\nu)=-\infty$，其能量严格小于零；若其有限，则由 109.1–109.3 得 $\mathcal E(\nu)=\mathcal E(\nu-\mu)\le0$，且等号仅在 $\nu=\mu$ 时成立。因此

$$
\boxed{
\mu\text{ 是 }K\text{ 的唯一对数能量最大化概率测度},
\qquad\operatorname{cap}(K)=1.}
$$

这种唯一最优概率称为对数平衡测度。因 $\mu$ 支撑在 $J=\partial K$，同样结论对 $J$ 本身成立。

对非首一的次数 $d\ge2$ 多项式 $p(z)=a_dz^d+\cdots$，若其填充 Julia 集连通，选 $c\ne0$ 满足 $c^{d-1}=a_d$。则 $q(w)=c\,p(w/c)$ 为首一多项式，且其填充集 $K_q=cK_p$。对于任何紧集 $A$ 和非零复数 $c$，概率测度的线性推送满足 $\mathcal E(c_\#\nu)=\log|c|+\mathcal E(\nu)$，由此 $\operatorname{cap}(cA)=|c|\operatorname{cap}(A)$。所以

$$
\operatorname{cap}(K_p)=|a_d|^{-1/(d-1)}.
$$

本章的容量公式由连通情形的全局位势公式推出；不连通填充集的情况将在下一章另行证明。

## 109.5 习题

<div data-mb-exercise="ch109-ex01">

用上一章的位势处处等于 Green 函数证明 $\mathcal E(\mu)=0$ 与任意 $\nu\in\mathcal P(K)$ 的交叉能量为零，说明正负积分为什么都有限。

</div>

<div data-mb-exercise="ch109-ex02">

证明径向平滑核满足 $L_\epsilon(v)\ge\log|v|$，且当 $|v|>2\epsilon$ 时等号成立，并由此验证 $\sigma_\epsilon$ 的能量趋于 $\sigma$ 的能量。

</div>

<div data-mb-exercise="ch109-ex03">

对总质量零的光滑紧支撑实密度证明位势及梯度的远场衰减，并由 Green 公式推导 Dirichlet 能量恒等式。

</div>

<div data-mb-exercise="ch109-ex04">

证明若 $\nu\in\mathcal P(K)$ 与 $\mu$ 的能量差为零，则 $\nu=\mu$（用平滑梯度的 $L^2$ 范数和测试函数）。由此证明平衡测度的唯一性及首一连通填充 Julia 集的容量。

</div>

<div data-mb-exercise="ch109-ex05">

证明复线性伸缩下对数容量的缩放律，并应用于 $p(z)=2z^3$，直接计算填充 Julia 集的半径和容量。

</div>

[本章习题解答](SOLUTIONS.md#第一百零九章)
