# 第一百零九章　Julia 集的对数能量、平衡测度与容量

上一章已建立连通填充 Julia 集上径向测度的全局连续对数位势。本章进一步证明它在所有支撑于填充集的概率测度中具有唯一的最优对数能量。核心是零质量实符号测度的对数能量非正：通过径向平滑除去奇点，再将能量化为势函数的 Dirichlet 能量的负值。这同时确定了填充 Julia 集的对数容量，而不必要求边界是光滑曲线。

## 109.1 对数能量的符号与归一化

对平面紧集 $K$ 支撑的 Borel 概率测度 $\nu$，定义本章使用的能量

$$
\mathcal E(\nu)=\iint\log|z-w|\,d\nu(z)d\nu(w).
$$

由于距离有上界，正部分积分必有限，但负部分积分可能发散，允许能量为 $-\infty$。注意有些教材采用相反的能量核 $\log(1/|z-w|)$，此时优化应取最小值；这里固定使用对数距离，所以取最大值。定义对数容量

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

这里交叉项有限，因为正部分统一有界、每个 $z\in K$ 的内层积分为零，Tonelli 便保证负部分的总积分有限。

## 109.2 零质量能量的平滑

设 $\nu$ 的能量有限，令 $\sigma=\nu-\mu$ 为紧支撑实符号测度，总质量为零。它的能量通过展开定义：

$$
\mathcal E(\sigma)=\mathcal E(\nu)+\mathcal E(\mu)-2
\iint\log|z-w|\,d\nu(z)d\mu(w)=\mathcal E(\nu).
$$

为证明 $\mathcal E(\sigma)\le0$，选一个非负径向平滑函数 $\rho$，支撑于单位圆盘，面积积分为一。令 $\rho_\epsilon(z)=\epsilon^{-2}\rho(z/\epsilon)$，并令 $\sigma_\epsilon=\rho_\epsilon*\sigma$（视为面积密度）。

先证明平滑后的能量趋于原能量。这由三个正测度配对（$\nu,\nu$；$\nu,\mu$；$\mu,\mu$）分别得到。对任意一对，记 $\check\rho_\epsilon(z)=\rho_\epsilon(-z)$，则平滑核是

$$
L_\epsilon(v)=
\int\log|v-u|(\rho_\epsilon*\check\rho_\epsilon)(u)dA(u).
$$

其中卷积密度非负、径向、总质量一且支撑于半径 $2\epsilon$ 的圆盘。由圆周对数平均公式

$$
\frac1{2\pi}\int_0^{2\pi}\log|v-re^{it}|dt
=\log\max(|v|,r)
$$

（只需对除单个半径 $r=|v|$ 之外成立，径向面积积分不受该例外影响），可知 $L_\epsilon(v)\ge\log|v|$，且当 $|v|>2\epsilon$ 时恰等于 $\log|v|$。在 $\nu,\mu$ 的共同紧支撑差集上，$0<\epsilon\le1$ 时 $L_\epsilon$ 还有统一有限上界（由三角不等式和支撑上界）。三个原始配对的对数能量有限，故对数核的绝对值在每个配对测度下可积，且对角线没有正配对质量，否则负部分积分会无限。由支配收敛，逐个配对的平滑能量趋于其原始值；最后线性组合得到

$$
\lim_{\epsilon\downarrow0}\mathcal E(\sigma_\epsilon)=\mathcal E(\sigma).
$$

特别是这里没有对一般符号测度未经绝对可积性检查地交换两个奇异无穷积分。

## 109.3 Dirichlet 能量恒等式与严格性

对平滑紧支撑密度 $\sigma_\epsilon$ 定义

$$
U_\epsilon(z)=\int\log|z-w|\sigma_\epsilon(w)dA(w).
$$

由对数基本解，$\Delta U_\epsilon=2\pi\sigma_\epsilon$；作为对局部可积核与光滑紧支撑函数的卷积，$U_\epsilon$ 光滑。又因为 $\int\sigma_\epsilon=0$，可在积分中减去 $\log|z|$（当 $|z|$ 足够大），利用 $\log|z-w|-\log|z|=O(1/|z|)$ 得 $U_\epsilon(z)=O(1/|z|)$。对导数同样减去 $\nabla\log|z|$，以对数核 Hessian 在远处的 $O(|z|^{-2})$ 估计得到 $\nabla U_\epsilon(z)=O(|z|^{-2})$。

在半径 $R$ 的大圆盘上使用 Green 公式，

$$
\int_{|z|<R} U_\epsilon\Delta U_\epsilon\,dA
=\int_{|z|=R}U_\epsilon\partial_n U_\epsilon\,ds
-\int_{|z|<R}|\nabla U_\epsilon|^2dA.
$$

当 $R\to\infty$，边界项由 $O(R\cdot R^{-1}\cdot R^{-2})=O(R^{-2})$ 控制并消失。梯度平方在无穷远可积，在紧集光滑，故得到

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

（Cauchy–Schwarz）。但 $\sigma_\epsilon$ 作为测度弱分布趋于 $\sigma$，因为平滑后对连续紧支撑函数的测试为原测度对相应近似恒等卷积的测试，一致趋近原函数。因此 $\int\varphi\,d\sigma=0$ 对全部平滑紧支撑函数成立，有限测度唯一性给 $\sigma=0$。于是能量非正且等号只可能对应 $\nu=\mu$。

## 109.4 平衡测度唯一性及容量

上一章说明 $\mathcal E(\mu)=0$；若 $\mathcal E(\nu)=-\infty$，则显然无法达到零；若其有限，由 109.1–109.3 已得 $\mathcal E(\nu)=\mathcal E(\nu-\mu)\le0$，等号仅在 $\nu=\mu$ 时成立。综上，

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

该容量公式在这里是基于连通情形的全局位势证明得到的，未声称本章已经证明全部非连通填充集的情况。

## 109.5 习题

<div data-mb-exercise="ch109-ex01">

用上一章的位势处处等于 Green 函数证明 $\mathcal E(\mu)=0$ 与任意概率 $\nu$ 的交叉能量为零，说明正负积分为什么都有限。

</div>

<div data-mb-exercise="ch109-ex02">

证明径向平滑核 $L_\epsilon(v)\ge\log|v|$ 以及当 $|v|>2\epsilon$ 时的精确等式；由此核查 $\sigma_\epsilon$ 的能量向 $\sigma$ 收敛。

</div>

<div data-mb-exercise="ch109-ex03">

对总质量零的光滑紧支撑实密度证明位势及梯度的远场衰减，并由 Green 公式推导 Dirichlet 能量恒等式。

</div>

<div data-mb-exercise="ch109-ex04">

证明若 $\nu$ 与 $\mu$ 的能量差为零，则 $\nu=\mu$（用平滑梯度的 $L^2$ 范数和测试函数）。由此证明平衡测度的唯一性及首一连通填充 Julia 集的容量。

</div>

<div data-mb-exercise="ch109-ex05">

证明复线性伸缩下对数容量的缩放律，并应用于 $p(z)=2z^3$，直接计算填充 Julia 集的半径和容量。

</div>

[本章习题解答](SOLUTIONS.md#第一百零九章)
