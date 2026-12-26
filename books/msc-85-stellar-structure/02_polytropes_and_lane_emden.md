# 第二章　给压力一条幂律，星体的形状如何出现

均匀球的压力可以随着深度增加，密度却处处一样。如果物质能被压缩，压力的变化也会改变密度。考虑一条最简单的非线性规则，令压力与密度的一个幂成正比。中心密度变了以后，星体究竟换了一种形状，还是只换了一把长度尺？把压力梯度改写成比焓的梯度，就能把这两个问题分开。

## 2.1　用比焓把密度从压力梯度中移走

沿用[第一章](01_spherical_mass_and_hydrostatic_equilibrium.md)的牛顿球对称静力模型，取零外压。给定实数 $n>0$ 和常数 $K>0$，**多方状态方程**是

$$
P=K\rho^{1+1/n}\qquad(\rho\ge0).
$$

$n$ 称为多方指数。$K$ 的 SI 单位为 $\mathrm{Pa}\,(\mathrm{kg\,m^{-3}})^{-(1+1/n)}$。因为 $dP/\rho=(n+1)K\rho^{1/n-1}\,\mathrm d\rho/n$ 且 $1/n-1>-1$，从零密度积分有有限值。定义比焓 $h$ 并取 $h(0)=0$，

$$
h(\rho)=(n+1)K\rho^{1/n}.
$$

在星体内部密度和压力为正。由压力的可微性以及幂律可逆，密度关于 $r$ 可微。将 $h(\rho(r))$ 简记为 $h(r)$，链式法则给 $h'(r)=P'(r)/\rho(r)=-Gm(r)/r^2$。再用质量方程，就得到

$$
(r^2 h'(r))'=-4\pi G r^2\rho(r).
$$

中心比焓为 $h_{\mathrm c}=(n+1)K\rho_{\mathrm c}^{1/n}$，量纲是单位质量的能量。以

$$
\alpha^2=\frac{h_{\mathrm c}}{4\pi G\rho_{\mathrm c}}
=\frac{(n+1)K}{4\pi G}\rho_{\mathrm c}^{1/n-1},\qquad
\xi=\frac r\alpha,\qquad
\theta(\xi)=\frac{h(r)}{h_{\mathrm c}}
\tag{2.1}
$$

定义长度 $\alpha>0$ 以及无量纲的 $\xi,\theta$。于是 $\rho(r)=\rho_{\mathrm c}\theta(\xi)^n$ 和 $P(r)=K\rho_{\mathrm c}^{1+1/n}\theta(\xi)^{n+1}$。消去公共因子，得到 **Lane–Emden 方程**及中心条件

$$
(\xi^2\theta'(\xi))'=-\xi^2\theta(\xi)^n,\qquad
\theta(0)=1,\qquad\theta'(0)=0.
\tag{2.2}
$$

此处撇号表示对 $\xi$ 求导，微分方程只写在 $\xi>0$。中心条件来自 $h(0)=h_{\mathrm c}$ 以及 $h'(r)=-g(r)=O(r)$。实数幂 $\theta^n$ 在 $\theta\ge0$ 上取非负实值；物理剖面使用从中心出发且保持 $\theta>0$ 的区间。不同的 $K,\rho_{\mathrm c}$ 进入长度和单位，方程本身只含 $n$。[普林斯顿 AST 403 讲义《Polytropes》，式 (poly.3)–(poly.7)](https://www.astro.princeton.edu/~gk/A403/polytrop.pdf)

## 2.2　中心用积分写，星面由第一个零点决定

直接把 (2.2) 除以 $\xi^2$ 会遇到含 $2/\xi$ 的项。用中心条件先积分，再求 $\theta$，可把两个步骤都写成有界的运算。

**命题 2.1（正的中心解局部存在且唯一）。** 对每个 $n>0$，(2.2) 在某个 $[0,b]$，$b>0$，上有一个持续为正的解 $\theta\in C^1([0,b])\cap C^2((0,b))$。任意两个满足中心条件的正解在足够短的公共中心区间相等。对任何这样的正解，成立

$$
\theta'(\xi)=-\frac{1}{\xi^2}\int_0^\xi t^2\theta(t)^n\,\mathrm dt,\qquad
\theta(\xi)=1-\int_0^\xi \frac{1}{s^2}\int_0^s
t^2\theta(t)^n\,\mathrm dt\,\mathrm ds .
\tag{2.3}
$$

其中外层被积函数在 $s=0$ 按连续延拓取零。于是 $\theta$ 在其正区间严格下降，且 $\theta(\xi)=1-\xi^2/6+o(\xi^2)$。

**证明。** 对 (2.2) 从中心积分时，$\xi^2\theta'(\xi)$ 的中心值为零，得到 (2.3)。记 $\mathcal T$ 为 (2.3) 第二个式子的右侧对连续函数的作用。在 $[1/2,3/2]$ 上，$u\mapsto u^n$ 的值有上界 $B=(3/2)^n$，导数的绝对值有有限上界 $L=\max_{1/2\le u\le3/2}n u^{n-1}$。若 $f,g$ 都在 $[0,b]$ 上取值于 $[1/2,3/2]$，则

$$
\|\mathcal T f-1\|_\infty\le \frac{Bb^2}{6},\qquad
\|\mathcal T f-\mathcal T g\|_\infty
\le\frac{Lb^2}{6}\|f-g\|_\infty .
$$

系数 $b^2/6$ 来自 $\int_0^b s^{-2}\int_0^s t^2\,\mathrm dt\,\mathrm ds$。选 $b$ 使第一上界不超过 $1/2$，且 $q=Lb^2/6<1$。从 $f_0=1$ 迭代 $f_{j+1}=\mathcal T f_j$，所有迭代仍取值于 $[1/2,3/2]$，相邻差的上界按 $q^j$ 衰减。因此迭代一致收敛于一个连续函数 $\theta$，上面的距离估计保证 $\mathcal T\theta=\theta$。两个不动点的距离最多是其自身的 $q$ 倍，故相等。任意正的中心解都因连续性在足够短的区间取值于这同一范围，可以在那里应用同一估计。

由积分式求导，$\theta'(\xi)$ 连续，且 $\theta'(0)=0$，因为其内部积分为 $O(\xi^3)$。再在 $\xi>0$ 求导得到 (2.2)。当 $\xi>0$ 且解持续为正，(2.3) 的内积分严格为正。最后，$\theta(t)^n=1+o(1)$，将余项用 $[0,\xi]$ 上的上确界控制后积分两次，就给出 $1-\xi^2/6+o(\xi^2)$。$\square$

**命题 2.2（由有限首零点重建星体）。** 设 $\theta$ 是 (2.2) 的中心正解，连续延拓到其有限首零点 $\xi_1>0$。给定 $K,\rho_{\mathrm c}>0$，用 (2.1) 恢复密度和压力，可在 $0\le r\le R=\alpha\xi_1$ 得到一颗满足第一章方程的有限半径星体。设

$$
\omega_1=\int_0^{\xi_1} t^2\theta(t)^n\,\mathrm dt .
$$

则 $\omega_1=-\xi_1^2\theta'(\xi_1)>0$，其中导数取左值。星体总质量和密度比为

$$
M=4\pi\rho_{\mathrm c}\alpha^3\omega_1,\qquad
\frac{\rho_{\mathrm c}}{\bar\rho}=\frac{\xi_1^3}{3\omega_1},\qquad
\bar\rho=\frac{3M}{4\pi R^3}.
\tag{2.4}
$$

**证明。** 重建后的 $\rho$ 连续，内部为正，星面密度和压力都为零。由体积积分，

$$
m(\alpha\xi)=4\pi\rho_{\mathrm c}\alpha^3\int_0^\xi t^2\theta(t)^n\,\mathrm dt
=-4\pi\rho_{\mathrm c}\alpha^3\xi^2\theta'(\xi)\qquad(0<\xi<\xi_1).
$$

右侧的积分形式在 $\xi_1$ 有有限正值，所以 $\theta'$ 有有限负极限。利用中值定理得到延拓函数在 $\xi_1$ 的左导数为该极限。令 $h(r)=h_{\mathrm c}\theta(r/\alpha)$，代入 (2.1) 和质量公式得到 $h'(r)=-Gm(r)/r^2$。由于所重建的 $P$ 与 $h$ 满足 $P'(r)=\rho(r)h'(r)$，这正是静力方程。$\theta'$ 在两个端点均有有限的单侧值，故 $P$ 也有连续的单侧导数。最后在 $\xi=\xi_1$ 取值并除以球体积，得 (2.4)。$\square$

固定同一条有有限首零点的无量纲剖面，也固定 $K$。由 (2.1) 和 (2.4) 可直接读出中心密度的缩放

$$
R\propto \rho_{\mathrm c}^{(1-n)/(2n)},\qquad
M\propto \rho_{\mathrm c}^{(3-n)/(2n)} .
\tag{2.5}
$$

比例常数与中心密度无关。由此，当 $n\ne3$ 时，$R\propto M^{(1-n)/(3-n)}$。若剖面的指数为 $n=3$，该缩放下 $M$ 恒定而 $R$ 随 $\rho_{\mathrm c}^{-1/3}$ 变化。

## 2.3　两个可以手算的星体

**常密度模型，对应 $n=0$ 的 Lane–Emden 写法。** 这一情形直接取 $\rho=\rho_{\mathrm c}$，因为多方状态方程的指数 $1+1/n$ 只在 $n>0$ 定义。取 $\theta=P/P_{\mathrm c}$、$\alpha^2=P_{\mathrm c}/(4\pi G\rho_{\mathrm c}^2)$，将第一章的静力方程写成 $(\xi^2\theta')'=-\xi^2$。从中心积分两次可得

$$
\theta(\xi)=1-\frac{\xi^2}{6},\qquad
\xi_1=\sqrt{6},\qquad
R=\sqrt{6}\,\alpha .
$$

代回得到 $P_{\mathrm c}=2\pi G\rho_{\mathrm c}^2 R^2/3$，与均匀球解一致。它在表面压力消失、密度保留其内部迹 $\rho_{\mathrm c}$，所以此处把方程右端直接写成 $-\xi^2$。

**$n=1$ 的多方星。** 在 $\xi>0$ 令 $u(\xi)=\xi\theta(\xi)$，有 $(\xi^2\theta')'=\xi u''(\xi)$，所以 $u''=-u$。中心条件给 $u(0)=0$、$u'(0)=1$。与 $\sin\xi$ 作差得 $v''=-v$，则 $(v^2+v'^2)'=0$，其中心值为零，所以 $u=\sin\xi$。因此

$$
\theta(\xi)=\frac{\sin\xi}{\xi},\qquad
\xi_1=\pi,\qquad
-\xi^2\theta'(\xi)=\sin\xi-\xi\cos\xi .
$$

在中心按极限取 $\theta(0)=1$。由 $\omega_1=\pi$，读出 $\alpha^2=K/(2\pi G)$、$M=4\pi^2\rho_{\mathrm c}\alpha^3$、$\rho_{\mathrm c}/\bar\rho=\pi^2/3$。例如，在一半物理半径处 $\xi=\pi/2$，所包的质量是总质量的 $1/\pi$。均匀球在同一相对半径只包住总质量的 $1/8$。

## 2.4　质量可以有限，星面却不出现

取 $n=5$，函数

$$
\theta(\xi)=(1+\xi^2/3)^{-1/2}\qquad(\xi\ge0)
$$

满足中心条件。写 $D=1+\xi^2/3$，则 $\xi^2\theta'=-\xi^3D^{-3/2}/3$，再求导为 $-\xi^2D^{-3/2}+\xi^4D^{-5/2}/3=-\xi^2D^{-5/2}$。因此它满足 (2.2)。此解每个有限半径上都为正，密度和压力只在无穷远趋于零。另一方面，$-\xi^2\theta'\to\sqrt{3}$，所以累积质量有有限极限 $4\pi\sqrt{3}\rho_{\mathrm c}\alpha^3$。这给出反例，说明中心正则且质量有限仍不足以保证出现有限首零点。

有了有限星面的剖面，可以把每一层上的平衡式加权积分，检验整个星体的压强与引力能是否相配。[第三章](03_virial_identity_and_homologous_variations.md) 会用这条关系比较整个星体放大或缩小时的能量。

## 习题

<div data-mb-exercise="polytropic-center-fourth-order">

**2.1　中心解的四阶系数。** 对 $n>0$，从 (2.3) 和 $\theta(\xi)=1-\xi^2/6+o(\xi^2)$ 出发，求 $\theta$ 的四阶项。

</div>

<div data-mb-exercise="index-one-recover-parameters">

**2.2　给定质量和半径的 $n=1$ 星。** 已知 $M,R>0$，求 $n=1$ 星的 $K,\rho_{\mathrm c},P_{\mathrm c}$，并把中心压力与同样 $M,R$ 的零外压均匀球比较。

</div>

<div data-mb-exercise="index-five-mass-fraction">

**2.3　无有限星面的星体，多少质量在内层？** 求 $n=5$ 剖面位于 $r=\sqrt{3}\,\alpha$ 以内的质量占总质量的比例。再求密度在 $\xi\to\infty$ 时的首项。

</div>

<div data-mb-exercise="polytrope-density-rescaling">

**2.4　中心密度增至八倍。** 对一条有有限首零点的多方剖面固定 $K,n$，把中心密度增至原来的八倍。分别在 $n=1,\,3/2,\,3$ 时求新旧半径比和质量比。答案只需使用给定剖面的缩放关系。

</div>

<div data-mb-exercise="polytropic-surface-leading-order">

**2.5　有限星面附近的幂次。** 在命题 2.2 的假设下，写出 $\rho(r)$ 和 $P(r)$ 当 $r\uparrow R$ 时的首项，系数用 $\xi_1,\omega_1,\rho_{\mathrm c},K,\alpha$ 表示。

</div>

[查看习题解答](SOLUTIONS.md#第二章)
