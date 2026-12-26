# 第二章　平均强度和通量还缺哪一项角度信息

一道主要沿法向传播的光束和一团来自各种角度的辐射，即使具有相同的平均强度，也能带来很不一样的穿面通量。区分两者要对方向余弦加权。对输运方程做这样的加权，可以精确导出角矩之间的关系。但是若只留下平均强度和通量，仍会丢掉一部分角度信息。有限板层已经可以用两个实际解演示这种丢失。

## 2.1　从角分辨强度得到净向上通量

沿用[第一章](01_optical_depth_and_finite_slab_transfer.md)的有限板层及固定频率的 $I,S,\mu,\tau$。定义前三个**角矩**

$$
J(\tau)=\frac12\int_{-1}^{1}I(\tau,\mu)\,\mathrm d\mu,\quad
H(\tau)=\frac12\int_{-1}^{1}\mu I(\tau,\mu)\,\mathrm d\mu,\quad
K(\tau)=\frac12\int_{-1}^{1}\mu^2 I(\tau,\mu)\,\mathrm d\mu.
\tag{2.1}
$$

这三个积分都是有界角函数的积分，量纲与比强度相同。由方位对称，立体角积分变为 $2\pi\int_{-1}^1\mathrm d\mu$。穿过水平单位面的**净向上频谱通量**为

$$
F(\tau)=2\pi\int_{-1}^{1}\mu I(\tau,\mu)\,\mathrm d\mu=4\pi H(\tau).
$$

这个量的 SI 单位为 $\mathrm{W\,m^{-2}\,Hz^{-1}}$。$J$ 是平均强度，$H$ 可以为负，因为向下的部分以负号计入。由 $0\le\mu^2\le1$ 有 $0\le K\le J$。再对测度 $I(\tau,\mu)\,\mathrm d\mu/2$ 上的 $1$ 与 $\mu$ 使用 Cauchy–Schwarz 不等式，得 $H^2\le JK$，包括 $J=0$ 时的零强度情形。

**定理 2.1（精确的两个角矩方程）。** 设 $I$ 是第一章的方向解，且 $S$ 各向同性。则在 $0<\tau<\tau_b$，

$$
\frac{\mathrm dH}{\mathrm d\tau}=J-S,\qquad
\frac{\mathrm dK}{\mathrm d\tau}=H .
\tag{2.2}
$$

写回高度坐标，还得到 $-\mathrm dF/\mathrm dz=4\pi\alpha_\nu(J-S)$。

**证明。** 对每个 $\mu\ne0$，第一章的 (1.1) 给出 $\partial_\tau(\mu I)=I-S$。尽管 $\partial_\tau I$ 的公式含 $1/\mu$，这里的加权导数仍有与 $\mu$ 无关的上界，因为 $I,S$ 统一有界。差商可由该上界控制，所以可以先对 $\mu I$ 求导再作角积分。第一式由此成立。第二式对 $\mu^2 I$ 作同样处理，导数为 $\mu(I-S)$，其中源函数的角积分为 $S\int_{-1}^1\mu\,\mathrm d\mu=0$。最后由 $\mathrm d\tau/\mathrm dz=-\alpha_\nu$ 和 $F=4\pi H$ 得高度式。$\square$

在本书的真实吸收模型中，$4\pi\alpha_\nu J$ 是辐射交给物质的频谱功率密度，$4\pi\alpha_\nu S$ 是发射给辐射的量。二者之差为正时，净向上的通量随高度减少。各向同性的是 $S$，方向强度 $I$ 仍可因入射和路径长短而有角度差异。[Rutten，§4.1.1，式 (4.6)–(4.9)](https://www.bartol.udel.edu/~owocki/phys633/RuttenNotes.pdf)

## 2.2　同样的 $J,H$ 可以来自不同的 $K$

**命题 2.2（有限板层没有普适的代数角矩闭合）。** 固定任意板层厚度 $\tau_b=2b>0$ 和常源函数 $S=1$。存在两组有界正入射数据，使对应的精确方向解在 $\tau=b$ 处具有相同的 $J,H$，但 $K$ 不同。

**证明。** 对 $0<\mu\le1$，取 $w(\mu)=e^{-b/\mu}$，并令

$$
a=\frac{\int_0^1\mu^2w(\mu)\,\mathrm d\mu}
        {\int_0^1w(\mu)\,\mathrm d\mu}\in(0,1).
$$

对 $|\varepsilon|\le1/2$，令两个入射面的数据只依赖于入射方向的绝对值，均为 $1+\varepsilon(\mu^2-a)$。由于 $0<a<1$，两组入射数据都为正。第一章的常源解在中点给出

$$
I_\varepsilon(b,\mu)=1+\varepsilon(\mu^2-a)e^{-b/|\mu|}
\qquad(\mu\ne0).
$$

它是 $\mu$ 的偶函数，故 $H=0$。由 $a$ 的定义，有 $\int_0^1(\mu^2-a)w(\mu)\,\mathrm d\mu=0$，故 $J=1$。然而

$$
K=\frac13+\varepsilon\int_0^1(\mu^2-a)^2w(\mu)\,\mathrm d\mu .
$$

这里先将 $\mu^2$ 写成 $(\mu^2-a)+a$，再利用上面的加权平均为零。积分严格为正，因为 $w>0$ 且 $\mu^2-a$ 只在至多一个点取零。取 $\varepsilon=0$ 和 $\varepsilon=1/2$，得到所需的两个解。$\square$

这两个强度都是同一厚度、同一源函数的实际方向解。即使在正、负通量恰好抵消的位置，$K$ 仍能辨别强度在法向附近和掠射方向附近的分配。

## 2.3　选定两个方向后，闭合成为模型的一部分

固定 $0<\mu_\ast\le1$，以 $I_+(\tau),I_-(\tau)$ 分别表示沿 $+\mu_\ast,-\mu_\ast$ 的强度。用等权的两点求积取代角平均，并用 (1.1) 在这两个方向上的方程作为**两流模型**，

$$
\mu_\ast I_+'=I_+-S,\qquad -\mu_\ast I_-'=I_--S .
\tag{2.3}
$$

入射边值为 $I_-(0)$ 和 $I_+(\tau_b)$。若 $S$ 已知，这两个分量确实等于对应方向上的精确解。若接下来用两流角矩反求 $S$，整个离散模型便使用自己的角分布。

定义

$$
J_2=\frac{I_++I_-}{2},\qquad
H_2=\frac{\mu_\ast(I_+-I_-)}{2},\qquad
K_2=\frac{\mu_\ast^2(I_++I_-)}{2} .
$$

因此 $K_2=\mu_\ast^2 J_2$。由 (2.3) 相加、相减，

$$
H_2'=J_2-S,\qquad \mu_\ast^2J_2'=H_2 .
\tag{2.4}
$$

反过来，若 $J_2,H_2$ 满足 (2.4)，令 $I_\pm=J_2\pm H_2/\mu_\ast$，则

$$
\mu_\ast I_+'=\mu_\ast J_2'+H_2'=H_2/\mu_\ast+J_2-S=I_+-S .
$$

同样，$-\mu_\ast I_-'=-\mu_\ast J_2'+H_2'=-H_2/\mu_\ast+J_2-S=I_--S$。所以 (2.3) 和 (2.4) 在这个离散模型内等价。重建的两个方向强度都非负的充要条件是 $J_2\ge |H_2|/\mu_\ast$。

选择 $\mu_\ast=1/\sqrt3$ 时，两点求积对常数、$\mu$、$\mu^2$ 和 $\mu^3$ 都精确。常数与奇次幂由等权及对称性匹配；对 $\mu^2$，两点平均为 $\mu_\ast^2=1/3$，恰等于真实角平均。这给出常见的 $K_2=J_2/3$。命题 2.2 说明同一个代数关系不能由原方向方程普遍推出。

**例 2.1（从边界强度核算净加热）。** 令 $\tau_b=\mu_\ast\ln 2$、$S=2$，取 $I_+(\tau_b)=4$、$I_-(0)=1$。第一章的常源解给 $I_+(0)=3$、$I_-(\tau_b)=3/2$，所以 $H_2(0)=\mu_\ast$、$H_2(\tau_b)=5\mu_\ast/4$。直接从层内解得

$$
J_2-S=e^{-(\tau_b-\tau)/\mu_\ast}-\frac12e^{-\tau/\mu_\ast}.
$$

将其从 $0$ 积到 $\tau_b$，得 $\mu_\ast/4$，恰等于两端的 $H_2$ 之差。此例把源函数作为给定数据。[下一章](03_grey_radiative_equilibrium_in_a_finite_slab.md) 将反过来要求物质的净加热为零，并从入射数据推回源函数和通量。

## 习题

<div data-mb-exercise="strict-angular-moment-cauchy-schwarz">

**2.1　什么时候 $H^2<JK$？** 设 $I(\mu)\ge0$ 有界可测，且 $J>0$。证明在连续角积分的定义下，Cauchy–Schwarz 不等式 $H^2\le JK$ 实际为严格不等式。指出条件 $J>0$ 用在哪里。

</div>

<div data-mb-exercise="legendre-perturbation-angular-moments">

**2.2　一个手算的角分布扰动。** 当 $-1/2\le\varepsilon\le1/2$ 时，取 $I(\mu)=1+\varepsilon(3\mu^2-1)/2$。验证非负性，计算 $J,H,K$。只把它作为给定角分布来计算角矩。

</div>

<div data-mb-exercise="inverse-two-stream-positivity">

**2.3　由两个矩恢复两流。** 取 $\mu_\ast=1/\sqrt3$、$J_2=2$、$H_2=\sqrt3/2$，求 $I_+,I_-,K_2$。若保持 $J_2$ 不变而把 $H_2$ 换成 $2$，还能恢复两个非负强度吗？

</div>

<div data-mb-exercise="two-stream-fourth-moment-quadrature">

**2.4　四次角矩的偏差。** 在连续均匀角平均和 $\pm1/\sqrt3$ 等权求积中，分别计算关于 $\mu^4$ 的平均，并求后者减前者的差。

</div>

<div data-mb-exercise="two-stream-linear-source-balance">

**2.5　为线性源选择入射数据。** 两流模型取 $\mu_\ast=1/2$、$S(\tau)=2+\tau$、厚度 $\tau_b>0$，并规定 $I_-(0)=3/2$、$I_+(\tau_b)=5/2+\tau_b$。求 $I_\pm,J_2,H_2$，核对层内净加热是否为零。

</div>

[查看习题解答](SOLUTIONS.md#第二章)
