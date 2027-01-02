# 第二十二章　Herglotz 表示与奇异内函数

非负调和函数在任意同心圆上的平均保持不变，但其质量可能随半径趋于一而集中于圆周上的小测度集合，因此普通的几乎处处边界值未必反映全部质量。将各同心圆上的径向值表示为圆周测度，可利用测度的弱极限保存总质量。以下建立相应的 Herglotz 表示，并以其奇异测度部分刻画无零内函数。

## 22.1　正调和函数对应唯一的正测度

记 $\mathbb D$ 为单位圆盘，$\mathbb T$ 为单位圆周，$m$ 为归一弧长测度。对 $z\in\mathbb D$、$\zeta\in\mathbb T$ 写
$$
 K(z,\zeta)=\frac{\zeta+z}{\zeta-z},
 \qquad P(z,\zeta)=\Re K(z,\zeta)=\frac{1-|z|^2}{|\zeta-z|^2}.
$$
对有限测度 $\mu$（不一定有密度）用 $P[\mu](z)=\int P(z,\zeta)\,d\mu(\zeta)$ 表示 Poisson 积分。

**定理 22.1（Herglotz 的调和表示）。** 每个非负调和函数 $u$ 在 $\mathbb D$ 上有唯一表示 $u=P[\mu]$，其中 $\mu$ 是 $\mathbb T$ 上有限正测度，且 $\mu(\mathbb T)=u(0)$。

**证明。** 令 $\mu_r=u(r\zeta)\,dm(\zeta)$。调和平均值性质给每个 $\mu_r$ 同一总质量 $u(0)$。取一列 $r_j\uparrow1$；由圆周紧及质量有界，可以抽取弱极限 $\mu$，这里的弱收敛是对所有连续测试函数的积分收敛。具体可先使一份可数稠密的连续测试函数族的积分逐个收敛，再由一致有界的质量延拓到所有连续函数；极限是正线性泛函，Riesz 表示给出所需测度。对固定 $z$，当 $r_j>|z|$ 时，由圆内 Poisson 公式 $u(z)=\int P(z/r_j,\zeta)\,d\mu_{r_j}(\zeta)$。核在圆周上一致趋于 $P(z,\zeta)$，故连同弱收敛得到 $u=P[\mu]$。取 $z=0$ 给质量。

若两个测度表示同一个 $u$，则在任意非零半径的圆周上分别计算 Fourier 系数。Poisson 乘子 $r^{|n|}$ 对任意整数 $n$ 均非零，故两个测度的全部 Fourier 矩相等。三角多项式在连续函数空间中一致稠密，故两测度相等。另一方面，积分 $\int K(z,\zeta)\,d\mu$ 定义全纯函数，因为其积分核与导数在每个紧子盘内均有统一上界。其实部为 $P[\mu]$，且在 $0$ 处的虚部为零；由此得到与该测度对应的规范全纯积分。

## 22.2　径向取极限时究竟剩下什么

**引理 22.2（径向 Poisson 极限）。** 若有限正测度写成 $\mu=g\,m+\sigma$，其中 $\sigma\perp m$，则对 $m$ 几乎处处的 $\zeta$ 有 $\lim_{r\uparrow1}P[\mu](r\zeta)=g(\zeta)$。

**证明。** 以 $\theta$ 为中心、角半径 $t$ 的对称弧记为 $I_\theta(t)$，当 $0<t<\pi$ 时其归一弧长为 $t/\pi$。用实分析中的测度微分定理：对几乎处处的 $\theta$，$\mu(I_\theta(t))/m(I_\theta(t))$ 在 $t\downarrow0$ 时趋于 $g(e^{i\theta})$，该定理把奇异部分的弧平均给为零。固定这样一个 $\theta$，令有符号测度 $\eta=\mu-g(e^{i\theta})m$，则 $\eta(I_\theta(t))=o(t)$。写 $P_r(t)=(1-r^2)/(1-2r\cos t+r^2)$。在 $[0,\pi]$ 上它是递减的，且可表示为
$$
 P_r(v)=P_r(\pi)+\int_v^\pi(-P_r'(t))\,dt,\qquad 0\le v\le\pi .
$$
将此式对 $\eta$ 积分，再按角距离为不超过 $t$ 的集合收集项，得到
$$
 P[\eta](re^{i\theta})
 =P_r(\pi)\eta(\mathbb T)+
    \int_0^\pi(-P'_r(t))\,\eta(I_\theta(t))\,dt .
$$
开、闭弧在 $\theta$ 固定时只会因端点原子而在可数多个半径不同，不改变这个积分。第一项趋于零。给定 $\varepsilon>0$，取 $\delta>0$ 使 $|\eta(I_\theta(t))|\le\varepsilon t$ 在 $0<t<\delta$ 成立。小半径段的绝对值至多为 $\varepsilon\int_0^\delta t(-P'_r(t))dt\le\varepsilon\int_0^\pi P_r(t)dt=\pi\varepsilon$，其中用了分部积分和核的归一。余下部分的绝对值至多为 $|\eta|(\mathbb T)P_r(\delta)$，随 $r\uparrow1$ 趋零。$\varepsilon$ 任意，故 $P[\eta]\to0$。常值密度的 Poisson 积分仍是该常值，把它加回即得结论。

对于有限有符号测度或复测度，可对测度实部和虚部的正、负分量分别应用此引理。因此[第二十章的 $H^2$ 边界值](20_hardy_space_and_l2_boundary_values.md)还具有几乎处处的径向收敛性：由 $f(re^{i\theta})=P[f^*m](re^{i\theta})$ 及 $L^2(m)\subseteq L^1(m)$，径向函数几乎处处趋于 $f^*$。这与前面已证明的 $L^2$ 范数收敛是不同的收敛结论。

## 22.3　奇异测度指数化后成为一个因子

对有限正奇异测度 $\sigma\perp m$，定义
$$
 S_\sigma(z)=\exp\!\left(-\int K(z,\zeta)\,d\sigma(\zeta)\right).
\tag{22.1}
$$
其为无零全纯函数，且 $|S_\sigma|=\exp(-P[\sigma])\le1$；由引理 22.2，其边界模几乎处处为 $1$。有界全纯且边界模几乎处处为一的函数称为**内函数**；其中无零点的内函数称为**奇异内函数**。以下命题给出这一类函数的测度表示。

**命题 22.3（无零的内函数如何分类）。** 任意无零内函数 $I$ 可唯一写成 $cS_\sigma$，其中 $|c|=1$、$\sigma\perp m$ 是有限正测度，并按式（22.1）有 $S_\sigma(0)>0$。

**证明。** 由 $I$ 的 Poisson 边界表示与 $|I^*|=1$，在盘内有 $|I|\le1$。因无零，可以在盘内取全纯对数，$u=-\log|I|$ 是非负调和函数。定理 22.1 给唯一 $\mu$，而引理 22.2 与 $|I^*|=1$ 表明 $\mu$ 的绝对连续密度为零，故 $\mu=\sigma$ 奇异。于是 $I/S_\sigma$ 在盘内模恒等于一，由最大模原理得常数 $c$。测度由 $u$ 唯一决定，常数随之确定。

例如 $\sigma=a\delta_1$ 时，
$S_\sigma(z)=\exp(-a(1+z)/(1-z))$，即第二十一章出现的单原子因子。若 $\sigma$ 为支撑于圆周上零弧长测度的 Cantor 集的非零无原子测度，式（22.1）仍定义非平凡的奇异内因子。因此，奇异内函数的测度表示不仅包含原子测度，也包含连续奇异测度。

可对照 [John B. Garnett 的《Bounded Analytic Functions》第二章](https://link.springer.com/book/10.1007/0-387-49763-3)。

## 习题

<div data-mb-exercise="ch22-ex01">

**练习 22.1。** 给出 $u(z)=3+2\Re z$ 的 Herglotz 测度及其规范全纯积分，验算正性、总质量和第一角向 Fourier 项。

</div>

<div data-mb-exercise="ch22-ex02">

**练习 22.2。** 取 $\sigma=a\delta_1+b\delta_{-1}$，$a,b>0$。计算 $S_\sigma(0)$，再分别求 $(1-r)(-\log|S_\sigma(r)|)$ 和 $(1-r)(-\log|S_\sigma(-r)|)$ 在 $r\uparrow1$ 时的极限。

</div>

<div data-mb-exercise="ch22-ex03">

**练习 22.3。** 令 $\mu=(2+\cos\theta)m+c\delta_1$，$c>0$。求 $P[\mu](re^{i\theta})$ 的径向极限（允许在一点发散），并说明该边界函数与总质量能否分别算出 $c$。

</div>

<div data-mb-exercise="ch22-ex04">

**练习 22.4。** 证明一个无零内函数若有界倒数，则它必为模一常数。用调和平均值和支配收敛直接推导，而不是仅引用上一章结论。

</div>

<div data-mb-exercise="ch22-ex05">

**练习 22.5。** 证明对任何有限正测度与任何 $\zeta_0\in\mathbb T$，$(1-r)P[\mu](r\zeta_0)\to 2\mu(\{\zeta_0\})$。若 $\sigma$ 是无原子、非零的奇异测度，说明该结论为何与 $S_\sigma$ 非常数不矛盾。

</div>

[核对本章题解](SOLUTIONS.md#第二十二章)
