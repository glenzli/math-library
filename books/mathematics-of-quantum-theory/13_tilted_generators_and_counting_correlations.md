# 第十三章　给每次事件设一个计数器，怎样读出均值与方差

上一章让我们把每段记录的时间和标签都写下来。但要知道平均有多少次跳跃、这些跳跃是扎堆还是相互抑制，不必逐条枚举记录。把每次事件在原来的概率上乘一个计数权重，再将全部记录求和，就能得到普通的矩生成函数。真正会影响方差的不只是当下的事件速率，还有一次事件怎样改变之后的状态。本章用两个生成元导数把这两份贡献分开。

## 13.1 给每条记录加权后仍能取矩阵指数

沿用第十二章的 $\mathcal A,\mathcal J_j,\Phi_t=e^{t\mathcal L}$。给标签 $j$ 指定固定非负权 $w_j$，记 $C_t=\sum_{\text{记录中的事件}}w_j$。所有 $w_j=1$ 就是总次数；指定标签给 $1$、其余给零，可只数一种。定义
$$
\mathcal L_s=\mathcal A+\sum_j e^{s w_j}\mathcal J_j,\qquad
M_t(s)=\mathbb E_{\rho_0}e^{s C_t}.
$$
这里 $s$ 是一个计数参数，不是时间。$s=0$ 才是原来的规范化动力学。

**命题 13.1（计数矩生成函数）。** 对实 $s$，
$$
M_t(s)=\operatorname{tr}(e^{t\mathcal L_s}\rho_0).
\tag{13.1}
$$
两个表达都可延拓为关于 $s$ 的整函数；在零点可逐阶求导得到矩。

**证明。** 在（12.2）中，每次出现 $\mathcal J_j$ 时乘上 $e^{s w_j}$。因此一个完整记录恰被乘上 $e^{s C_t}$，而加权后的同一个 Duhamel 展开是 $e^{t\mathcal L_s}\rho_0$。对复 $s$ 在有界集内，设 $|s|\le R_0$、$w_{\max}=\max_j w_j$，则第 $m$ 层的绝对和仍由 $(t\Lambda e^{R_0w_{\max}})^m/m!$ 控制，因此一致绝对收敛。每次求导只多出 $C_t^k\le(mw_{\max})^k$，阶乘界仍可和，允许逐阶求导。取迹就得结论。

对实 $s$ 各支路的权重仍为正，所以这个指数映射完全正。但一般不保迹，迹的改变是统计加权的目的，不应把它误当成另一条物理通道。

## 13.2 单次计数项与两次计数的时间间隔

写
$$
\mathcal B_1=\sum_j w_j\mathcal J_j,\qquad
\mathcal B_2=\sum_j w_j^2\mathcal J_j.
$$
它们分别是 $\mathcal L_s$ 对 $s$ 在零的第一、第二导数。对参数依赖的线性演化求导，或对 Duhamel 公式反复求导，再用 $\Phi_t$ 保迹，得到
$$
\mathbb E_{\rho_0} C_t=\int_0^t\operatorname{tr}(\mathcal B_1\Phi_u\rho_0)\,du .
\tag{13.2}
$$
这里 $\operatorname{tr}(\mathcal B_1\rho)$ 是该态的加权瞬时速率，与第十二章的等待条件速率相符。

**定理 13.2（稳态计数的方差）。** 设 $\rho_*$ 为归一化的不变态，从它出发。记
$$
b=\operatorname{tr}(\mathcal B_1\rho_*),\qquad
b_2=\operatorname{tr}(\mathcal B_2\rho_*),\qquad
c(u)=\operatorname{tr}\big(\mathcal B_1\Phi_u(\mathcal B_1\rho_*)\big).
$$
则
$$
\mathbb E_{\rho_*}C_t=bt,\qquad
\operatorname{Var}_{\rho_*}(C_t)=b_2t+2\int_0^t (t-u)\big(c(u)-b^2\big)du .
\tag{13.3}
$$
若半群指数混合，即对所有矩阵 $X$ 有
$\|\Phi_u X-\operatorname{tr}(X)\rho_*\|_1\le K_0 e^{-\gamma u}\|X\|_1$，其中 $K_0,\gamma>0$，则
$$
\lim_{t\to\infty}\frac{\operatorname{Var}_{\rho_*}(C_t)}{t}
=b_2+2\int_0^\infty(c(u)-b^2)du .
\tag{13.4}
$$

**证明。** 令 $X_s(t)=e^{t\mathcal L_s}\rho_0$。参数导数 $Y=\partial_s X_s|_0$ 满足 $Y'=\mathcal L Y+\mathcal B_1\Phi_t\rho_0$、$Y(0)=0$。用常数变易并取迹，得到（13.2）。二阶导数满足 $Z'=\mathcal LZ+2\mathcal B_1Y+\mathcal B_2\Phi_t\rho_0$、$Z(0)=0$。再用常数变易展开 $Y$，给
$$
M_t''(0)
 =\int_0^t\operatorname{tr}(\mathcal B_2\Phi_v\rho_0)\,dv
 +2\int_{0<r<v<t}\operatorname{tr}(\mathcal B_1\Phi_{v-r}\mathcal B_1\Phi_r\rho_0)\,dr\,dv .
$$
在稳态，第一项是 $b_2t$，第二项按时间差 $u=v-r$ 归集为 $2\int_0^t(t-u)c(u)du$。再减去均值平方 $(bt)^2=2\int_0^t(t-u)b^2du$，得到（13.3）。在指数混合条件下，将其施于 $X=\mathcal B_1\rho_*$ 可见 $c(u)-b^2=O(e^{-\gamma u})$，所以（13.3）除以 $t$，以指数上界作支配并取极限，得到（13.4）。

这里 $b_2t$ 是二阶导数两次落在同一个事件权重上给出的项；积分则来自两个不同的事件。$c(u)$ 里第一个事件留下的是 $\mathcal B_1\rho_*$，而不是把稳态保持不变之后再数一次。因此 $c(u)-b^2$ 未必非负，长期方差也不必等于均值。式（13.4）是二阶矩结论，不等于中心极限定理。

## 13.3 一个可算的两态例子

**例题 13.3（同时数上下两类跳跃）。** 取第十一章的双向两态链，$0\to1$ 速率为 $\beta>0$，$1\to0$ 速率为 $\alpha>0$，两类都计权一。对角稳态为 $\pi=(\alpha,\beta)/(\alpha+\beta)$。写 $r=\alpha+\beta$，则 $b=b_2=2\alpha\beta/r$。一次带权跳跃后的未归一化占据 $\mathcal B_1\pi$ 为 $(\alpha\beta/r,\alpha\beta/r)$，不一定与 $\pi$ 同比例。两态链在零总和向量上乘 $e^{-ru}$，因此
$$
c(u)-b^2=(\alpha\beta-b^2)e^{-ru}
=\frac{\alpha\beta(\alpha-\beta)^2}{r^2}e^{-ru}.
$$
这里 $c(0)=\alpha\beta$ 可由对刚发生事件的两个目标状态再乘各自逃逸率直接读出。代入（13.4），单位时间长期方差为 $b+2\alpha\beta(\alpha-\beta)^2/r^3$。上下速率不等时，该方差大于均值率；若只数一个方向，情况可以反过来（见练习）。

以计数参数对有限维生成元加权的思路，可对照 [Garrahan 与 Lesanovsky 的原文](https://doi.org/10.1103/PhysRevLett.104.160601)。这里只讨论指定的记录分解、有限时间矩及在给定混合条件下的二阶长期极限。

## 习题

[查看本章题解](SOLUTIONS.md#第十三章)

<div data-mb-exercise="ch13-ex01">

**13.1** 对 $J=\sqrt\gamma\,U$、$U$ 酉，仅数这个标签。直接用（13.1）求 $M_t(s)$（不要求 $U$ 与 $H$ 交换），求均值和方差。

</div>

<div data-mb-exercise="ch13-ex02">

**13.2** 在例题 13.3 中，只给向下的 $1\to0$ 跳跃权一。求 $c(u)-b^2$ 和单位时间长期方差，比较方差率和均值率。

</div>

<div data-mb-exercise="ch13-ex03">

**13.3** 对从激发态出发的单向弛豫，$H=0$、$J=\sqrt\gamma|0\rangle\langle1|$，通过带参数的两条占据方程求 $M_t(s)$，并辨认分布。

</div>

<div data-mb-exercise="ch13-ex04">

**13.4** 对任意原 Lindblad 表示加入 $J_{\rm extra}=\sqrt\kappa I$、$\kappa>0$，并给它计权一。证明原主方程不变，却使计数的矩生成函数多一个 Poisson 因子。旧记录分布和新记录分布还能用同一个均值表示吗？

</div>

<div data-mb-exercise="ch13-ex05">

**13.5** 定义 $R=\sum_j w_jJ_j^\dagger J_j$，写出用 $R$ 表示 $c(u)$ 的式子。以练习 13.2 的单向计数为例，在 $u=0$ 比较 $c(0)$ 与 $\operatorname{tr}(\rho_* R^2)$，说明为何不能用普通算符期望替掉事件后更新。

</div>
