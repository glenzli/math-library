# 第一百五十九章　连续 Toeplitz 符号、本质谱与边界

前一章证明坐标反全纯 Hankel 算子紧，并精确得到其奇异值。这一事实结合连续符号的一致多项式逼近，可以推广为所有连续符号的 Hankel 紧性。随之产生的一个重要结果是：在加权球 Bergman 空间中，连续 Toeplitz 符号的乘法偏差是紧算子，算子的本质谱完全由符号在球面上的取值决定。

## 159.1　Hankel 分解与 Toeplitz 乘法偏差

沿用第 158 章记号，$\mathcal H=A^2_\alpha(\mathbb B^n)$，$P$ 为 $L^2(dV_\alpha)$ 到 $\mathcal H$ 的正交投影。对任意有界符号 $f,g$，插入 $P+(I-P)=I$ 可得
$$
\begin{aligned}
  H_{fg}&=(I-P)M_f M_g|_\mathcal H\\
        &=H_f T_g+(I-P)M_f H_g,\\
 T_f T_g-T_{fg}&=-P M_f(I-P)M_g|_\mathcal H
                                             =-H_{\bar f}^*H_g .
\end{aligned}
\tag{159.1}
$$
最后一个等号来自 $H_{\bar f}$ 的伴随在 $\mathcal H^\perp$ 上为 $PM_f|_{\mathcal H^\perp}$，可直接通过内积验证。注意乘法偏差并非普通 Toeplitz 算子自身的误差项，而是两个符号产生的 Hankel 算子之复合。

对球面闭包上的连续符号，定义
$$
                    \mathcal A=\{f\in C(\overline{\mathbb B^n}):
                                                      H_f\text{ 紧}\}.
$$
由 $H_f$ 对符号线性及 $\|H_f\|\le\|f\|_\infty$，它是复线性子空间且在一致范数下闭（紧算子的算子范数极限仍紧）。(159.1) 的第一式表示若 $f,g\in\mathcal A$，则 $fg\in\mathcal A$，因为每一项均为有界算子与紧算子的复合。常数和全纯坐标符号 $z_j$ 的 Hankel 算子为零；反全纯坐标符号 $\bar z_j$ 的紧性由 (158.6) 已证明。因此 $\mathcal A$ 包含所有 $z_j,\bar z_j$ 的复多项式。Stone–Weierstrass 定理说明这些多项式在球面闭包的全部连续函数上稠密：它们构成含常数、共轭封闭且分离点的复代数。于是
$$
                        f\in C(\overline{\mathbb B^n})\ \Longrightarrow\
                                                           H_f\text{ 紧}.
\tag{159.2}
$$
从而对于两个这样的符号，由 (159.1)，$T_fT_g-T_{fg}$ 紧；且 $T_f^*=T_{\bar f}$、$T_1=I$。模掉紧算子后，Toeplitz 符号的乘法、共轭和单位都与普通函数代数相容。

## 159.2　连续符号的紧性恰由边界零值决定

先设 $f\in C(\overline{\mathbb B^n})$，且 $f|_{\partial\mathbb B^n}=0$。取连续实径向截断 $\chi_R$，当 $|z|\le R$ 时为 $1$，在稍大而仍严格小于 $1$ 的半径外为零，其中 $R\uparrow1$。由于边界零值及连续性，$\|f-\chi_R f\|_\infty\to0$。另一方面 $\chi_R f$ 支撑紧内部，取一个有限正测度 $\mu$ 为其支撑内的 $dV_\alpha$ 限制。第 155 章给 $\mathcal H\to L^2(\mu)$ 的嵌入紧，因此 $f_0=\chi_R f$ 所给的乘法算子 $\mathcal H\to L^2(dV_\alpha)$ 紧（先限制到支撑，再乘有界函数并延拓为零），施投影仍紧，所以 $T_{f_0}$ 紧。由 $\|T_f-T_{f_0}\|\le\|f-f_0\|_\infty$，得到 $T_f$ 紧。

反向需要一个边界浓缩结论。设 $a\to\zeta\in\partial\mathbb B^n$，记概率测度
$$
                            d\nu_a(z)=|k_a(z)|^2dV_\alpha(z)
$$
（按归一化核的范数确为概率）。对任意 $\epsilon>0$，闭球中集合 $|z-\zeta|\ge\epsilon$ 为紧集，且 $\min|1-\langle z,\zeta\rangle|$ 严格大于零：若该表达式为零，Cauchy–Schwarz 等号和内积值 $1$ 迫使 $z=\zeta$。由一致连续性，$a$ 充分接近 $\zeta$ 时 $|1-\langle z,a\rangle|$ 在该集合亦有统一正下界。利用 (154.3) 的分子 $\delta(a)^p\to0$，以及加权总体积有限，得到
$$
                              \nu_a(\{|z-\zeta|\ge\epsilon\})\to0 .
$$
因此对任意连续 $f$，有
$$
                \langle T_f k_a,k_a\rangle=\int f\,d\nu_a\longrightarrow f(\zeta),
                         \qquad
                      \|(f-f(\zeta))k_a\|_{L^2(dV_\alpha)}\longrightarrow0.
\tag{159.3}
$$
第二式使用连续函数 $|f-f(\zeta)|^2$，两式的极限均可把积分分为 $\zeta$ 附近和之外：附近的函数值趋于所需局部值，之外的测度质量趋零。

第 155 章已证 $k_a\rightharpoonup0$ 于 $|a|\to1$。若 $T_f$ 紧，沿任意这样的边界路径 $\|T_fk_a\|\to0$，故 (159.3) 第一式迫使 $f(\zeta)=0$。结合前面的充分性，得到
$$
                   T_f\text{ 紧}\quad\Longleftrightarrow\quad
                       f|_{\partial\mathbb B^n}=0
                   \qquad(f\in C(\overline{\mathbb B^n})).
\tag{159.4}
$$
这里符号不必非负；它不同于只适用于正测度的前章 Carleson 判据。

## 159.3　本质范数的边界公式

对有界算子 $A$，其本质范数定义为
$$
                             \|A\|_{\mathrm e}
                                 =\inf_{C\text{ 紧}}\|A-C\|.
$$
对于连续 Toeplitz 符号，有
$$
                       \boxed{\|T_f\|_{\mathrm e}=
                                      \max_{|\zeta|=1}|f(\zeta)|.}
\tag{159.5}
$$
下界：给任意紧算子 $C$ 和任意边界点 $\zeta$，沿 $a\to\zeta$，归一化核有范数 $1$、弱趋零，所以 $\langle Ck_a,k_a\rangle\to0$。结合 (159.3) 有 $\|T_f-C\|\ge|f(\zeta)|$，再对边界点取最大及紧算子取下确界。

上界：给任意 $\epsilon>0$，由连续性存在 $R<1$，使当 $|z|\ge R$ 时 $|f(z)|\le\max_{\partial\mathbb B^n}|f|+\epsilon$。取上节的截断 $\chi_R$，$T_{\chi_R f}$ 紧，且 $\|(1-\chi_R)f\|_\infty\le\max_{\partial\mathbb B^n}|f|+\epsilon$（选择截断值在 $[0,1]$ 之间）。故 $\|T_f\|_{\mathrm e}\le\|T_f-T_{\chi_Rf}\|\le\max_{\partial\mathbb B^n}|f|+\epsilon$，令 $\epsilon\downarrow0$ 得结论。

式 (159.5) 还说明模紧算子后的 Toeplitz 类可精确由边界符号辨别：两个连续符号的 Toeplitz 算子相差紧算子，当且仅当二者在球面上相同。乘法与伴随的相容性来自上一节。

## 159.4　本质谱等于球面像

有界算子 $A$ 的本质谱 $\sigma_{\mathrm e}(A)$ 定义为使 $A-\lambda I$ 不是 Fredholm 算子的所有复数 $\lambda$。本节使用 Atkinson 定理作为标准算子理论输入：Fredholm 等价于存在有界左右参数逆（乘积分别与单位相差紧算子）；并且 Fredholm 算子在其有限维核的正交补上有一个正的范数下界。后者也可由闭值域上有界逆定理得到。

**定理 159.1。** 若 $f$ 连续于球的闭包，则 $\sigma_{\mathrm e}(T_f)=f(\partial\mathbb B^n)$。

**证明。** 若 $\lambda\notin f(\partial\mathbb B^n)$，则 $f-\lambda$ 在某个靠近边界的闭环带上无零，且其模有正下界。取连续径向截断 $\eta$，在该环带靠近边界部分恒为 $1$，在更内部恒为零，并令过渡范围仍处于无零区域。定义连续符号 $g=\eta/(f-\lambda)$ 于无零区域，在其余区域取零。则 $(f-\lambda)g-1$ 在边界为零，故 $T_{(f-\lambda)g}-I$ 紧。又 (159.1) 保证连续符号的 Toeplitz 乘法偏差紧，所以 $(T_f-\lambda I)T_g-I$ 与 $T_g(T_f-\lambda I)-I$ 均紧。由 Atkinson 定理，$T_f-\lambda I$ Fredholm，此 $\lambda$ 不属于本质谱。

若 $\lambda=f(\zeta)$ 对某边界点 $\zeta$ 成立，取序列 $a_j\to\zeta$。由投影的范数至多 $1$ 及 (159.3)，
$$
                      \|(T_f-\lambda I)k_{a_j}\|
                        =\|P((f-\lambda)k_{a_j})\|
                          \le\|(f-\lambda)k_{a_j}\|_{L^2}\to0 .
$$
这些向量范数均为 $1$、弱趋零。若 $T_f-\lambda I$ Fredholm，其核为有限维，故 $k_{a_j}$ 在核中的正交投影范数趋零；核正交补上的范数下界则迫使其像范数保持正下界，矛盾。所以非 Fredholm，$\lambda$ 属于本质谱。证毕。

这一结果适用于复值符号；例如 $f(z)=z_1$ 的本质谱在 $n=1$ 时为单位圆周，而在 $n\ge2$ 时为闭单位圆盘，因为 $\{z_1:|z|=1\}=\{|t|\le1\}$。这也说明本质谱不是简单由符号是否全纯或其值域在内部的行为决定，而由边界映射本身决定。

## 习题

<div data-mb-exercise="ch159-ex01">

**练习 159.1。** 直接展开 $P+(I-P)$ 证明 (159.1) 的两个公式，特别核对 $T_fT_g-T_{fg}$ 中 Hankel 项的负号。

</div>

<div data-mb-exercise="ch159-ex02">

**练习 159.2。** 只使用 (159.1) 与坐标 Hankel 紧性，证明任何 $z_j,\bar z_j$ 的有限多项式符号的 Hankel 算子紧，再指出由多项式推广到连续符号采用的定理。

</div>

<div data-mb-exercise="ch159-ex03">

**练习 159.3。** 对 $f(z)=1-|z|^2$，证明 $T_f$ 紧但一般非零，并独立利用第 157 章的径向谱计算其在总次数 $k$ 上的非零特征值。

</div>

<div data-mb-exercise="ch159-ex04">

**练习 159.4。** 设 $f(z)=|z_1|^2$ 在 $\mathbb B^n$ 上。分别对 $n=1$ 与 $n\ge2$ 计算 $\|T_f\|_{\mathrm e}$ 和 $\sigma_{\mathrm e}(T_f)$。

</div>

<div data-mb-exercise="ch159-ex05">

**练习 159.5。** 假设两个连续符号 $f,g$ 在球面上的乘积恒等于 $1$，证明 $T_g$ 是 $T_f$ 的模紧算子参数逆。说明为什么这不一定推出 $T_f$ 在 Hilbert 空间上真正可逆。

</div>

[本章习题解答](SOLUTIONS.md#第一百五十九章)
