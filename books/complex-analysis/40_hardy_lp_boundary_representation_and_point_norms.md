# 第四十章　圆周的平均不必平方，边界仍能把圆盘重建出来

在平方可积的情形里，圆周上的 Fourier 系数能按 Parseval 恒等式逐个核算。换成一般的 $p$ 次平均以后，这条捷径不再可用，但同一个问题仍然可以问：如果一个全纯函数在越来越靠外的圆周上，$p$ 次平均始终受控，是否真有一份圆周函数接住它？在 $1<p<\infty$ 时，先用对偶性抽出一个弱极限，就能从有限频率认出这份边界数据，再用 Poisson 核把弱的读数升级为强的径向收敛。

## 40.1 从径向样本识别非负频率边界

记 $dm(e^{it})=dt/(2\pi)$，$f_r(\zeta)=f(r\zeta)$。对 $1<p<\infty$，定义
$$
 H^p(\mathbb D)=\{f\text{ 全纯}:\|f\|_{H^p}:=\sup_{0<r<1}\|f_r\|_{L^p(m)}<\infty\}.
$$
[第二十章](20_hardy_space_and_l2_boundary_values.md)的 $H^2$ 是这个定义的一个情形。对 $g\in L^p(m)$，设 $\widehat g(k)=\int_{\mathbb T}g(\zeta)\overline\zeta^{\,k}\,dm(\zeta)$，并令 $L^p_+=\{g:\widehat g(k)=0,\ k<0\}$。Poisson 核用归一化
$$
 P_r(e^{it})=\frac{1-r^2}{|1-re^{it}|^2}
      =\sum_{k\in\mathbb Z}r^{|k|}e^{ikt},
 \qquad \int_{\mathbb T}P_r\,dm=1.
 \tag{40.1}
$$

**定理 40.1（一般内部指数的边界表示）。** 对 $1<p<\infty$，每个 $f\in H^p$ 对应唯一 $g\in L^p_+$，使
$$
 f_r=P_r*g,\qquad
 f(z)=\int_{\mathbb T}\frac{g(\zeta)}{1-z\overline\zeta}\,dm(\zeta),
 \qquad
 f_r\longrightarrow g\ \text{于 } L^p(m).
 \tag{40.2}
$$
此对应为等距双射，即 $\|f\|_{H^p}=\|g\|_p$。

**证明。** 取 $r_j\uparrow1$，$\{f_{r_j}\}$ 有统一 $L^p$ 界。为写清此处的紧性，只对 $L^{p'}(m)$（$p'=p/(p-1)$）中的一份可数稠密测试表择子列，使所有 $\int f_{r_j}\overline h\,dm$ 同时收敛。用统一 Hölder 界可将收敛传至所有测试函数，并得到范数至多 $\|f\|_{H^p}$ 的共轭线性泛函；由 $L^{p'}$ 对偶，它由某个 $g\in L^p$ 表示。写 $f(z)=\sum_{k\ge0}a_k z^k$。用单个 Fourier 字符测试，在每个 $r_j<1$ 上可逐项积分，所以 $\widehat g(k)=a_k$ 只在 $k\ge0$ 时出现，负频均为零。固定 $r<1$，(40.1) 绝对收敛，可与 $g$ 的积分换序，所以 $P_r*g$ 恰给同一条 Taylor 级数。Cauchy 核的表达式也由几何级数立即得到。

$P_r$ 非负、积分为一，故卷积在 $L^p$ 收缩。它在 $r\uparrow1$ 时把全部质量集中于单位附近：任意固定弧外的核积分趋于零。这个性质先给连续函数的一致逼近，再由连续函数的 $L^p$ 稠密性和收缩性给 $P_r*g\to g$ 于 $L^p$。从而有范数等式及表示唯一性。反过来从任意 $g\in L^p_+$ 出发，(40.2) 的 Cauchy 积分在盘内全纯（幂级数内紧一致），Poisson 表示和收缩证明它属于 $H^p$，强极限正是所给 $g$。$\square$

沿整族半径的极限不依赖最初挑出的子列，因为 Fourier 系数决定了全部 Poisson 数据，而这些数据在范数下收敛到唯一的函数。这里用到了 $p'>1$ 且有限；不能把抽取步骤直接当成端点 $H^1$ 边界定理的证明。

## 40.2 把读数点移回原点，得到准确的点值常数

对 $a\in\mathbb D$，取自同构 $\phi_a(z)=(a+z)/(1+\overline a z)$，如[第三十七章](37_koebe_distortion_growth_and_normality.md)所用。定义
$$
 U_a f(z)=\frac{(1-|a|^2)^{1/p}}{(1+\overline a z)^{2/p}}\, f(\phi_a(z)).
 \tag{40.3}
$$
分母幂取在 $z=0$ 值为一的全纯分支（$1+\overline a z$ 的实部为正）。这个权在圆周上取 $p$ 次模，恰是 $\phi_a$ 的圆周弧长 Jacobian。

**定理 40.2（点值的精确代价）。** $U_a$ 是 $H^p$ 上的等距双射，并且
$$
 |f(a)|\le(1-|a|^2)^{-1/p}\|f\|_{H^p}.
 \tag{40.4}
$$
每个 $a$ 的常数都能达到。

**证明。** 先将 $f$ 换成 $f_s(z)=f(sz)$，$s<1$，使它在闭盘邻域全纯。$U_a f_s$ 也在闭盘邻域全纯；其边界值就是普通的逐点值。依 (40.2) 用边界计算范数，并在圆周上换元 $\eta=\phi_a(\zeta)$，由 $|\phi_a'(\zeta)|=(1-|a|^2)/|1+\overline a\zeta|^2$，得到 $\|U_a f_s\|_{H^p}=\|f_s\|_{H^p}\le\|f\|_{H^p}$。固定任意严格内圈，$s\uparrow1$ 时 $U_af_s$ 一致趋向 $U_af$，所以将上界传到每个内圈并取上确界。$\phi_{-a}$ 是 $\phi_a$ 的逆；(40.3) 的两个权复合相消（代入分式后乘积为常数，原点值为一），故 $U_{-a}U_a=U_aU_{-a}=I$，两次收缩给等距。

再用 Cauchy 平均与 Hölder，有 $|F(0)|\le \|F\|_{H^p}$。取 $F=U_af$，由 $F(0)=(1-|a|^2)^{1/p}f(a)$ 得 (40.4)。以 $f=U_{-a}1$ 作为检验函数，$U_a f\equiv1$，等号就达到。$\square$

如果只做自同构复合而漏掉 (40.3) 的权，圆周弧长通常不保持，因而不能从原点的平均不等式读出准确的点值常数。历史来源可参看 [Hardy 关于全纯函数模的圆平均的论文](https://doi.org/10.1112/plms/s2_14.1.269)。

## 习题

<div data-mb-exercise="ch40-ex01">

**40.1　哪些圆周函数可以重建成全纯函数。** 对 $g(\zeta)=\overline\zeta+2\zeta^2$，计算其 Poisson 积分，并说明为什么它不能是本章某个 $H^p$ 函数的边界值。

</div>

<div data-mb-exercise="ch40-ex02">

**40.2　用 Cauchy 核选出非负频率。** 对 $g(\zeta)=1+3\zeta^2-\zeta^3$，用 (40.2) 求出盘内函数，写出它第 $r$ 圈的 Fourier 系数，并用定义说明它属于所有 $1<p<\infty$。

</div>

<div data-mb-exercise="ch40-ex03">

**40.3　指数变小以后会接纳更多奇性。** 对 $\alpha>0$，使用在 $z=0$ 取值为一的分支 $f(z)=(1-z)^{-\alpha}$。证明 $f\in H^p$ 当且仅当 $\alpha p<1$；据此在 $1<p<q$ 时给出 $H^p\setminus H^q$ 的一个元素。

</div>

<div data-mb-exercise="ch40-ex04">

**40.4　把等号函数写出来。** 写出 $U_{-a}1$，计算它在 $a$ 的点值与 $H^p$ 范数，并用 Poisson 核直接核对边界范数。

</div>

<div data-mb-exercise="ch40-ex05">

**40.5　只改一个 Taylor 系数会改哪个边界频率。** 若 $f\in H^p$ 的边界为 $g$，取 $F(z)=z^2 f(z)$。求其边界频率、范数，并说明在 $L^p_+$ 中什么条件可以保证 $g$ 反过来形如 $\zeta^2 h(\zeta)$ 且 $h\in L^p_+$。

</div>

[本章习题解答](SOLUTIONS.md#第四十章)
