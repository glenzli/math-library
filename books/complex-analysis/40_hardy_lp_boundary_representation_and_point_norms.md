# 第四十章　一般 Hardy Hᵖ 的强边界表示与点值范数

在平方可积的情形，Hardy 空间的边界表示可以直接利用 Fourier 正交性与 Parseval 恒等式得到。一般的可积指数 $p$ 不具备相同的 Hilbert 空间结构，但仍可研究径向 $p$ 次均值的一致有界性与圆周边界函数的关系。当 $1<p<\infty$ 时，可以通过对偶性取得弱极限，再用 Fourier 系数确定边界数据，并借助 Poisson 核近似恒等性质建立径向强收敛。

## 40.1 Hardy 空间的非负频率边界表征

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

**证明。** 取 $r_j\uparrow1$，则 $\{f_{r_j}\}$ 在 $L^p$ 中一致有界。先对 $L^{p'}(m)$（$p'=p/(p-1)$）中的一个可数稠密测试集选取对角子列，使所有配对 $\int f_{r_j}\overline h\,dm$ 均收敛。由一致 Hölder 估计可将收敛性传递到全部测试函数，并得到范数至多为 $\|f\|_{H^p}$ 的共轭线性泛函；由 $L^{p'}$ 的对偶表示定理，该泛函由某个 $g\in L^p$ 表示。写 $f(z)=\sum_{k\ge0}a_k z^k$。取各 Fourier 字符为测试函数，由于对每个 $r_j<1$ 均可逐项积分，得 $\widehat g(k)=a_k$ 对 $k\ge0$ 成立，所有负频率系数均为零。对固定 $r<1$，式 (40.1) 的级数绝对收敛，可以与 $g$ 的积分交换，故 $P_r*g$ 给出相同的 Taylor 级数。Cauchy 核的表示式也可由几何级数得到。

$P_r$ 非负且积分为一，故卷积在 $L^p$ 中为收缩算子。当 $r\uparrow1$ 时，它的质量集中于单位元的邻域，即任意固定邻域外的核积分趋零。此性质首先给出连续函数的一致逼近，再由连续函数在 $L^p$ 中的稠密性和收缩性得到 $P_r*g\to g$ 于 $L^p$ 中成立。从而可知范数等式与表示的唯一性。反之，给定任意 $g\in L^p_+$，式 (40.2) 的 Cauchy 积分在圆盘内全纯（幂级数在内紧集上一致收敛），由 Poisson 表示及收缩性可知其属于 $H^p$，且其径向强极限即为给定的 $g$。$\square$

整个径向族的极限与最初所选子列无关，因为 Fourier 系数确定了全部 Poisson 数据，而这些数据具有唯一的范数极限。上述弱极限的抽取利用了 $p'>1$ 且有限的条件，因此不能直接作为端点 $H^1$ 边界定理的证明。

## 40.2 等距自同构作用与点值泛函

对 $a\in\mathbb D$，取自同构 $\phi_a(z)=(a+z)/(1+\overline a z)$，如[第三十七章](37_koebe_distortion_growth_and_normality.md)所用。定义
$$
 U_a f(z)=\frac{(1-|a|^2)^{1/p}}{(1+\overline a z)^{2/p}}\, f(\phi_a(z)).
 \tag{40.3}
$$
分母的幂取在 $z=0$ 处值为一的全纯分支（因为 $1+\overline a z$ 的实部为正）。该权函数在圆周上的模的 $p$ 次幂，恰为 $\phi_a$ 关于圆周弧长测度的 Jacobian。

**定理 40.2（点值泛函的精确范数）。** $U_a$ 是 $H^p$ 上的等距双射，并且
$$
 |f(a)|\le(1-|a|^2)^{-1/p}\|f\|_{H^p}.
 \tag{40.4}
$$
每个 $a$ 的常数都能达到。

**证明。** 首先对 $f$ 作径向压缩，取 $f_s(z)=f(sz)$，$s<1$，使其在闭圆盘的某个邻域内全纯。$U_a f_s$ 也在闭圆盘的某个邻域内全纯，因而具有连续的逐点边界值。按 (40.2) 用边界表示计算范数，再对圆周作换元 $\eta=\phi_a(\zeta)$，由 $|\phi_a'(\zeta)|=(1-|a|^2)/|1+\overline a\zeta|^2$，得 $\|U_a f_s\|_{H^p}=\|f_s\|_{H^p}\le\|f\|_{H^p}$。对任意固定的严格内圈，当 $s\uparrow1$ 时，$U_af_s$ 一致收敛于 $U_af$，因此该范数上界适用于每个内圈，再取上确界即可。$\phi_{-a}$ 是 $\phi_a$ 的逆映射；式 (40.3) 中的两个权函数在复合时相消（代入分式可知乘积为常数，原点处取值一），故 $U_{-a}U_a=U_aU_{-a}=I$，两次收缩共同给出等距性。

再用 Cauchy 平均与 Hölder，有 $|F(0)|\le \|F\|_{H^p}$。取 $F=U_af$，由 $F(0)=(1-|a|^2)^{1/p}f(a)$ 得 (40.4)。以 $f=U_{-a}1$ 作为检验函数，$U_a f\equiv1$，等号就达到。$\square$

若仅与圆盘自同构复合而未乘以 (40.3) 的权函数，圆周弧长测度一般不保持不变，因而不能直接利用原点处的平均值不等式取得精确的点值范数。历史来源可参见 [Hardy 关于全纯函数模的圆平均的论文](https://doi.org/10.1112/plms/s2_14.1.269)。

## 习题

<div data-mb-exercise="ch40-ex01">

**40.1　解析 Hardy 边界函数的频率条件。** 对 $g(\zeta)=\overline\zeta+2\zeta^2$，求其 Poisson 积分，并说明它为何不能作为本章所述 $H^p$ 函数的边界值。

</div>

<div data-mb-exercise="ch40-ex02">

**40.2　Cauchy 表示与 Fourier 系数。** 对 $g(\zeta)=1+3\zeta^2-\zeta^3$，利用 (40.2) 确定盘内全纯函数，求其半径为 $r$ 的圆周限制的 Fourier 系数，并按定义验证该函数属于所有 $1<p<\infty$ 的 Hardy 空间。

</div>

<div data-mb-exercise="ch40-ex03">

**40.3　幂次奇点的可积性条件。** 对 $\alpha>0$，取在 $z=0$ 处值为一的分支 $f(z)=(1-z)^{-\alpha}$。证明 $f\in H^p$ 当且仅当 $\alpha p<1$；并在 $1<p<q$ 时构造 $H^p\setminus H^q$ 的一个元素。

</div>

<div data-mb-exercise="ch40-ex04">

**40.4　点值泛函的取等函数。** 写出 $U_{-a}1$，计算其在 $a$ 处的点值及 $H^p$ 范数，再利用 Poisson 核直接验证其边界范数。

</div>

<div data-mb-exercise="ch40-ex05">

**40.5　边界 Fourier 系数的移位。** 若 $f\in H^p$ 的边界函数为 $g$，令 $F(z)=z^2 f(z)$。求其边界频率及范数，并说明 $L^p_+$ 中的函数 $g$ 具有表示 $\zeta^2 h(\zeta)$ 且满足 $h\in L^p_+$ 的充要条件。

</div>

[本章习题解答](SOLUTIONS.md#第四十章)
