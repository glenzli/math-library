# 第十六章　不进圆盘里积分，只量边界，能看住一个全纯函数吗

在一维圆盘里，每个单项式 $z^n$ 在单位圆上的模都等于一；若改成量盘中的面积积分，次数高的项只有靠近外圈时才够大。多圆盘延续了这个区别，而且边界的测量位置需要选对：同时把所有坐标的模推到一，读到的是一个环面，不是整个拓扑边界。本章用环面上的正交性构造边界值，再从这个边界范数精确算出内点取值的代价。

## 16.1　半径推进时，哪些幂级数能留下平方可积的边界

设 $d\ge1$，$\mathbb D^d=\{z\in\mathbb C^d:|z_j|<1\text{ 对每个 }j\}$，$\mathbb T^d=\{\zeta:|\zeta_j|=1\text{ 对每个 }j\}$。令 $d\sigma_{\mathbb T}$ 为各坐标均匀角度概率测度的乘积。对多重指标 $\alpha\in\mathbb N_0^d$，写 $z^\alpha=\prod_jz_j^{\alpha_j}$、$|\alpha|=\sum_j\alpha_j$。本章定义
$$
H^2(\mathbb D^d)=\left\{f\text{ 全纯}:
\|f\|_{H^2}^2=\sup_{0<r<1}
 \int_{\mathbb T^d}|f(r\zeta)|^2\,d\sigma_{\mathbb T}(\zeta)<\infty\right\}.
\tag{16.1}
$$
这份测度不放在各面之一的内部；它只放在所有坐标都贴近圆周后得到的环面上。

**定理 16.1（系数、范数与边界极限）。** 若 $f(z)=\sum_\alpha a_\alpha z^\alpha$，则
$$
\|f\|_{H^2}^2=\sum_\alpha |a_\alpha|^2 .
\tag{16.2}
$$
反过来，每个平方可和的系数列都给出 $H^2(\mathbb D^d)$ 中的唯一函数。定义 $L^2_+(\mathbb T^d)$ 为所有 $\zeta^\alpha$（$\alpha\in\mathbb N_0^d$）在 $L^2$ 中的闭线性张成，则 $f(r\zeta)$ 在 $r\uparrow1$ 时依 $L^2$ 范数收敛到 $f^\partial\in L^2_+(\mathbb T^d)$，且 $f\mapsto f^\partial$ 是到该闭空间的等距同构。

**证明。** 对固定 $\zeta$ 环面上的不同多重指标，至少有一个坐标的指数之差非零，那个坐标的相位积分就是零；每个环面单项式的平方范数等于一。由[第一章的多圆盘幂级数展开](01_polydiscs_and_holomorphic_expansions.md)，固定 $r<1$ 时 Taylor 部分和在 $r\mathbb T^d$ 一致收敛。因此可以先对有限和计算，再取极限，得到
$$
\int_{\mathbb T^d}|f(r\zeta)|^2\,d\sigma_{\mathbb T}(\zeta)
=\sum_\alpha |a_\alpha|^2r^{2|\alpha|}.
$$
右侧随 $r$ 增大，每个有限子和都趋于对应的未加权子和，而整和上界为未加权总和；故令 $r\uparrow1$ 正好得到 (16.2)，允许右侧为无穷。反过来，在每个闭内多圆盘 $|z_j|\le r<1$ 上，Cauchy–Schwarz 给
$$
\sum_\alpha |a_\alpha z^\alpha|
\le\left(\sum_\alpha|a_\alpha|^2\right)^{1/2}(1-r^2)^{-d/2}.
$$
对任意系数尾段用同一个界，第一因子随截断趋零，所以级数局部一致收敛并定义全纯函数。系数唯一性来自原点 Taylor 展开。

$L^2$ 中的正交级数 $\sum_\alpha a_\alpha\zeta^\alpha$ 收敛，因为平方和有限；以它为 $f^\partial$。正交性给精确误差
$$
\|f(r\cdot)-f^\partial\|_{L^2}^2
=\sum_\alpha |a_\alpha|^2 (1-r^{|\alpha|})^2\ \longrightarrow\ 0 .
\tag{16.3}
$$
收敛由固定有限部分逐项趋零且尾段不超过系数平方和的相应尾段得到。定理所构造的边界映射是等距的，且像包含每个环面非负幂多项式；因为定义域由 (16.2) 同构于完备的 $\ell^2$，像闭，正好是 $L^2_+$。这里得到的是 $L^2$ 意义的边界值，并未证明每一条径向线上的逐点极限都存在。

## 16.2　Szegő 核直接读出一次取值的范数

把 $H^2$ 的内积取成在第一变量线性，即 $\langle f,g\rangle=\sum_\alpha a_\alpha\overline{b_\alpha}$。它等于对应的环面边界内积。

**定理 16.2（多圆盘的 Szegő 重现核）。** 对 $w\in\mathbb D^d$，取值泛函 $\operatorname{ev}_w:f\mapsto f(w)$ 的代表为
$$
S_{\mathbb D^d}(z,w)=\prod_{j=1}^d(1-z_j\bar w_j)^{-1}.
\tag{16.4}
$$
亦即 $f(w)=\langle f,S_{\mathbb D^d}(\cdot,w)\rangle$，且 $\|\operatorname{ev}_w\|^2=S_{\mathbb D^d}(w,w)$。

**证明。** 令 $S_w(z)=\sum_\alpha z^\alpha\bar w^\alpha$，系数平方和为 $\prod_j(1-|w_j|^2)^{-1}<\infty$，故 $S_w\in H^2$。逐坐标把绝对收敛的几何级数相乘得 (16.4)。用 (16.2) 给出的内积直接得到 $\langle f,S_w\rangle=f(w)$。Cauchy–Schwarz 给上界 $\|\operatorname{ev}_w\|\le\|S_w\|$；代 $f=S_w/\|S_w\|$ 则取等，而 $\|S_w\|^2=S_w(w)$。

**例 16.3（同一个多圆盘，体积读到的幂次不同）。** [第十二章](12_bergman_spaces_and_explicit_reproducing_kernels.md)的 Bergman 空间积分在域内。若把每个圆盘上的面积除以 $\pi$，则此时未另作缩放的单项式的平方范数权重为 $\prod_j(\alpha_j+1)^{-1}$，因为一维极坐标给 $\int_{\mathbb D}|z|^{2n}\,dA/\pi=1/(n+1)$。而 Hardy 权重恒为一。故归一化 Bergman 核在每个坐标取 $(1-z_j\bar w_j)^{-2}$，Hardy 核只取负一次方。内点取值的差异，正对应两个积分空间对高次幂的收费不同；不能把两种核当成只差一个常数。

## 习题

<div data-mb-exercise="ch16-ex01">

**习题 16.1。** 取 $f(z_1,z_2)=1+2z_1-z_1z_2$。求 $\|f\|_{H^2}^2$ 与径向误差 $\|f(r\cdot)-f^\partial\|_2^2$ 的确切表达式，再代入 $r=1/2$ 核对。

</div>

<div data-mb-exercise="ch16-ex02">

**习题 16.2。** 对 $f(z)=1/[(1-a z_1)(1-bz_2)]$，在 $|a|,|b|<1$ 时求 Hardy 范数平方。若 $|a|=1,|b|<1$，解释为何它仍在多圆盘内全纯，却不属于 $H^2$。

</div>

<div data-mb-exercise="ch16-ex03">

**习题 16.3。** 在 $w=(1/2,i/3)$ 取值，但只允许 $f(0)=0,\ \|f\|_{H^2}\le1$。求 $|f(w)|$ 的最大值和一个达到它的函数。

</div>

<div data-mb-exercise="ch16-ex04">

**习题 16.4。** 对 $g(\zeta)=\zeta_1^{-1}+\zeta_1\zeta_2^{-1}+3\zeta_1^2+1$，求它在 $L^2_+(\mathbb T^2)$ 中的最佳平方误差近似，并写出对应的多圆盘全纯函数。

</div>

<div data-mb-exercise="ch16-ex05">

**习题 16.5。** 用归一化面积说明 $H^2(\mathbb D^d)$ 包含于 $A^2(\mathbb D^d)$ 且嵌入不增范数。用 $f(z)=\sum_{n\ge1} z_1^n/\sqrt n$ 说明包含严格，并算出其 Bergman 范数平方。

</div>

[本章习题解答](SOLUTIONS.md#第十六章)
