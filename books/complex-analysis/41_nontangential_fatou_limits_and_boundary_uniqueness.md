# 第四十一章　Poisson 非切向极限与 Hardy 边界唯一性

径向函数族在范数意义下收敛到边界函数，并不直接蕴含任意趋近方式下的逐点边界极限。Poisson 核的集中区域随盘内点的位置改变；当角方向的偏移量与边界距离同阶时，可由同一个 Lebesgue 点处的局部积分估计控制其极限。利用这一非切向极限定理，可进一步证明非零 Hardy 函数的边界值不可能在正测度的圆周子集上消失。

## 41.1 Poisson 积分的非切向极限

对 $\zeta\in\mathbb T$ 和 $A>1$，定义
$$
 \Gamma_A(\zeta)=\{z\in\mathbb D:|z-\zeta|<A(1-|z|)\}.
$$
把任意 $g\in L^1(m)$ 的 Poisson 积分记为
$$
 \mathcal P g(z)=\int_{\mathbb T}\frac{1-|z|^2}{|\eta-z|^2}\,g(\eta)\,dm(\eta).
$$
从固定 $\Gamma_A(\zeta)$ 内趋向 $\zeta$ 叫作非切向趋近。也记 $Mg(\zeta)$ 为[第三十章](30_hardy_carleson_embedding_and_kernel_testing.md)的圆周中心最大函数。

**定理 41.1（Poisson 的非切向极限）。** 若 $\zeta$ 是 $g$ 的 Lebesgue 点，则对每个固定 $A>1$，
$$
 \mathcal P g(z)\longrightarrow g(\zeta)
       \quad (z\to\zeta,\ z\in\Gamma_A(\zeta)).
 \tag{41.1}
$$
此外 $N_Ag(\zeta)=\sup_{z\in\Gamma_A(\zeta)}|\mathcal P g(z)|$ 满足 $N_Ag\le C_A Mg$。特别地对 $1<p<\infty$，
$$
 \|N_Ag\|_p\le C_{A,p}\|g\|_p.
 \tag{41.2}
$$

**证明。** 令 $\delta=1-|z|$。第三十章的分区核估计适用于任意固定开口的非切向区域：若 $|\eta-\zeta|<2A\delta$，则核至多为 $2/\delta$；若 $|\eta-\zeta|\ge2A\delta$，则 $|\eta-z|\ge|\eta-\zeta|/2$，因而核至多为 $8\delta/|\eta-\zeta|^2$。将远端区域划分为半径按二倍递增的环带，包含第 $j$ 带的弧长至多为 $C_A2^j\delta$。对应核上界与弧长上界相乘后所得权重至多为 $C_A2^{-j}$，求和得到 $N_Ag\le C_A Mg$（当弧长上界超过整圆时取整圆，空带不贡献）。对所有 $1<p<\infty$，利用同章证明的截断弱型估计
$$
 m(Mg>s)\le6 s^{-1}\int_{\{|g|>s/2\}}|g|\,dm
$$
乘 $ps^{p-1}$ 并换序积分，有 $\|Mg\|_p^p\le6p\,2^{p-1}\|g\|_p^p/(p-1)$，因而 (41.2) 成立。

为证明逐点极限，令 $b(\eta)=|g(\eta)-g(\zeta)|$。对任意 $\epsilon>0$，由 Lebesgue 点条件可取 $r_0>0$，使 $\int_{|\eta-\zeta|<r}b\,dm\le\epsilon r$ 对 $0<r\le r_0$ 成立。将局部区域 $|\eta-\zeta|<r_0/2$ 按上述近端区间和环带分割，取充分小的 $\delta$；每个涉及的环带均可用弧半径不超过 $r_0$ 的局部积分界估计。因此局部积分至多为 $C_A\epsilon$。其余点到 $\zeta$ 的距离至少为 $r_0/2$，当 $\delta$ 充分小时，核具有统一上界 $C_A\delta/r_0^2$，故该部分积分趋零。由于核积分为一，$\mathcal P g(z)-g(\zeta)$ 的绝对值由上述两部分积分之和控制。由 $\epsilon$ 的任意性，(41.1) 成立。$\square$

圆周上的一维 Lebesgue 微分定理保证几乎每个点均为 Lebesgue 点，这可通过局部角坐标归结为实区间上的结论。由[上一章的边界表示](40_hardy_lp_boundary_representation_and_point_norms.md)，对 $1<p<\infty$ 的解析 Hardy 函数，由径向范数收敛得到的 $g$ 也是几乎处处的非切向极限。因此无需预先假设逐点边界极限存在，再为其选取可积代表。

## 41.2 Hardy 空间的边界唯一性

**定理 41.2（边界唯一性）。** 对 $1<p<\infty$ 的非零 $f\in H^p$，其边界值 $f^*$ 几乎处处非零，并且 $\log|f^*|\in L^1(m)$。因此同属 $H^p$ 的两个函数若边界值在正测度集合上一样，盘内也相同。

**证明。** 先设 $f(0)\ne0$。由[Jensen 公式](39_logarithmic_riesz_decomposition_and_jensen_mass.md)，对相应圆周上不存在零点的半径，有
$$
 \int_{\mathbb T}\log|f(r\zeta)|\,dm\ge\log|f(0)|.
$$
所有零点对应的半径至多可数，故可选一串 $r\uparrow1$ 避开。另一方面 $\log^+ s:=\max(\log s,0)\le s^p/p$（在零处取零），于是 $\int \log^+|f_r|\le\|f\|_{H^p}^p/p$。结合下界，$\int \log^-|f_r|$ 一致有限。由 (41.1) 的径向特例及 Fatou，引入 $\log^-0=+\infty$，便得 $\int\log^-|f^*|\le\|f\|_{H^p}^p/p-\log|f(0)|$；正部分由 $f^*\in L^p$ 控制。若 $f^*$ 在正测度集上为零，负部分积分就会无穷，矛盾。若 $f$ 在原点有 $k$ 阶零点，改用 $f(z)/z^k$（可去奇点处取解析值）。它仍在 $H^p$：对大半径除数模有统一正下界，小半径上由连续性控制；边界模不变。最后对两个函数取差即可。$\square$

事实上，当 $f(0)\ne0$ 时，还可得到 $\log|f(0)|\le\int\log|f^*|\,dm$。由于 $\log^+$ 在非负实轴上为 $1$-Lipschitz 函数，结合径向值在 $L^p$ 中的强收敛，可知正部分的积分收敛。再对负部分应用 Fatou 引理，即可从径向 Jensen 不等式得到边界不等式。该不等式一般不是等式。

## 41.3 切向趋近的反例

取
$$
 f(z)=\exp\left(-\frac{1+z}{1-z}\right).
$$
Cayley 变换 $w=(1+z)/(1-z)$ 将盘送到右半平面，所以 $f$ 有界。在 $\Gamma_A(1)$ 中，$\operatorname{Re}w=(1-|z|^2)/|1-z|^2\ge 1/(A^2(1-|z|))\to\infty$，于是 $f\to0$。但取 $w_j=1+2\pi i j$，其原像 $z_j=(w_j-1)/(w_j+1)$ 在盘内趋于 $1$，且 $f(z_j)=e^{-1}$。该序列最终离开每个固定开口的非切向区域：由 $|1-z_j|=2/|w_j+1|$ 和 $1-|z_j|^2=4/|w_j+1|^2$，比值 $|1-z_j|/(1-|z_j|)$ 无界。因而非切向结论不能加强为沿盘内任意路径的极限。

原始背景见 [Fatou 关于三角级数与 Taylor 级数的论文](https://doi.org/10.1007/BF02418579)。

## 习题

<div data-mb-exercise="ch41-ex01">

**41.1　非切向区域中的 Poisson 核估计。** 设 $z\in\Gamma_A(\zeta)$，记 $\delta=1-|z|$。分别在 $|\eta-\zeta|<2A\delta$ 的近端区域与第 $j$ 个远端环带求 Poisson 核的上界，再利用弧长估计说明相应权重 $2^{-j}$ 的可和性。

</div>

<div data-mb-exercise="ch41-ex02">

**41.2　连续边界数据的一致非切向收敛。** 若 $g$ 在 $\mathbb T$ 上连续，证明在固定开口 $A$ 下，(41.1) 的收敛对圆周上的全部 $\zeta$ 一致。提示：分离距 $\zeta$ 小于固定弧半径的区域及其补集，并分别估计积分。

</div>

<div data-mb-exercise="ch41-ex03">

**41.3　切向趋近序列的几何性质。** 对 41.3 节的 $w_j,z_j$，计算 $|1-z_j|/(1-|z_j|)$ 的精确表达式及其极限，并说明径向趋于 $1$ 时的函数值为何具有不同的极限。

</div>

<div data-mb-exercise="ch41-ex04">

**41.4　一块弧上的相等。** 设 $f,h\in H^p$，二者的边界函数在一个半圆上几乎处处相等。证明 $f=h$。若只知道两个边界函数的模几乎处处相等，可以导出同一结论吗？给一个简单反例。

</div>

<div data-mb-exercise="ch41-ex05">

**41.5　Jensen 边界不等式的严格情形。** 对 41.3 节的 $f$，求除 $1$ 之外所有圆周点处的边界模，比较 $\log|f(0)|$ 与 $\int_{\mathbb T}\log|f^*|\,dm$，并解释为何零测度点 $1$ 不影响积分。

</div>

[本章习题解答](SOLUTIONS.md#第四十一章)
