# 第四十一章　从圆盘斜着走向圆周，还能读到同一个边界值吗

知道一圈函数值在平均意义下越来越接近边界函数，还不能保证朝某个边界点走时看见什么。Poisson 核会越来越窄，但它的中心也会随着路径移动。如果中心的漂移只与核的宽度一般大，核仍然只在同一个 Lebesgue 点附近取样；若擦着边界跑得过快，就可能扫到另一片区域。理解这一点之后，还能解释一个更强的现象：一个不恒零的 Hardy 函数，不能在一整块正长度的圆周上变成零。

## 41.1 开口有限的路径仍在读同一个点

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

**证明。** 令 $\delta=1-|z|$。第三十章的分段核估计在任意固定开口中同样适用：若 $|\eta-\zeta|<2A\delta$，核至多 $2/\delta$；若 $|\eta-\zeta|\ge2A\delta$，则 $|\eta-z|\ge|\eta-\zeta|/2$，核至多 $8\delta/|\eta-\zeta|^2$。把远处划成半径比例为二的环带，围住第 $j$ 带的弧长至多 $C_A2^j\delta$。相乘后带权至多 $C_A2^{-j}$，求和即得 $N_Ag\le C_A Mg$（超出全圆时用全圆，空带不贡献）。对所有 $1<p<\infty$，从同章已经证明的截断弱界
$$
 m(Mg>s)\le6 s^{-1}\int_{\{|g|>s/2\}}|g|\,dm
$$
乘 $ps^{p-1}$ 并换序积分，有 $\|Mg\|_p^p\le6p\,2^{p-1}\|g\|_p^p/(p-1)$，因而 (41.2) 成立。

要得到极限而不只是上界，令 $b(\eta)=|g(\eta)-g(\zeta)|$。对任意 $\epsilon>0$，Lebesgue 点条件给一个 $r_0>0$，使 $\int_{|\eta-\zeta|<r}b\,dm\le\epsilon r$ 对 $0<r\le r_0$ 成立。将局部区域 $|\eta-\zeta|<r_0/2$ 分成刚才的近段和环带，取 $\delta$ 足够小；每个涉及的环带可在弧半径不超过 $r_0$ 的尺度上用这个积分界。因此局部贡献至多 $C_A\epsilon$。其余点离 $\zeta$ 至少 $r_0/2$，当 $\delta$ 小时核被 $C_A\delta/r_0^2$ 统一控制，贡献趋零。因为核积分为一，$\mathcal P g(z)-g(\zeta)$ 的绝对值就由这两部分积分所界定。让 $\epsilon$ 任意小，(41.1) 得证。$\square$

圆周的一维 Lebesgue 微分定理给几乎每点都是 Lebesgue 点（可局部展开为角度区间）。由[上一章的边界表示](40_hardy_lp_boundary_representation_and_point_norms.md)，对 $1<p<\infty$ 的解析 Hardy 函数，强径向极限所得的 $g$ 也是该几乎处处的非切向极限。这里并不要求先有逐点极限，再为它挑一个可积代表。

## 41.2 正长度的零边界对全纯函数有更强的后果

**定理 41.2（边界唯一性）。** 对 $1<p<\infty$ 的非零 $f\in H^p$，其边界值 $f^*$ 几乎处处非零，并且 $\log|f^*|\in L^1(m)$。因此同属 $H^p$ 的两个函数若边界值在正测度集合上一样，盘内也相同。

**证明。** 先设 $f(0)\ne0$。由[Jensen 公式](39_logarithmic_riesz_decomposition_and_jensen_mass.md)，对无边界零点的半径
$$
 \int_{\mathbb T}\log|f(r\zeta)|\,dm\ge\log|f(0)|.
$$
所有零点对应的半径至多可数，故可选一串 $r\uparrow1$ 避开。另一方面 $\log^+ s:=\max(\log s,0)\le s^p/p$（在零处取零），于是 $\int \log^+|f_r|\le\|f\|_{H^p}^p/p$。结合下界，$\int \log^-|f_r|$ 一致有限。由 (41.1) 的径向特例及 Fatou，引入 $\log^-0=+\infty$，便得 $\int\log^-|f^*|\le\|f\|_{H^p}^p/p-\log|f(0)|$；正部分由 $f^*\in L^p$ 控制。若 $f^*$ 在正测度集上为零，负部分积分就会无穷，矛盾。若 $f$ 在零点有 $k$ 阶零点，改用 $f(z)/z^k$（可去奇点处取解析值）。它仍在 $H^p$：对大半径除数模有统一正下界，小半径上由连续性控制；边界模不变。最后对两个函数取差即可。$\square$

事实上当 $f(0)\ne0$，还能得到 $\log|f(0)|\le\int\log|f^*|\,dm$。因为 $\log^+$ 在非负实轴为 $1$-Lipschitz，而径向值强收敛于 $L^p$，正部分的积分收敛；再对负部分用 Fatou，取 Jensen 不等式的极限上界。这个不等式并不总取等号。

## 41.3 路径限制不是装饰

取
$$
 f(z)=\exp\left(-\frac{1+z}{1-z}\right).
$$
Cayley 变换 $w=(1+z)/(1-z)$ 将盘送到右半平面，所以 $f$ 有界。在 $\Gamma_A(1)$ 中，$\operatorname{Re}w=(1-|z|^2)/|1-z|^2\ge 1/(A^2(1-|z|))\to\infty$，于是 $f\to0$。但取 $w_j=1+2\pi i j$，其原像 $z_j=(w_j-1)/(w_j+1)$ 在盘内趋于 $1$，且 $f(z_j)=e^{-1}$。这个序列不在任何固定开口里：由 $|1-z_j|=2/|w_j+1|$ 和 $1-|z_j|^2=4/|w_j+1|^2$，比值 $|1-z_j|/(1-|z_j|)$ 无界。因而非切向结论不能加强为沿盘内任意路径的极限。

原始背景见 [Fatou 关于三角级数与 Taylor 级数的论文](https://doi.org/10.1007/BF02418579)。

## 习题

<div data-mb-exercise="ch41-ex01">

**41.1　核为什么能按弧分段。** 设 $z\in\Gamma_A(\zeta)$。分别在 $|\eta-\zeta|<2A\delta$ 和第 $j$ 个远带上写出 Poisson 核上界，并用弧长上界解释为什么能产生可加的 $2^{-j}$ 权。

</div>

<div data-mb-exercise="ch41-ex02">

**41.2　连续边界值的收敛可以统一。** 若 $g$ 连续于 $\mathbb T$，证明在固定开口 $A$ 下，(41.1) 的收敛对圆周上的所有 $\zeta$ 一致。提示：将积分分为离 $\zeta$ 小于固定弧半径与其余部分。

</div>

<div data-mb-exercise="ch41-ex03">

**41.3　核对切向反例的几何。** 对 41.3 节的 $w_j,z_j$，算出 $|1-z_j|/(1-|z_j|)$ 的精确表达式与极限。说明为什么径向去往 $1$ 时没有相同的函数值极限。

</div>

<div data-mb-exercise="ch41-ex04">

**41.4　一块弧上的相等。** 设 $f,h\in H^p$，二者的边界函数在一个半圆上几乎处处相等。证明 $f=h$。若只知道两个边界函数的模处处相等，可以导出同一结论吗？给一个简单反例。

</div>

<div data-mb-exercise="ch41-ex05">

**41.5　Jensen 的边界不等式未必取等。** 对 41.3 节的 $f$，求除 $1$ 之外的所有圆周点的边界模，比较 $\log|f(0)|$ 与 $\int_{\mathbb T}\log|f^*|\,dm$。解释为什么零测度的点 $1$ 不改变积分。

</div>

[本章习题解答](SOLUTIONS.md#第四十一章)
