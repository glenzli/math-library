# 习题解答

## 第一章

<div data-mb-solution="plasma-poisson-mean-and-energy-answer" data-mb-for="plasma-poisson-mean-and-energy">

**练习 1.1 解。** 周期边界给出 $\int_{\mathbb T}(-\partial_x^2\phi)\,\mathrm dx=0$，所以总电荷平均为 $3$ 时方程无解。去掉常量项后，$-\partial_x^2(\cos2x)=4\cos2x$，从而零平均电势为 $\phi=2\cos2x$。电场 $E=-\phi_x=4\sin2x$，满足 $E_x=8\cos2x$。场能为
$$
\mathcal U=\tfrac12\int_0^{2\pi}16\sin^2 2x\,\mathrm dx=8\pi.
$$

</div>

<div data-mb-solution="plasma-boltzmann-normalization-answer" data-mb-for="plasma-boltzmann-normalization">

**练习 1.2 解。** 电势增加常数 $C$ 后，分子 $\exp(\phi/\theta)$ 和它的空间平均同时乘以正数 $\exp(C/\theta)$，故商不变。若 $\phi=a\cos x$，在 $a=0$ 时分子、分母均为 $1$。分子的导数为 $\cos x/\theta$，分母的导数为 $\langle\cos x\rangle/\theta=0$。这里指数函数及其导数在 $a$ 的有界邻域和整个周期上有界，允许在平均号内求导。商法则给出
$$
\left.\partial_a n\right|_{a=0}=\frac{n_0}{\theta}\cos x.
$$
它的空间平均为零，符合总粒子数与 $a$ 无关的约束。

</div>

<div data-mb-solution="plasma-linear-periodic-response-answer" data-mb-for="plasma-linear-periodic-response">

**练习 1.3 解。** 此模上算子 $-\partial_x^2+3$ 的因子是 $4+3=7$，故
$$
\phi=\tfrac1{70}\cos2x,\qquad E=\tfrac1{35}\sin2x,\qquad
\rho_{\mathrm{ind}}=-\tfrac3{70}\cos2x.
$$
总电荷为 $\rho_{\rm ext}+\rho_{\mathrm{ind}}=(7/70-3/70)\cos2x=(2/35)\cos2x$，等于 $E_x$。各项的周期平均为零。

</div>

<div data-mb-solution="plasma-screened-radial-flux-answer" data-mb-for="plasma-screened-radial-flux">

**练习 1.4 解。** 以向外径向为正，势的径向负导数为
$$
E_r=-G_\kappa'(r)=\frac{(1+\kappa r)\mathrm e^{-\kappa r}}{4\pi r^2}\qquad(r>0).
$$
球面面积为 $4\pi r^2$，而 $E_r$ 在球面为常数，故通量为 $(1+\kappa r)\mathrm e^{-\kappa r}$。在 $r\to0^+$ 时趋于 $1$，保留单位点源的通量。在 $r\to\infty$ 时，由 $\kappa>0$ 知指数衰减压过一次多项式增长，通量趋于零。

</div>

<div data-mb-solution="plasma-screening-integral-charge-answer" data-mb-for="plasma-screening-integral-charge">

**练习 1.5 解。** 在球坐标下，
$$
\int_{\mathbb R^3}G_\kappa\,\mathrm dx=\int_0^\infty r\mathrm e^{-\kappa r}\,\mathrm dr=\kappa^{-2}.
$$
最后一步可用分部积分，边界项 $r\mathrm e^{-\kappa r}$ 在两个端点都消失。核和外源均绝对可积，所以可对卷积用 Fubini 定理，得到 $\int\phi=(\int G_\kappa)(\int\rho_{\rm ext})$。乘以 $-\kappa^2$ 得 $\int\rho_{\rm ind}=-\int\rho_{\rm ext}$。在固定移动粒子总数的周期盒里，$n_0-n$ 的积分必须为零。若外源总量非零，则总电荷的积分非零，违反周期 Poisson 方程的相容条件。

</div>

## 第二章

<div data-mb-solution="plasma-fluid-zero-mode-answer" data-mb-for="plasma-fluid-zero-mode">

**练习 2.1 解。** 积分约束 $\partial_xe=-r$ 得 $\int_{\mathbb T}r=0$，故非零的常量初值无相容周期场。对给出的相容初值，$r(t,x)=0$、$e(t,x)=0$、$w(t,x)=w_*$ 满足三个方程和场的零平均规范。由命题 2.2，这是唯一光滑周期解。这个速度零模保持恒定，没有产生场，而冷模型中每个非零的电场模遵循频率为 $\sqrt{n_0}$ 的振子方程。

</div>

<div data-mb-solution="plasma-fluid-initial-velocity-answer" data-mb-for="plasma-fluid-initial-velocity">

**练习 2.2 解。** 零平均 Poisson 解给出 $e(0)=0$。因 $w(0)$ 零平均，有 $\partial_t e(0)=w(0)=b\cos3x$。电场满足 $e_{tt}+e=0$，故
$$
e(t,x)=b\cos3x\sin t,\quad
w(t,x)=b\cos3x\cos t,\quad
r(t,x)=3b\sin3x\sin t.
$$
其中 $w=e_t$，而 $\partial_xe=-3b\sin3x\sin t=-r$。再代入得 $w_t=-e$ 与 $r_t+w_x=0$，也验证了运动方程和连续性。

</div>

<div data-mb-solution="plasma-fluid-pressure-dispersion-answer" data-mb-for="plasma-fluid-pressure-dispersion">

**练习 2.3 解。** $k=1,2$ 分别给出 $\omega_1=\sqrt{4+1}=\sqrt5$、$\omega_2=\sqrt{4+4}=\sqrt8$。由 $r=-\partial_xe$，对电场的振荡方程作空间求导，密度扰动也满足 $r_{tt}+n_0r-c^2r_{xx}=0$。初始速度为零让 $r_t(0)=-n_0w_x(0)=0$，所以
$$
r(t,x)=a\cos x\cos(\sqrt5\,t)+a\cos2x\cos(\sqrt8\,t).
$$
冷模型中 $c=0$，二模频率都为 $2$，演化变为 $r=a(\cos x+\cos2x)\cos2t$。

</div>

<div data-mb-solution="plasma-fluid-isothermal-static-answer" data-mb-for="plasma-fluid-isothermal-static">

**练习 2.4 解。** 在 $u=0$ 的状态下，动量方程为
$$
0=-E-\theta\frac{\partial_x n}{n}
=\partial_x\phi-\theta\partial_x\log n.
$$
$\mathbb T$ 连通，且 $n>0$，所以 $\log n-\phi/\theta$ 是常数。令其指数为 $C>0$，则 $n=C\exp(\phi/\theta)$。对两边取平均得 $C=n_0/\langle\exp(\phi/\theta)\rangle$。分母为正，这就给出周期归一化的 Boltzmann 关系。若还要求场与电荷自洽，须另外满足 Poisson 方程。

</div>

<div data-mb-solution="plasma-fluid-force-sign-answer" data-mb-for="plasma-fluid-force-sign">

**练习 2.5 解。** $e(0,x)=\sin x$ 要求 $r(0,x)=-\cos x$。连续性和 Poisson 约束仍给出 $e_t=w-\langle w\rangle$，而平均速度由改后的动量方程保持为零，故 $e_t=w$。由 $w_t=e$ 知 $e_{tt}=e$，用 $e_t(0)=\sin x$ 得
$$
e(t,x)=\mathrm e^t\sin x,\qquad
w(t,x)=\mathrm e^t\sin x,\qquad
r(t,x)=-\mathrm e^t\cos x.
$$
代回三式及零平均约束都成立。原冷模型的动能导数为 $-\int we$，与场能导数 $+\int ew$ 相抵。改了符号以后，动能导数也变成 $+\int we$，两项相加，在这个解上严格为正。

</div>

## 第三章

<div data-mb-solution="plasma-vlasov-homogeneous-drift-answer" data-mb-for="plasma-vlasov-homogeneous-drift">

**练习 3.1 解。** 将速度积分变量换成 $s=v-v_*$，利用 $\int F=1$、$\int sF(s)\,\mathrm ds=0$，得 $n=n_0$、$j=n_0v_*$。Poisson 约束给出 $E_x=0$，配合零平均条件即 $E=0$。由于 $f$ 也与时间、位置无关，Vlasov 方程的每一项都为零。若 $v_*\ne0$，粒子流仍为非零常数。由 $j-\langle j\rangle=0$ 才得到 $E_t=0$，直接设 $E_t=j$ 会违反零平均场规范。

</div>

<div data-mb-solution="plasma-vlasov-momentum-answer" data-mb-for="plasma-vlasov-momentum">

**练习 3.2 解。** 积分 $j_t+\partial_x\Pi=-En$，周期性给出 $\int\partial_x\Pi=0$。由 $n=n_0-\partial_xE$，
$$
\int_{\mathbb T} E n\,\mathrm dx
=n_0\int_{\mathbb T}E\,\mathrm dx
-\frac12\int_{\mathbb T}\partial_x(E^2)\,\mathrm dx=0.
$$
均匀背景使 $n_0$ 能提出积分号，电场的零平均规范使第一项为零，周期性使第二项为零。所以总粒子动量 $\int j$ 的时间导数为零。

</div>

<div data-mb-solution="plasma-vlasov-weighted-energy-exchange-answer" data-mb-for="plasma-vlasov-weighted-energy-exchange">

**练习 3.3 解。** 改变高斯的平移不改变每个 $x$ 的速度积分，故初始密度和电场仍为 $n_0(1+a\cos x)$、$-n_0 a\sin x$。粒子流改为 $n_0 b(1+a\cos x)\sin2x$。由定理 3.2，
$$
\mathcal K'(0)=n_0^2 ab\int_0^{2\pi}
\big(\sin x\sin2x+a\sin x\cos x\sin2x\big)\,\mathrm dx.
$$
第一项的积分为零，第二项用 $\sin x\cos x=\tfrac12\sin2x$ 得到 $a\pi/2$。所以 $\mathcal K'(0)=\pi n_0^2a^2b/2$，而 $\mathcal U'(0)=-\pi n_0^2a^2b/2$。功率使用的是电场与粒子流的乘积，粒子流中还含密度因子。

</div>

<div data-mb-solution="plasma-vlasov-zero-initial-field-answer" data-mb-for="plasma-vlasov-zero-initial-field">

**练习 3.4 解。** 被积函数 $f_0(v)\tanh v$ 为奇函数，故初始密度扰动为零。结合零平均约束得到 $e(0)=0$。令 $n_g=\int g\,\mathrm dv$、$j_g=\int vg\,\mathrm dv$。线性化方程在速度上积分给出 $\partial_t n_g+\partial_x j_g=0$，因右侧 $e\int f'_0\,\mathrm dv=0$。与 Poisson 约束结合，得 $\partial_t e=j_g-\langle j_g\rangle$。初始 $j_g=\mu\cos x$，其中
$$
\mu=\int_{\mathbb R}v f_0(v)\tanh(v)\,\mathrm dv>0.
$$
被积函数非负，且在 $v\ne0$ 时为正。其积分有限，初始 $j_g$ 零平均，所以 $\partial_te(0,x)=\mu\cos x$ 是非零函数。

</div>

<div data-mb-solution="plasma-vlasov-field-weights-high-modes-answer" data-mb-for="plasma-vlasov-field-weights-high-modes">

**练习 3.5 解。** 因 $E_x=-a\cos kx$ 且电场零平均，有 $E=-(a/k)\sin kx$。对正整数 $k$，$\sin^2 kx$ 与 $\cos^2 kx$ 在一个周期的积分都为 $\pi$，所以
$$
\mathcal U=\frac{\pi a^2}{2k^2},\qquad
\int_{\mathbb T}(n-n_0)^2\,\mathrm dx=\pi a^2.
$$
固定 $a$ 时，前者随 $k\to\infty$ 降为零，后者是非零常数。本例的密度保持非负，并说明场能小可以来自电荷的高频结构，不能由此推出密度扰动的 $L^2$ 范数小。

</div>
