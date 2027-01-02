# 第一百二十章　加权对数 Sobolev 不等式的临界权重及内在度量集中

本章应用一维加权对数 Sobolev 不等式的 Hardy 判据，确定拉伸指数分布及幂尾分布的临界权重，并分析 Beta 分布的端点退化。最后引入能量权重对应的内在坐标，研究加权对数 Sobolev 不等式蕴含的集中性质。

## 120.1 拉伸指数分布的临界幂权重

固定 $\alpha>0$，设实轴上的概率密度为

$$
\rho_\alpha(x)=Z_\alpha^{-1}e^{-|x|^\alpha},\qquad Z_\alpha=\int_\mathbb R e^{-|x|^\alpha}dx.
$$

它连续且严格正，中位点为零。对任意实数 $\gamma$，令 $w(x)=(1+|x|)^\gamma\rho_\alpha(x)$。考虑以下加权对数 Sobolev 不等式

$$
\operatorname{Ent}_{\mu_\alpha}(f^2)
\le C\int_\mathbb R(1+|x|)^\gamma |f'(x)|^2\,d\mu_\alpha(x).
$$

**定理（临界幂权重）。** 上式对某个有限 $C$ 成立，当且仅当

$$
\gamma\ge2-\alpha .
$$

**证明。** 由对称性，只需计算右半轴判据。记 $V(x)=\int_x^\infty\rho_\alpha$、$W(x)=\int_0^x w(t)^{-1}dt$。对 $x\to\infty$，有如下渐近等价式

$$
V(x)\sim\frac{Z_\alpha^{-1}}{\alpha}x^{1-\alpha}e^{-x^\alpha},
\qquad
W(x)\sim\frac{Z_\alpha}{\alpha}x^{1-\alpha-\gamma}e^{x^\alpha}.
$$

第一式由 L'Hôpital 法则：分子分母都趋零，分母去掉常数因子 $Z_\alpha^{-1}/\alpha$ 后的导数为 $x^{-\alpha}e^{-x^\alpha}(1-\alpha)-\alpha e^{-x^\alpha}$，将该常数因子计入后，分子与分母的导数比趋于一。第二式两边趋无穷，候选渐近式的导数为

$$
\frac{Z_\alpha}{\alpha}e^{x^\alpha}\big[(1-\alpha-\gamma)x^{-\alpha-\gamma}+\alpha x^{-\gamma}\big]
\sim Z_\alpha(1+x)^{-\gamma}e^{x^\alpha}=W'(x).
$$

$W\to\infty$，因为 $W'(x)=Z_\alpha(1+x)^{-\gamma}e^{x^\alpha}\to+\infty$；候选分母的导数最终为正。由 L'Hôpital 法则得到第二式。第一式还给出 $\log(2/V(x))\sim x^\alpha$。故

$$
V(x)\log(2/V(x))W(x)\sim\frac1{\alpha^2}x^{2-\alpha-\gamma}.
$$

当 $x\downarrow0$，$V(x)\to1/2$、$W(x)\to0$，因而乘积在零端趋零，而任意内部紧区间上连续且有限。因此上确界有限当且仅当 $2-\alpha-\gamma\le0$，由上一章判据得结论。

特别地，无附加权重的对数 Sobolev 不等式（$\gamma=0$）恰在 $\alpha\ge2$ 时成立。第117章的 Poincaré 判据只涉及 $VW\sim\alpha^{-2}x^{2-2\alpha-\gamma}$，因此无附加权重的 Poincaré 不等式恰在 $\alpha\ge1$ 成立。区间 $1\le\alpha<2$ 展示了谱隙和对数 Sobolev 的区别。即使密度在零点并非二阶可微，上述证明仍只依赖尾部积分，不受零点光滑性影响。

![拉伸指数分布的加权对数 Sobolev 临界权重](assets/figures/ch120-weight-threshold.svg)

图120.1　拉伸指数分布的加权对数 Sobolev 不等式成立当且仅当 γ≥2−α（包含实线边界）。横虚线 γ=0 为无附加权重的情形：1≤α<2 时只有 Poincaré 不等式，α≥2 时对数 Sobolev 不等式也成立。横轴的 α=0 不属于参数域。

## 120.2 幂尾分布的临界幂权重与对数修正

考虑另一对称族 $\rho_\kappa(x)=Z_\kappa^{-1}(1+|x|)^{-\kappa}$，其中 $\kappa>1$。取能量权重 $w=(1+|x|)^\gamma\rho_\kappa$。中位点为零，右半轴有

$$
V(x)=\frac{Z_\kappa^{-1}}{\kappa-1}(1+x)^{1-\kappa},\qquad
W(x)=Z_\kappa\int_0^x(1+t)^{\kappa-\gamma}dt.
$$

若 $\gamma<\kappa+1$，则

$$
W(x)\sim \frac{Z_\kappa}{\kappa+1-\gamma}(1+x)^{\kappa+1-\gamma},
$$

而 $\log(2/V(x))\sim(\kappa-1)\log(1+x)$，故

$$
V(x)\log(2/V(x))W(x)
\sim\frac{(1+x)^{2-\gamma}\log(1+x)}{\kappa+1-\gamma}.
$$

在此情形下，上确界有限当且仅当 $\gamma>2$；边界 $\gamma=2$ 因对数因子而使判据发散。若 $\gamma=\kappa+1$，$W$ 与 $\log(1+x)$ 同阶，乘积为 $O((1+x)^{1-\kappa}\log^2(1+x))$，趋零；若 $\gamma>\kappa+1$，$W$ 有界，尾部乘积同样趋零。因 $\kappa+1>2$，综合三种情形可知，加权对数 Sobolev 不等式恰在 $\gamma>2$ 成立。

为进一步确定临界幂次的对数修正，取

$$
w(x)=(1+|x|)^2\log(e+|x|)^\eta\rho_\kappa(x),\qquad \eta\in\mathbb R.
$$

右半轴倒权积分满足

$$
W(x)\sim\frac{Z_\kappa}{\kappa-1}(1+x)^{\kappa-1}[\log(e+x)]^{-\eta},
$$

将候选函数求导，可得主项 $Z_\kappa(1+x)^{\kappa-2}[\log(e+x)]^{-\eta}$，其余项相对于主项为 $O(1/\log x)$，故候选函数导数与 $W'$ 之比趋一（$\kappa-1>0$ 保证候选函数趋无穷，积分也趋无穷）。于是

$$
V(x)\log(2/V(x))W(x)\sim\frac1{\kappa-1}[\log(1+x)]^{1-\eta}.
$$

故带对数修正的临界二次权重满足判据当且仅当 $\eta\ge1$，包括等号。与拉伸指数分布不同，幂尾分布在临界幂次还需要对数修正。

## 120.3 Beta 分布的对数 Sobolev 不等式

考虑 $(0,1)$ 上的 Beta 密度 $\rho(x)=Z^{-1}x^{a-1}(1-x)^{b-1}$，$a,b>0$，取 $w=\rho$。密度即使在端点趋零或无穷，开区间内仍连续严格正。右端令 $h=1-x\downarrow0$，则 $V_+(x)\asymp h^b$，$\log(2/V_+(x))\asymp |\log h|$。倒密度积分的近端部分由 $\int_h^{h_0} t^{1-b}dt$ 控制，故

$$
W_+(x)\asymp
\begin{cases}
1,&0<b<2,\\
|\log h|,&b=2,\\
h^{2-b},&b>2 .
\end{cases}
$$

三种情形的尾部判据依次为 $O(h^b|\log h|)$、$O(h^2|\log h|^2)$、$O(h^2|\log h|)$，均趋于零。左端用参数 $a$ 作同样分析。所以所有 $a,b>0$ 的 Beta 分布均满足具有有限常数的无附加权重对数 Sobolev 不等式。此结论不需要 $a,b\ge1$ 或势函数的统一严格正曲率下界。

## 120.4 加权内在坐标与 Herbst 集中不等式

设 $\mu(dx)=\rho(x)dx$ 为开区间上的严格正连续概率密度所确定的概率测度，$m$ 为其中位点，且满足第119章的加权对数 Sobolev 不等式，常数 $0<C<\infty$；能量权重为 $w=\omega\rho$，$\omega>0$ 连续。定义内在坐标

$$
r(x)=\int_m^x\frac{du}{\sqrt{\omega(u)}} .
$$

对有界、局部绝对连续函数 $H$，若 $\omega(x)|H'(x)|^2\le1$ 几乎处处，则 $f=e^{\lambda H/2}$ 有界、局部绝对连续，且其加权导数平方积分由 $\lambda^2\int e^{\lambda H}d\mu/4$ 控制，故可代入加权对数 Sobolev 不等式得到

$$
\operatorname{Ent}_\mu(e^{\lambda H})
\le\frac{C\lambda^2}{4}\int e^{\lambda H}d\mu.
$$

有界性保证指数可积。令 $M(\lambda)=\log\int e^{\lambda H}d\mu$，可将不等式写成 $\lambda M'(\lambda)-M(\lambda)\le C\lambda^2/4$。对正 $\lambda$ 积分 $(M(\lambda)/\lambda)'$，使用 $\lim_{\lambda\downarrow0}M(\lambda)/\lambda=\mu H$，得

$$
\log\int e^{\lambda(H-\mu H)}d\mu\le C\lambda^2/4.
$$

同理对 $-H$；对偏差阈值 $t>0$ 应用指数 Markov 不等式，取最优参数 $\lambda=2t/C$，得到

$$
\mu(|H-\mu H|\ge t)\le 2e^{-t^2/C}.
$$

若 $H$ 局部绝对连续、无界但可积，且仍有加权导数界，则截断 $H_j=\max(-j,\min(H,j))$ 保持该导数界，$\mu H_j\to\mu H$，应用 Fatou 引理传递指数矩界，再应用指数 Markov 不等式得同一集中结论。阈值为零时右端等于二，结论仍成立。

对拉伸指数族选择临界权重 $\omega=(1+|x|)^{2-\alpha}$。于是

$$
r(x)=\operatorname{sgn}(x)\frac2\alpha\left[(1+|x|)^{\alpha/2}-1\right],
$$

其平方的增长阶为 $|x|^\alpha$，且 $\omega|r'|^2=1$；由于拉伸指数密度具有任意有限阶矩且关于零对称，$r$ 可积、均值为零。代入 $H=r$ 得 $\mu_\alpha(|r(X)|\ge t)\le2 e^{-t^2/C}$，由 $r$ 为严格递增的奇函数，$\mu_\alpha(|X|\ge R)\le2\exp[-r(R)^2/C]$；当 $R$ 充分大时，由平方增长阶得到具有 $e^{-c |x|^\alpha}$ 的尾概率上界。该结论仅说明临界权重对应的内在坐标满足高斯型集中，不意味着原坐标中无附加权重的对数 Sobolev 不等式成立。

## 120.5 习题

<div data-mb-exercise="ch120-ex01">

求 $\rho(x)=e^{-|x|}/2$ 的右半轴无附加权重的对数 Sobolev 判据，解释为什么 Poincaré 不等式仍成立。

</div>

<div data-mb-exercise="ch120-ex02">

对于 $\alpha=1/2$ 的拉伸指数族，写出使加权对数 Sobolev 不等式成立的临界幂权重，并给出临界的内在坐标及原坐标集中指数。

</div>

<div data-mb-exercise="ch120-ex03">

取 $\kappa=3$ 的幂尾族。比较权重 $(1+|x|)^2$、$(1+|x|)^{5/2}$、$(1+|x|)^2\log(e+|x|)$，判断对应的不等式是否成立，并给出计算依据。

</div>

<div data-mb-exercise="ch120-ex04">

对 Beta$(1/2,3)$ 分布，明确求两端的尾概率及倒密度积分的数量级，验证判据在两端都趋零。

</div>

<div data-mb-exercise="ch120-ex05">

对幂尾族的临界对数权重 $\omega=(1+|x|)^2\log(e+|x|)$，证明 $|r(x)|\sim2\sqrt{\log |x|}$ 当 $|x|\to\infty$，并说明内在高斯集中对应原坐标的幂尾界。

</div>

[本章习题解答](SOLUTIONS.md#第一百二十章)
