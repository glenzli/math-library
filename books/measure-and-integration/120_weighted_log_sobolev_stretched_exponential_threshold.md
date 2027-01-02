# 第一百二十章　加权对数 Sobolev 不等式的临界权重及内在度量集中

上一章的尾部判据能够处理曲率方法不直接适用的密度。本章用它计算拉伸指数、幂尾和 Beta 分布的阈值，并说明引入恰当导数权重后，弱尾分布如何获得其自身尺度上的高斯集中。这些例子的尾部衰减或边界退化方式并不相同，因此需要分别估计权重积分与概率尾部，而不是只套用一个曲率常数。

## 120.1 拉伸指数族的阈值

固定 $\alpha>0$，设实轴上概率密度

$$
\rho_\alpha(x)=Z_\alpha^{-1}e^{-|x|^\alpha},\qquad Z_\alpha=\int_\mathbb R e^{-|x|^\alpha}dx.
$$

它连续且严格正，中位点为零。对任意实数 $\gamma$，令 $w(x)=(1+|x|)^\gamma\rho_\alpha(x)$。我们研究

$$
\operatorname{Ent}_{\mu_\alpha}(f^2)
\le C\int_\mathbb R(1+|x|)^\gamma |f'(x)|^2\,d\mu_\alpha(x).
$$

**定理（锐权重阈值）。** 上式对某个有限 $C$ 成立，当且仅当

$$
\gamma\ge2-\alpha .
$$

**证明。** 由对称性，只需计算右半轴判据。记 $V(x)=\int_x^\infty\rho_\alpha$、$W(x)=\int_0^x w(t)^{-1}dt$。对 $x\to\infty$，有精确等价

$$
V(x)\sim\frac{Z_\alpha^{-1}}{\alpha}x^{1-\alpha}e^{-x^\alpha},
\qquad
W(x)\sim\frac{Z_\alpha}{\alpha}x^{1-\alpha-\gamma}e^{x^\alpha}.
$$

第一式可用 L'Hôpital 法则：分子分母都趋零，分母（去掉 $Z_\alpha^{-1}/\alpha$ 的因子）的导数为 $x^{-\alpha}e^{-x^\alpha}(1-\alpha)-\alpha e^{-x^\alpha}$，导数比趋一。第二式两边趋无穷，候选渐近式的导数为

$$
\frac{Z_\alpha}{\alpha}e^{x^\alpha}\big[(1-\alpha-\gamma)x^{-\alpha-\gamma}+\alpha x^{-\gamma}\big]
\sim Z_\alpha(1+x)^{-\gamma}e^{x^\alpha}=W'(x).
$$

这里 $W\to\infty$ 可由其最终超过任意正定常数的导数看出；候选分母的导数最终为正。L'Hôpital 给第二式。第一式还说明 $\log(2/V(x))\sim x^\alpha$。故

$$
V(x)\log(2/V(x))W(x)\sim\frac1{\alpha^2}x^{2-\alpha-\gamma}.
$$

当 $x\downarrow0$，$V(x)\to1/2$、$W(x)\to0$，中间紧区间内连续且有限。因此上确界有限恰当指数 $2-\alpha-\gamma\le0$，由上一章判据得结论。

特别地，普通无权重不等式（$\gamma=0$）恰在 $\alpha\ge2$ 时成立。上一章的 Poincaré 判据只涉及 $VW\sim\alpha^{-2}x^{2-2\alpha-\gamma}$，因此无权 Poincaré 恰在 $\alpha\ge1$ 成立。区间 $1\le\alpha<2$ 展示了谱隙和对数 Sobolev 的严格差别。即使密度在零点不是二次可微，上述证明仍只依赖尾部积分，不受零点光滑性影响。

## 120.2 幂尾分布的权重阈值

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

在这个情形上确界有限恰当 $\gamma>2$；边界 $\gamma=2$ 因额外的对数仍失败。若 $\gamma=\kappa+1$，$W$ 与 $\log(1+x)$ 同阶，乘积为 $O((1+x)^{1-\kappa}\log^2(1+x))$，趋零；若 $\gamma>\kappa+1$，$W$ 有界，尾部乘积同样趋零。因 $\kappa+1>2$，三种情形综上证明：加权对数 Sobolev 恰在 $\gamma>2$ 成立。

为了更精确看见临界权重，取

$$
w(x)=(1+|x|)^2\log(e+|x|)^\eta\rho_\kappa(x),\qquad \eta\in\mathbb R.
$$

右半轴倒权积分满足

$$
W(x)\sim\frac{Z_\kappa}{\kappa-1}(1+x)^{\kappa-1}[\log(e+x)]^{-\eta},
$$

由候选函数与 $W'$ 的导数比趋一可证（$\kappa-1>0$ 保证候选函数趋无穷，积分也趋无穷）。于是

$$
V(x)\log(2/V(x))W(x)\sim\frac1{\kappa-1}[\log(1+x)]^{1-\eta}.
$$

故临界二次权重补上对数后，阈值恰为 $\eta\ge1$，包括等号。这与拉伸指数在幂次边界可取等号的情形有所不同。

## 120.3 有界区间的端点退化

设概率为 $(0,1)$ 上 Beta 密度 $\rho(x)=Z^{-1}x^{a-1}(1-x)^{b-1}$，$a,b>0$，取 $w=\rho$。密度即使在端点趋零或无穷，开放区间内仍连续严格正。右端令 $h=1-x\downarrow0$，则 $V_+(x)\asymp h^b$，$\log(2/V_+(x))\asymp |\log h|$。倒密度积分的近端部分由 $\int_h^{h_0} t^{1-b}dt$ 控制，故

$$
W_+(x)\asymp
\begin{cases}
1,&0<b<2,\\
|\log h|,&b=2,\\
h^{2-b},&b>2 .
\end{cases}
$$

三种情形的尾部判据依次为 $O(h^b|\log h|)$、$O(h^2|\log h|^2)$、$O(h^2|\log h|)$，都趋零。左端用参数 $a$ 作同样分析。所以所有 $a,b>0$ 的 Beta 分布均有普通对数 Sobolev 常数。此结论不需要 $a,b\ge1$ 或势函数的全局统一正曲率。

## 120.4 权重产生的内在坐标与集中

设一般加权对数 Sobolev 不等式的能量权重为 $w=\omega\rho$，$\omega>0$ 连续。定义内在坐标

$$
r(x)=\int_m^x\frac{du}{\sqrt{\omega(u)}} .
$$

对有界、局部绝对连续函数 $H$，若 $\omega(x)|H'(x)|^2\le1$ 几乎处处，则把 $f=e^{\lambda H/2}$ 代入加权对数 Sobolev，不等式变为

$$
\operatorname{Ent}_\mu(e^{\lambda H})
\le\frac{C\lambda^2}{4}\int e^{\lambda H}d\mu.
$$

有界性保证指数可积。令 $M(\lambda)=\log\int e^{\lambda H}d\mu$，整理为 $\lambda M'(\lambda)-M(\lambda)\le C\lambda^2/4$。对正 $\lambda$ 积分 $(M(\lambda)/\lambda)'$，使用 $\lim_{\lambda\downarrow0}M(\lambda)/\lambda=\mu H$，得

$$
\log\int e^{\lambda(H-\mu H)}d\mu\le C\lambda^2/4.
$$

同理对 $-H$；用指数 Markov 并优化 $\lambda=2t/C$，得到

$$
\mu(|H-\mu H|\ge t)\le 2e^{-t^2/C}.
$$

若 $H$ 非有界但可积，且仍有加权导数界，则截断 $H_j=\max(-j,\min(H,j))$ 保持该导数界，$\mu H_j\to\mu H$，用 Fatou 传递指数矩界，再重复 Markov 得同一集中结论。

对拉伸指数族选择临界权重 $\omega=(1+|x|)^{2-\alpha}$。于是

$$
r(x)=\operatorname{sgn}(x)\frac2\alpha\left[(1+|x|)^{\alpha/2}-1\right],
$$

它平方增长量级为 $|x|^\alpha$，且在对称密度下可积、均值为零。代入 $H=r$ 得 $\mu_\alpha(|r(X)|\ge t)\le2 e^{-t^2/C}$，即在原坐标获得匹配 $e^{-c |x|^\alpha}$ 的尾部幂次。这不是声称原坐标的普通无权对数 Sobolev 必然成立：权重变换改变了允许单位斜率的函数类。临界能量权重正好将原分布的拉伸指数尾转化为内在坐标的高斯尾。

## 习题

<div data-mb-exercise="ch120-ex01">

求 $\rho(x)=e^{-|x|}/2$ 的右半轴普通对数 Sobolev 判据，解释为什么 Poincaré 仍然成立。

</div>

<div data-mb-exercise="ch120-ex02">

对于 $\alpha=1/2$ 的拉伸指数族，写出恰好允许对数 Sobolev 的最小幂次权重，并给出临界的内在坐标及原坐标集中指数。

</div>

<div data-mb-exercise="ch120-ex03">

取 $\kappa=3$ 的幂尾族。比较权重 $(1+|x|)^2$、$(1+|x|)^{5/2}$、$(1+|x|)^2\log(e+|x|)$，判断哪些满足加权对数 Sobolev，并给出计算依据。

</div>

<div data-mb-exercise="ch120-ex04">

对 Beta$(1/2,3)$ 分布，明确求两端的尾概率及倒密度积分的数量级，验证判据在两端都趋零。

</div>

<div data-mb-exercise="ch120-ex05">

对幂尾族的临界对数权重 $\omega=(1+|x|)^2\log(e+|x|)$，证明 $|r(x)|\sim2\sqrt{\log |x|}$ 当 $|x|\to\infty$，并说明内在高斯集中对应原坐标的幂尾界。

</div>

[本章习题解答](SOLUTIONS.md#第一百二十章)
