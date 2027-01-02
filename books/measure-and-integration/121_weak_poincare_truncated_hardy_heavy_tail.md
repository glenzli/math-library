# 第一百二十一章　弱 Poincaré 不等式的分位数截断 Hardy 判据

普通 Poincaré 不等式以固定能量系数控制全部方差。对于幂尾或较慢的拉伸指数密度，上一批章节已经看到普通谱隙可以失败。但这不意味着方差和能量完全没有关系：只要允许一个由函数振幅控制的小误差，就可以忽略少量尾概率，获得随误差变化的弱 Poincaré 常数。本章从一维两权 Hardy 不等式推出该常数的双侧量级。

## 121.1 弱 Poincaré 准则

设 $\mu(dx)=\rho(x)dx$ 为开区间 $(a,b)$ 上概率，$\rho$ 连续且严格正，中位点 $m$ 唯一。对有界局部绝对连续实函数定义振幅

$$
\operatorname{Osc}(f)=\operatorname*{ess\,sup}_{\mu}f-\operatorname*{ess\,inf}_{\mu}f .
$$

令能量 $\mathcal E(f)=\int|f'|^2d\mu$。对 $\varepsilon>0$，记 $\beta_*(\varepsilon)$ 为最小非负常数使

$$
\operatorname{Var}_\mu f\le
\beta_*(\varepsilon)\mathcal E(f)+\varepsilon\operatorname{Osc}(f)^2
$$

对所有有界局部绝对连续、有限能量函数成立。这个最小值等价于对非恒定测试的 $(\operatorname{Var}f-\varepsilon\operatorname{Osc}^2)/\mathcal E(f)$ 正部取上确界（有限能量零的局部绝对连续函数必常值）。因方差不超过振幅平方的 $1/4$（选择最大最小值的中点作常数中心即可），$\varepsilon\ge1/4$ 时可取零。我们关注 $\varepsilon\downarrow0$ 的行为。

设右半区 $V_+(x)=\mu([x,b))$、$W_+(x)=\int_m^x\rho(t)^{-1}dt$，左半区类似定义 $V_-(x)=\mu((a,x])$、$W_-(x)=\int_x^m\rho(t)^{-1}dt$。对 $0<v<1/2$ 定义截断准则

$$
H(v)=\max\left\{
\sup_{\substack{x>m\\V_+(x)\ge v}}V_+(x)W_+(x),
\sup_{\substack{x<m\\V_-(x)\ge v}}V_-(x)W_-(x)
\right\}.
$$

每个固定 $v>0$ 的取值区域为紧的半区截断（含中位点取极限 $W_\pm=0$），因此 $H(v)<\infty$。

## 121.2 双侧分位 Hardy 判据

**定理。** 对 $0<\varepsilon<1/8$，有

$$
\frac14 H(4\varepsilon)\le\beta_*(\varepsilon)\le4 H(\varepsilon/2).
$$

因此在这一维正连续密度设定下，任意正误差都允许有限弱 Poincaré 常数。若 $H(v)$ 随 $v\downarrow0$ 无界，则普通谱隙失败，但弱准则仍提供可计算的替代尺度。

**证明上界。** 选左右截断点 $a_\varepsilon<m<b_\varepsilon$，分别满足左外尾质量和右外尾质量为 $\varepsilon/2$。由于密度严格正且连续，两个分位点存在唯一。令 $g=f-f(m)$，则 $\operatorname{Var}f\le\int g^2d\mu$。连续代表的值位于其本质上下界之间（若超出，则某开区间内超出而有正质量），所以 $|g|\le\operatorname{Osc}(f)$，两侧尾部贡献总计至多 $\varepsilon\operatorname{Osc}(f)^2$。

在中心右半区 $(m,b_\varepsilon)$ 应用第117章两权 Hardy 上界，导数值域权均取 $\rho$。该区间的尾积分是 $\int_x^{b_\varepsilon}\rho$, 不超过 $V_+(x)$，且这里 $V_+(x)\ge\varepsilon/2$，所以 Hardy 常数不超过 $4H(\varepsilon/2)$。左半区取反射后同理。左右中心能量是原总能量的子积分，相加即给上界。

**证明下界。** 固定右侧点 $x>m$，令 $f_x$ 在左半区为零，右半区定义为

$$
f_x(y)=\frac{W_+(\min(y,x))}{W_+(x)}.
$$

函数值在 $[0,1]$，振幅恰为一；尾部达到一。导数能量为 $1/W_+(x)$。由 $\mu(f_x\ne0)\le1/2$ 及 Cauchy–Schwarz，

$$
(\mu f_x)^2\le\tfrac12\mu(f_x^2),\qquad
\operatorname{Var}_\mu f_x\ge\tfrac12\mu(f_x^2)\ge\tfrac12 V_+(x).
$$

若 $V_+(x)\ge4\varepsilon$，将测试函数代入弱准则得到

$$
\beta_*(\varepsilon)\ge W_+(x)(V_+(x)/2-\varepsilon)
\ge\frac14 W_+(x)V_+(x).
$$

在右半区取上确界，再对左半区用反射测试，即得下界。定理证毕。

这一证明明确说明弱不等式为何只适用于有界振幅类。对一般无界函数，无法将外尾误差简单控制为某个固定小质量乘振幅的有限数值。

## 121.3 幂尾的精确弱常数阶

设 $\rho_\kappa(x)=Z_\kappa^{-1}(1+|x|)^{-\kappa}$，$\kappa>1$。归一化 $Z_\kappa=2/(\kappa-1)$，中位点为零，右半轴有

$$
V(x)=\tfrac12(1+x)^{1-\kappa},
\qquad W(x)=\frac{Z_\kappa}{\kappa+1}[(1+x)^{\kappa+1}-1].
$$

乘积为

$$
V(x)W(x)=\frac{(1+x)^2-(1+x)^{1-\kappa}}{(\kappa-1)(\kappa+1)}.
$$

该函数随 $x\ge0$ 严格增加至无穷。设 $V(x_v)=v$，则 $1+x_v=(2v)^{-1/(\kappa-1)}$。因此

$$
H(v)=\frac{(2v)^{-2/(\kappa-1)}-2v}{(\kappa-1)(\kappa+1)}
\asymp_\kappa v^{-2/(\kappa-1)}
$$

当 $v\downarrow0$。用定理在 $4\varepsilon$ 和 $\varepsilon/2$ 的两个界，得

$$
\beta_*(\varepsilon)\asymp_\kappa \varepsilon^{-2/(\kappa-1)}.
$$

所以尾越重（$\kappa$ 越接近 $1$），为使尾误差很小付出的能量系数就越大。

## 121.4 慢拉伸指数尾的弱常数

考虑 $\rho_\alpha(x)=Z_\alpha^{-1}e^{-|x|^\alpha}$ 且 $0<\alpha<1$。第120章计算给

$$
V(x)W(x)\sim\alpha^{-2}x^{2-2\alpha},\qquad
\log(1/V(x))\sim x^\alpha.
$$

当 $v\downarrow0$，右分位点 $x_v\to\infty$，有 $x_v\sim[\log(1/v)]^{1/\alpha}$。虽然不必证明积函数全轴严格单调，它在大 $x$ 与增函数 $x^{2-2\alpha}$ 双侧同阶，而在其余紧区间有界。因此上确界 $H(v)$ 与 $x_v^{2-2\alpha}$ 同阶：下界代入 $x_v$，上界用 $x\le x_v$ 与积函数的相应上界。由对称性，这同时控制两侧。所以

$$
\beta_*(\varepsilon)\asymp_\alpha
[\log(1/\varepsilon)]^{2(1-\alpha)/\alpha}.
$$

这一弱常数比幂尾密度的幂次发散慢，却仍发散。例如 $\alpha=1/2$ 时为 $\log^2(1/\varepsilon)$。当 $\alpha\ge1$，已有普通 Poincaré 判据给有限谱隙，可以把弱常数统一控制于普通常数；不需要在弱谱隙公式中直接令指数参数跨越适用范围。

## 习题

<div data-mb-exercise="ch121-ex01">

证明对有界函数 $\operatorname{Var} f\le\operatorname{Osc}(f)^2/4$，并给出取等号的两点分布例子。

</div>

<div data-mb-exercise="ch121-ex02">

使左、右外尾分别取质量 $\varepsilon_-,\varepsilon_+>0$，和为 $\varepsilon$。推出弱 Poincaré 常数相应的非对称截断上界；说明何时可选择不同的分配。

</div>

<div data-mb-exercise="ch121-ex03">

核对第2节下界试验函数的能量、尾部值及方差下界，解释为什么归一化到振幅一对于弱准则重要。

</div>

<div data-mb-exercise="ch121-ex04">

对 $\kappa=2$ 的幂尾族，计算 $H(v)$ 的精确表达并写出弱常数的量级；若 $\kappa=5$，对应指数是什么？

</div>

<div data-mb-exercise="ch121-ex05">

设 $\beta_*(\varepsilon)$ 在 $\varepsilon\downarrow0$ 时有界。证明普通 Poincaré 不等式成立于有界局部绝对连续函数，并推广到所有有限能量、平方可积的局部绝对连续函数。

</div>

[本章习题解答](SOLUTIONS.md#第一百二十一章)
