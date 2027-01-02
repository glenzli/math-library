# 第一百二十一章　弱 Poincaré 不等式的分位数截断 Hardy 判据

对于某些重尾分布，普通 Poincaré 不等式不成立。弱 Poincaré 不等式在梯度能量之外引入由函数振幅控制的误差项，从而允许放宽对小概率尾区的估计，并使能量系数依赖误差参数。本章利用一维双权 Hardy 不等式，证明分位数截断判据及最优弱 Poincaré 系数的双侧估计。

## 121.1 弱 Poincaré 不等式与最优系数

设 $\mu(dx)=\rho(x)dx$ 为开区间 $(a,b)$ 上的概率测度，$\rho$ 连续且严格正，中位点 $m$ 唯一。对有界、局部绝对连续的实值函数定义振幅

$$
\operatorname{Osc}(f)=\operatorname*{ess\,sup}_{\mu}f-\operatorname*{ess\,inf}_{\mu}f .
$$

令能量 $\mathcal E(f)=\int|f'|^2d\mu$。对 $\varepsilon>0$，记 $\beta_*(\varepsilon)$ 为使下列不等式成立的最小非负常数（不存在有限常数时定义为正无穷）：

$$
\operatorname{Var}_\mu f\le
\beta_*(\varepsilon)\mathcal E(f)+\varepsilon\operatorname{Osc}(f)^2
$$

对所有有界局部绝对连续、有限能量函数成立。该最优系数等于对非零能量测试函数的 $(\operatorname{Var}f-\varepsilon\operatorname{Osc}^2)/\mathcal E(f)$ 正部取上确界（能量有限且为零的局部绝对连续函数必常值）。因方差不超过振幅平方的 $1/4$（取函数本质上下确界的中点作为中心），$\varepsilon\ge1/4$ 时可取零。下文研究 $\varepsilon\downarrow0$ 的行为。

设右半区 $V_+(x)=\mu([x,b))$、$W_+(x)=\int_m^x\rho(t)^{-1}dt$，左半区类似定义 $V_-(x)=\mu((a,x])$、$W_-(x)=\int_x^m\rho(t)^{-1}dt$。对 $0<v<1/2$ 定义截断判据系数

$$
H(v)=\max\left\{
\sup_{\substack{x>m\\V_+(x)\ge v}}V_+(x)W_+(x),
\sup_{\substack{x<m\\V_-(x)\ge v}}V_-(x)W_-(x)
\right\}.
$$

对每个固定 $0<v<1/2$ 所定义的取值区域的闭包为相应半区的紧子区间（在中位点连续延拓取值 $W_\pm=0$），因此 $H(v)<\infty$。

## 121.2 双侧分位数截断 Hardy 判据

**定理。** 对 $0<\varepsilon<1/8$，有

$$
\frac14 H(4\varepsilon)\le\beta_*(\varepsilon)\le4 H(\varepsilon/2).
$$

因此在这一维正连续密度设定下，任意正误差都存在有限的弱 Poincaré 系数（对 $0<\varepsilon<1/8$ 由定理，对更大的参数利用误差项随参数增大而不减）。若 $H(v)$ 随 $v\downarrow0$ 无界，则下界表明弱系数不可能统一有界，从而不存在有限的普通 Poincaré 常数，但弱 Poincaré 不等式仍成立。

**证明上界。** 选左右截断点 $a_\varepsilon<m<b_\varepsilon$，分别满足左外尾质量和右外尾质量为 $\varepsilon/2$。由于密度严格正且连续，两个分位点存在且唯一。令 $g=f-f(m)$，则 $\operatorname{Var}f\le\int g^2d\mu$。连续代表的值位于其本质上下界之间（否则在某个具有正测度的开区间上超出本质界），所以 $|g|\le\operatorname{Osc}(f)$，两侧外尾区的积分之和至多 $\varepsilon\operatorname{Osc}(f)^2$。

因 $f$ 局部绝对连续，$g$ 在包含 $m$ 的紧区间上绝对连续且 $g(m)=0$，故在中心右半区 $(m,b_\varepsilon)$ 应用第117章双权 Hardy 不等式，导数能量权与函数积分权均取 $\rho$。该区间的尾积分为 $\int_x^{b_\varepsilon}\rho$, 不超过 $V_+(x)$，且这里 $V_+(x)\ge\varepsilon/2$，故 Hardy 常数不超过 $4H(\varepsilon/2)$。左半区作坐标反射后同理。两侧中心区的导数能量之和不超过总能量，由此得到上界。

**证明下界。** 固定右侧点 $x>m$，令 $f_x$ 在左半区为零，右半区定义为

$$
f_x(y)=\frac{W_+(\min(y,x))}{W_+(x)}.
$$

函数值在 $[0,1]$，振幅等于一，外尾区恒取一。在 $m<y<x$ 上导数为 $1/(\rho(y)W_+(x))$，其余几乎处处为零，故导数能量为 $1/W_+(x)$。由 $\mu(f_x\ne0)\le1/2$ 与 Cauchy–Schwarz 不等式，

$$
(\mu f_x)^2\le\tfrac12\mu(f_x^2),\qquad
\operatorname{Var}_\mu f_x\ge\tfrac12\mu(f_x^2)\ge\tfrac12 V_+(x).
$$

若 $V_+(x)\ge4\varepsilon$，将测试函数代入弱 Poincaré 不等式得到

$$
\beta_*(\varepsilon)\ge W_+(x)(V_+(x)/2-\varepsilon)
\ge\frac14 W_+(x)V_+(x).
$$

在右半区取上确界，再对左半区用反射测试，即得下界。定理证毕。

上述证明使用有界振幅条件控制截断区间外的积分。对于无界函数，单凭外尾区概率质量小，不能按同一方法得到有限的振幅误差。

## 121.3 幂尾分布的最优弱 Poincaré 系数

设 $\rho_\kappa(x)=Z_\kappa^{-1}(1+|x|)^{-\kappa}$，$\kappa>1$。归一化常数为 $Z_\kappa=2/(\kappa-1)$，中位点为零，右半轴有

$$
V(x)=\tfrac12(1+x)^{1-\kappa},
\qquad W(x)=\frac{Z_\kappa}{\kappa+1}[(1+x)^{\kappa+1}-1].
$$

乘积为

$$
V(x)W(x)=\frac{(1+x)^2-(1+x)^{1-\kappa}}{(\kappa-1)(\kappa+1)}.
$$

该乘积函数在 $x\ge0$ 的导数为 $[2(1+x)+(\kappa-1)(1+x)^{-\kappa}]/[(\kappa-1)(\kappa+1)]>0$，且趋于无穷。对 $0<v<1/2$ 设唯一的 $x_v>0$ 满足 $V(x_v)=v$，则 $1+x_v=(2v)^{-1/(\kappa-1)}$。因此

$$
H(v)=\frac{(2v)^{-2/(\kappa-1)}-2v}{(\kappa-1)(\kappa+1)}
\asymp_\kappa v^{-2/(\kappa-1)}
$$

当 $v\downarrow0$。应用定理中参数为 $4\varepsilon$ 和 $\varepsilon/2$ 的双侧估计，得

$$
\beta_*(\varepsilon)\asymp_\kappa \varepsilon^{-2/(\kappa-1)}.
$$

所以幂尾的衰减越慢（$\kappa$ 越接近 $1$），弱 Poincaré 系数随误差趋零的发散幂次越大。

![幂尾族的精确截断 Hardy 系数](assets/figures/ch121-power-tail-hardy.svg)

图121.1　取 κ=2 和 κ=5。双对数坐标上的实线为精确截断系数 H(v)，虚线为相应渐近主项，斜率反映发散幂次分别为 2 和 1/2。最优弱 Poincaré 系数由双侧判据与 H 的缩放参数比较，不是该图中的精确函数。

## 121.4 拉伸指数分布的最优弱 Poincaré 系数

考虑 $\rho_\alpha(x)=Z_\alpha^{-1}e^{-|x|^\alpha}$ 且 $0<\alpha<1$。第120章的计算给出

$$
V(x)W(x)\sim\alpha^{-2}x^{2-2\alpha},\qquad
\log(1/V(x))\sim x^\alpha.
$$

当 $v\downarrow0$，右分位点 $x_v\to\infty$，有 $x_v\sim[\log(1/v)]^{1/\alpha}$。无须要求该乘积函数在整个半轴上严格单调：当 $x$ 充分大时，它与单调递增函数 $x^{2-2\alpha}$ 同阶，而在其余紧区间有界。因此上确界 $H(v)$ 与 $x_v^{2-2\alpha}$ 同阶：下界取 $x_v$ 处的值；上界为紧区间上一致常数与 $x_v^{2-2\alpha}$ 的常数倍之和（当 $v$ 充分小时 $x_v$ 已趋于无穷）。由对称性，两半区的估计相同。所以

$$
\beta_*(\varepsilon)\asymp_\alpha
[\log(1/\varepsilon)]^{2(1-\alpha)/\alpha}.
$$

该最优弱 Poincaré 系数仍趋于无穷，但其增长慢于任何正幂次的发散速率。例如 $\alpha=1/2$ 时为 $\log^2(1/\varepsilon)$。当 $\alpha\ge1$，由普通 Poincaré 判据可知存在正谱隙，可以用普通 Poincaré 常数统一控制弱 Poincaré 系数。

## 121.5 习题

<div data-mb-exercise="ch121-ex01">

证明对有界函数 $\operatorname{Var} f\le\operatorname{Osc}(f)^2/4$，并给出取等号的两点分布例子。

</div>

<div data-mb-exercise="ch121-ex02">

设左、右外尾的概率质量分别为 $0<\varepsilon_-,\varepsilon_+<1/2$，其和为 $\varepsilon$。推出弱 Poincaré 常数相应的非对称截断上界；讨论非对称尾部条件下的误差分配。

</div>

<div data-mb-exercise="ch121-ex03">

计算第121.2节下界证明中测试函数的能量、尾区取值及方差下界，解释单位振幅归一化在弱 Poincaré 不等式中的作用。

</div>

<div data-mb-exercise="ch121-ex04">

对 $\kappa=2$ 的幂尾族，计算 $H(v)$ 的精确表达式并确定最优弱 Poincaré 系数的渐近阶；若 $\kappa=5$，求对应的发散指数。

</div>

<div data-mb-exercise="ch121-ex05">

设 $\beta_*(\varepsilon)$ 在 $\varepsilon\downarrow0$ 时有界。证明普通 Poincaré 不等式对有界、有限能量的局部绝对连续函数成立，并推广到所有有限能量、平方可积的局部绝对连续函数。

</div>

[本章习题解答](SOLUTIONS.md#第一百二十一章)
