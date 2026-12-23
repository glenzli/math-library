# 第十八章　坐标数随样本增长时，怎样同时校准最大的误差

给一台设备做几百项测量，每个方向的样本均值都可能仅仅因噪声而偏高。如果只想给最大的误差一条统一门槛，逐项中心极限定理不够：把这些坐标逐个近似对了，越线的最大者仍可能近似得很差。本章用逐样本替换控制整组最大值，把随机向量换成协方差相同的高斯时，前两阶项不留下误差。然后用同一批数据估计坐标间的协方差并生成高斯乘子。最后一步把随机临界值夹在两个确定的高斯分位数之间，避免把一个只对固定门槛成立的概率界错误套到数据自己挑出的门槛上。

## 一条可计算但不追求最锐的高维近似

设 $V_1,\ldots,V_n\in\mathbb R^p$ 独立同分布，均值 $\mu$，令 $X_i=V_i-\mu$、$\Sigma=\mathbb E[X_iX_i^\top]$。假设各坐标方差为一且 $|X_{ij}|\le B$ 几乎处处，$B\ge1$；允许坐标任意相关，$p$ 可以随 $n$ 变化。记 $S=n^{-1/2}\sum_iX_i$、$Z\sim N(0,\Sigma)$，$\ell=\log(p\vee2)$。

**定理 18.1（逐项替换的最大值近似）。** 在上述假设下，存在数值常数 $C$，使
$$
\sup_t\left|P\!\left(\max_j S_j\le t\right)-P\!\left(\max_jZ_j\le t\right)\right|
\le r_1,\qquad
r_1=\min\!\left(1,C\left[\frac{(B^3+\ell^{3/2})\ell^{7/2}}{\sqrt n}\right]^{1/4}\right).
\tag{18.1}
$$
这里显示的是这一初等替换和统一导数界能给出的范围，不是最优的高维中心极限定理。

**证明。** 取相互独立且独立于原样本的 $Y_i\sim N(0,\Sigma)$。逐一从 $n^{-1/2}\sum_iX_i$ 换成 $n^{-1/2}\sum_iY_i$；每次把剩余项之和记为基点 $W$，它独立于正在替换的两项。用上一章平滑函数 $H_{t,\epsilon}$，在 $W$ 处展开至二阶，两边的一阶项因 $\mathbb E X_i=\mathbb E Y_i=0$ 消去，二阶项因协方差相同消去。沿任一线段的三阶余项绝对值不超过 $C\ell^2\|X_i\|_\infty^3/(n^{3/2}\epsilon^3)$ 或 $Y_i$ 的同式，这是 (17.3) 的坐标绝对和界。对 $n$ 次替换求和，得平滑期望差至多
$$
\frac{C\ell^2}{\sqrt n\,\epsilon^3}\left(B^3+\mathbb E\|Y_i\|_\infty^3\right).
$$
不要求独立坐标，联合界给 $P(\|Y_i\|_\infty>u)\le2p e^{-u^2/2}$。在 $a=\sqrt{2\log(2p)}$ 将三阶矩尾积分切成两段：前段至多 $a^3$，后段用 $\int_a^\infty u^2e^{-u^2/2}\,du=a e^{-a^2/2}+\int_a^\infty e^{-u^2/2}\,du$，给 $C(a+a^{-1})$ 的界，所以整体为 $C\ell^{3/2}$。按 [上一章的门槛夹逼与反集中](17_gaussian_max_comparison_and_anti_concentration.md) 换回最大值事件，再增加 $C\epsilon\sqrt\ell$。取 $\epsilon=[(B^3+\ell^{3/2})\ell^{3/2}/\sqrt n]^{1/4}$ 平衡两项，得到 (18.1)。

## 用同批数据构造条件高斯核

令 $\xi_i$ 独立标准正态，且独立于数据。观察到同一批 $V_i$ 后，生成
$$
S^\star=\frac1{\sqrt n}\sum_i\xi_i(V_i-\overline V).
$$
条件于数据它是精确的高斯向量，协方差 $\widehat\Sigma=n^{-1}\sum_i(V_i-\overline V)(V_i-\overline V)^\top$，不是 $\Sigma$，也不必满秩。中心化使算法不需要知道真实均值；在理论上分解得到 $\widehat\Sigma=n^{-1}\sum_iX_iX_i^\top-\overline X\overline X^\top$，故和总体比较时还需计入后面那项。

**命题 18.2（逐项协方差误差与条件临界值）。** 对 $0<\delta<1$，置 $\Lambda=\log(4p^2/\delta)$ 与
$$
D_\delta=B^2\sqrt{2\Lambda/n}+2B^2\Lambda/n .
$$
以至少 $1-\delta$ 的概率，$\max_{j,k}|\widehat\Sigma_{jk}-\Sigma_{jk}|\le D_\delta$，且
$$
\sup_t|P(\max_j S_j^\star\le t\mid V_1,\ldots,V_n)-P(M_Z\le t)|
 \le r_2,\qquad r_2=\min(1,C D_\delta^{1/3}\ell^{2/3}).
\tag{18.2}
$$

**证明。** 每个积 $X_{ij}X_{ik}$ 位于 $[-B^2,B^2]$。Hoeffding 给其样本均值偏离期望超过 $B^2\sqrt{2\Lambda/n}$ 的概率不超过 $2e^{-\Lambda}$，对 $p^2$ 项并起来使失败概率至多 $\delta/2$。每列中心均值同理超过 $B\sqrt{2\Lambda/n}$ 的概率至多 $2e^{-\Lambda}$，对 $p$ 项并起来也至多 $\delta/2$。后一事件控制中心化产生的积项，故有 $D_\delta$。把上一章定理 17.3 逐数据条件应用于协方差为 $\widehat\Sigma$ 的向量，就得到 (18.2)。

## 随机分位数的覆盖，必须再跨一步

**推论 18.3（同时单侧误差门槛）。** 给定 $0<\alpha<1$，记 $q^\star$ 为数据条件下 $\max_j S_j^\star$ 的 $1-\alpha$ 分位数（左端定义）。若 $r_2<\min(\alpha,1-\alpha)$，有
$$
\left|P\!\left(\mu_j\ge\overline V_j-q^\star/\sqrt n\text{ for all }j\right)-(1-\alpha)\right|
 \le r_1+r_2+\delta .
\tag{18.3}
$$

**证明。** 令 $q_Z(u)=\inf\{t:P(M_Z\le t)\ge u\}$。参考分布连续（任一坐标都没有原子），故在这些分位数处恰好达到所给水平。在 (18.2) 成立的数据事件上，令 $u=1-\alpha$，有 $q_Z(u-r_2)\le q^\star\le q_Z(u+r_2)$：在右端点条件分布函数不小于 $u$，而在左端点以下它小于 $u$。同时覆盖事件就是 $\max_j S_j\le q^\star$。把它夹在两个确定门槛之间，再给坏数据事件留出概率 $\delta$；最后用 (18.1) 分别比较确定门槛两侧的概率，得到 (18.3)。这一步没有假设样本最大值与随机临界值独立，也不需要条件乘子分布本身无原子。

例如 $B$ 有界、$\log p=o(n^{1/10})$，并取 $\delta=n^{-2}$，就足以让这里的两种误差一起趋零。门槛对同一批均值方向同时生效；若需要双侧，可把原向量和它的负向量一起列作 $2p$ 个方向。证明已允许这样的奇异相关，不需要另假设它们独立。

## 习题

<div data-mb-exercise="ch18-ex01">

写出一次 Lindeberg 替换中条件于剩余项 $W$ 的二阶展开。明确指出哪两个矩条件杀掉哪两项；若两个均值是零但协方差不同，还会剩下怎样的一项？

</div>

<div data-mb-exercise="ch18-ex02">

设每条 $X_i$ 的全部坐标都等于同一个公平的 $\pm1$ 符号，不同样本独立。求 $\max_j S_j$ 的精确有限样本表达，并写出对应的高斯最大值。若 $n=4$，求二者在门槛零处的分布函数之差，说明即使坐标再多也没有真的增加独立比较次数。

</div>

<div data-mb-exercise="ch18-ex03">

样本向量是 $(-1,0),(1,1),(1,-1)$。求中心化的乘子条件协方差，并算若省略 $\overline V$ 会得到什么；指出差的是哪一项而不是哪个神秘的「自由度」因子。

</div>

<div data-mb-exercise="ch18-ex04">

用假定的误差 $r_1=0.02,r_2=0.01,\delta=0.01$ 给名义 $95\%$ 同时覆盖写出严格上下界。若条件临界值和样本最大值相关，哪一步仍然有效？

</div>

<div data-mb-exercise="ch18-ex05">

设 $B$ 保持有界、$\log p\asymp n^\kappa$ 且 $\kappa>0$，选择 $\delta=n^{-2}$。分别从 (18.1)、(18.2) 算误差趋零的充分范围，并比较本章论证里哪一环更早成为约束。

</div>

## 延伸阅读

[Victor Chernozhukov、Denis Chetverikov 和 Kengo Kato, *Gaussian approximations and multiplier bootstrap for maxima of sums of high-dimensional random vectors*](https://arxiv.org/abs/1212.6906) 给出了更深入的高维比较与乘子理论；本章的有界、单位边际方差条件及初等速率不代表该理论的边界。
