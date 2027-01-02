# 第二十八章　有限 Clark 测度与圆周纤维

非常数有限 Blaschke 积 $B$ 在单位圆周上取单位模值。给定目标值 $\alpha$，研究其圆周原像及相应的辐角导数。原像点不必等距，辐角导数也不必相同；例如纯幂积的纤维等距且各点导数相同。本章利用第 22 章的 Herglotz 表示构造相应的正测度，其原子位于这些原像点，质量为辐角导数的倒数。

## 28.1　Clark 测度与原子质量公式

记 $\mathbb T=\partial\mathbb D$。设 $B$ 是非常数的内函数；本章的有限维结论将另加有限 Blaschke 积的条件。固定 $\alpha\in\mathbb T$，定义
$$
H_\alpha(z)=\frac{\alpha+B(z)}{\alpha-B(z)},\qquad
\operatorname{Re}H_\alpha(z)=\frac{1-|B(z)|^2}{|\alpha-B(z)|^2}.
$$
最大模原理保证分母在盘内不为零，实部严格为正。按照 [第 22 章](22_herglotz_measures_and_singular_inner_functions.md) 的约定，$H_\alpha$ 唯一确定有限正测度 $\mu_\alpha$：
$$
H_\alpha(z)=i\operatorname{Im}H_\alpha(0)+
 \int_{\mathbb T}\frac{\zeta+z}{\zeta-z}\,d\mu_\alpha(\zeta),
\qquad
\mu_\alpha(\mathbb T)=\frac{1-|B(0)|^2}{|\alpha-B(0)|^2}.
\tag{28.1}
$$
称 $\mu_\alpha$ 为该参数对应的 **Clark 测度**。特别地，$B(0)=0$ 时每个 $\mu_\alpha$ 都是概率测度；不满足这一归一化条件时，总质量一般依赖于 $\alpha$。

**引理 28.1（径向极限与原子质量）。** 若 $H$ 有式（28.1）这种表示，$\xi\in\mathbb T$，则
$$
\mu(\{\xi\})=\lim_{r\uparrow1}\frac{1-r}{1+r}\operatorname{Re}H(r\xi).
\tag{28.2}
$$
**证明。** 乘上 $(1-r)/(1+r)$ 后，Poisson 核在积分中变成 $(1-r)^2/|\zeta-r\xi|^2$。它在 $\zeta=\xi$ 恒为一，在其余点趋零，且处处介于零和一之间。对有限测度用控制收敛定理即可。

因此原子质量取决于 $H$ 在边界的径向增长率，而不仅取决于其是否发散，具体由式（28.2）给出。若 $B$ 可通过一段圆周作全纯延拓，且 $B(\xi)=\alpha$、$D=\xi B'(\xi)/\alpha>0$，则 Taylor 展开给出 $H_\alpha(r\xi)=2/(D(1-r))+O(1)$；该点的原子质量为 $1/D$。若 $B(\xi)\ne\alpha$ 且存在上述延拓，则 $H_\alpha$ 在 $\xi$ 的邻域内有界，故该点不是原子。

## 28.2　有限 Clark 测度的原子表示

**定理 28.2（有限积的 Clark 测度）。** 设
$$
B(z)=\gamma\prod_{j=1}^n\frac{z-a_j}{1-\bar a_j z},
\qquad |\gamma|=1,\quad a_j\in\mathbb D,\quad n\ge1,
$$
允许零点重复。对每个 $\alpha\in\mathbb T$，方程 $B(\zeta)=\alpha$ 在 $\mathbb T$ 上恰有 $n$ 个互异解 $\zeta_j$。并且
$$
D_B(\zeta)=\frac{\zeta B'(\zeta)}{B(\zeta)}
 =\sum_{j=1}^n\frac{1-|a_j|^2}{|\zeta-a_j|^2}
 =|B'(\zeta)|,\qquad
\mu_\alpha=\sum_{B(\zeta)=\alpha}\frac{\delta_\zeta}{D_B(\zeta)}.
\tag{28.3}
$$
这里 $\delta_\zeta$ 是在 $\zeta$ 的单位点质量。

**证明。** 对单个因子取对数导数再乘以 $\zeta$，利用 $|\zeta|=1$ 将分母写为 $\zeta|\zeta-a_j|^2$，即得式（28.3）中各项均为正。若 $B(e^{it})=e^{i\varphi(t)}$，选择沿一整周连续的辐角函数，则 $\varphi'(t)=D_B(e^{it})>0$。每个加数都是以 $a_j$ 为中心的 Poisson 核，其整周积分为 $2\pi$，因此 $\varphi$ 在一个整周内恰好增加 $2\pi n$。任给 $\alpha$，在一个半开周期区间内恰有 $n$ 个对应的参数值，且每处导数均不为零。因为 $|\zeta|=|B(\zeta)|=1$，故 $D_B=|B'|$。

由引理已得到这些原子的质量。为排除剩余测度，设 $w_j=1/D_B(\zeta_j)$，从 $H_\alpha$ 减去 $\sum_j w_j(\zeta_j+z)/(\zeta_j-z)$。在 $\zeta_j$，前者的留数是 $-2\alpha/B'(\zeta_j)$，后者是 $-2w_j\zeta_j$，两者相同，故所得差在闭盘的某个邻域内全纯。在圆周的非纤维点，两部分均为纯虚值；由连续性知差的实部在全圆周上为零。由调和函数的最大值原理，差的实部在盘内恒为零，故差为纯虚常数。最后应用 Herglotz 表示的唯一性。

将 $z=0$ 代入或将表示式微分，立刻得到两条便于计算的核对式：
$$
\sum_j w_j=\frac{1-|B(0)|^2}{|\alpha-B(0)|^2},\qquad
\sum_j w_j\bar\zeta_j=\frac{\bar\alpha B'(0)}{(1-\bar\alpha B(0))^2}.
\tag{28.4}
$$
第一式不要求每个权都等于 $1/n$。例如 $B(z)=z(z-a)/(1-az)$、$0<a<1$、$\alpha=1$ 时，纤维节点为 $1,-1$，相应权重分别为 $(1-a)/2,(1+a)/2$。前者对应的辐角导数较大，故原子质量较小。

## 28.3　有限 Blaschke 积的逆构造

**命题 28.3（带原点归一化的逆构造）。** 给定互异 $\zeta_1,\ldots,\zeta_n\in\mathbb T$ 和 $w_j>0$、$\sum_j w_j=1$，固定 $\alpha\in\mathbb T$，令
$$
H(z)=\sum_{j=1}^n w_j\frac{\zeta_j+z}{\zeta_j-z},\qquad
B(z)=\alpha\frac{H(z)-1}{H(z)+1}.
\tag{28.5}
$$
则 $B$ 是次数 $n$ 的有限 Blaschke 积，$B(0)=0$，其 $\alpha$ 纤维就是给定节点，Clark 测度就是给定离散测度。在 $B(0)=0$ 的规范下，这是唯一的解。

**证明。** $H$ 的实部在盘内严格大于零，故 $B$ 全纯且 $|B|<1$。在圆周的非节点处，$H$ 为纯虚数，因而 $H+1\ne0$ 且 $|B|=1$。在节点处写成 $B=\alpha(1-2/(H+1))$，函数 $1/(H+1)$ 因 $H$ 具有简单极点而可全纯延拓并取零值。因此 $B$ 在闭盘的某个邻域内全纯，且在整个圆周上具有单位模。将其除以盘内全部零点对应的 Blaschke 因子后，所得函数及其倒数均在闭盘上全纯，圆周模均为一。由最大模原理知余因子为模一常数，故 $B$ 是有限积。在非节点处，$B$ 不能等于 $\alpha$；在节点处确实等于 $\alpha$，故由定理 28.2 知其次数为 $n$。式（28.5）和 $H(0)=1$ 给出 $B(0)=0$ 及指定的测度。唯一性来自 $B(0)=0$ 将 $H(0)=1$ 唯一确定，从而固定了式（28.1）中的纯虚常数。

下一章将利用这些纤维节点及权重构造模型空间的正交规范基。应区分一般内函数与有限 Blaschke 积：式（28.1）和原子质量公式适用于一般内函数，但有限纤维计数和有限求和表示仅在本章相应的有限积假设下成立。

## 习题

[本章习题解答](SOLUTIONS.md#第二十八章)

<div data-mb-exercise="ch28-ex01">

**练习 28.1。** 取 $B(z)=\gamma z^n$，其中 $n$ 是正整数、$|\gamma|=1$。写出 $\mu_\alpha$ 的所有节点、权与总质量，并用几何级数直接核对式（28.1）。

</div>

<div data-mb-exercise="ch28-ex02">

**练习 28.2。** 对圆盘自同构 $B(z)=(z-a)/(1-\bar a z)$，求 $\mu_\alpha$，并对 $0<a<1$ 比较 $\alpha=1$ 与 $\alpha=-1$ 的总质量。

</div>

<div data-mb-exercise="ch28-ex03">

**练习 28.3。** 对 $B(z)=z(z-a)/(1-az)$、$0<a<1$，取 $\alpha=1$。先只用式（28.4）求两个权，再用倒导数公式独立核对。

</div>

<div data-mb-exercise="ch28-ex04">

**练习 28.4。** 给定 $0<p<1$ 和 $\mu=p\delta_1+(1-p)\delta_{-1}$，在 $B(0)=0$、$\alpha=1$ 的规范下写出对应的 $B$。求 $p$ 趋于一时的盘内局部一致极限，并解释次数为何可以减少。

</div>

<div data-mb-exercise="ch28-ex05">

**练习 28.5。** 设 $S_t(z)=\exp(-t(1+z)/(1-z))$，$t>0$，取 $\alpha=1$。计算 $\mu_1$ 在 $1$ 与 $-1$ 处的原子质量及总质量。再求圆周上的全部可能原子位置，并解释此时为何不能应用有限型纤维计数。

</div>
