# 第二十八章　圆周纤维与有限 Clark 测度

一个有限 Blaschke 积 $B$ 在盘内有零点，在圆周上却把每个点送到模一的位置。固定圆周目标 $\alpha$，哪些点被送到 $\alpha$？这些点不等距，经过它们时 $B$ 转动的快慢也不同。本章把这组「原像和速度」变成一个正测度：每个原像放一份质量，转得越快，质量越小。第 22 章的 Herglotz 表示给出这件事的精确含义。

## 28.1　把一个边界值变成一个测度

记 $\mathbb T=\partial\mathbb D$。设 $B$ 是非常数的内函数；本章的有限维结论将另加有限 Blaschke 积的条件。固定 $\alpha\in\mathbb T$，定义
$$
H_\alpha(z)=\frac{\alpha+B(z)}{\alpha-B(z)},\qquad
\operatorname{Re}H_\alpha(z)=\frac{1-|B(z)|^2}{|\alpha-B(z)|^2}.
$$
最大模原理保证分母在盘内不为零，实部严格为正。按 [第 22 章](22_herglotz_measures_and_singular_inner_functions.md) 的约定，$H_\alpha$ 唯一确定一个有限正测度 $\mu_\alpha$：
$$
H_\alpha(z)=i\operatorname{Im}H_\alpha(0)+
 \int_{\mathbb T}\frac{\zeta+z}{\zeta-z}\,d\mu_\alpha(\zeta),
\qquad
\mu_\alpha(\mathbb T)=\frac{1-|B(0)|^2}{|\alpha-B(0)|^2}.
\tag{28.1}
$$
称 $\mu_\alpha$ 为这一个参数的 **Clark 测度**。特别地，$B(0)=0$ 时每个 $\mu_\alpha$ 都是概率测度；没有这个归一化时，总质量一般随 $\alpha$ 改变。

**引理 28.1（用径向增长读取原子）。** 若 $H$ 有式（28.1）这种表示，$\xi\in\mathbb T$，则
$$
\mu(\{\xi\})=\lim_{r\uparrow1}\frac{1-r}{1+r}\operatorname{Re}H(r\xi).
\tag{28.2}
$$
**证明。** 乘上 $(1-r)/(1+r)$ 后，Poisson 核在积分中变成 $(1-r)^2/|\zeta-r\xi|^2$。它在 $\zeta=\xi$ 恒为一，在其余点趋零，且处处介于零和一之间。对有限测度用控制收敛定理即可。

因此判定原子不能只看 $H$ 有没有发散，还要看发散是否保留了式（28.2）量级的系数。若 $B$ 穿过一段圆周作全纯延拓，且 $B(\xi)=\alpha$、$D=\xi B'(\xi)/\alpha>0$，则 Taylor 展开给 $H_\alpha(r\xi)=2/(D(1-r))+O(1)$；该点的质量正是 $1/D$。若 $B(\xi)\ne\alpha$ 且有这类延拓，则 $H_\alpha$ 在 $\xi$ 附近有界，那里没有原子。

## 28.2　每个纤维点恰好给一个倒速度权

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

**证明。** 对一个因子的对数导数乘 $\zeta$，用 $|\zeta|=1$ 把分母写成 $\zeta|\zeta-a_j|^2$，即得式（28.3）中的逐项正数。若 $B(e^{it})=e^{i\varphi(t)}$，选择沿一个整周连续的辐角，则 $\varphi'(t)=D_B(e^{it})>0$。每个加数是一个中心在 $a_j$ 的 Poisson 核，其整周积分是 $2\pi$，所以 $\varphi$ 在一个整周恰好增加 $2\pi n$。任给 $\alpha$，在半开的一周里有 $n$ 次经过它，每次导数不为零。因为 $|\zeta|=|B(\zeta)|=1$，$D_B=|B'|$。

引理已算出这些原子。为排除剩余测度，设 $w_j=1/D_B(\zeta_j)$，从 $H_\alpha$ 减去 $\sum_j w_j(\zeta_j+z)/(\zeta_j-z)$。在 $\zeta_j$，前者的留数是 $-2\alpha/B'(\zeta_j)$，后者是 $-2w_j\zeta_j$，两者相同，所以差在闭盘邻域全纯。在圆周的非纤维点，两部分都取纯虚值；实部由连续性在全圆周为零。最大值原理给实部在盘内恒零，故差是纯虚常数。Herglotz 表示的唯一性完成证明。

将 $z=0$ 代入或将表示式微分，立刻得到两条便于计算的核对式：
$$
\sum_j w_j=\frac{1-|B(0)|^2}{|\alpha-B(0)|^2},\qquad
\sum_j w_j\bar\zeta_j=\frac{\bar\alpha B'(0)}{(1-\bar\alpha B(0))^2}.
\tag{28.4}
$$
第一式不是说每个权都等于 $1/n$。比如 $B(z)=z(z-a)/(1-az)$、$0<a<1$、$\alpha=1$，节点是 $1,-1$，权却是 $(1-a)/2,(1+a)/2$。前一个点附近辐角转动较快，分到的质量较少。

## 28.3　从离散权反过来造有限内函数

**命题 28.3（带原点归一化的逆构造）。** 给定互异 $\zeta_1,\ldots,\zeta_n\in\mathbb T$ 和 $w_j>0$、$\sum_j w_j=1$，固定 $\alpha\in\mathbb T$，令
$$
H(z)=\sum_{j=1}^n w_j\frac{\zeta_j+z}{\zeta_j-z},\qquad
B(z)=\alpha\frac{H(z)-1}{H(z)+1}.
\tag{28.5}
$$
则 $B$ 是次数 $n$ 的有限 Blaschke 积，$B(0)=0$，其 $\alpha$ 纤维就是给定节点，Clark 测度就是给定离散测度。在 $B(0)=0$ 的规范下，这是唯一的解。

**证明。** $H$ 的实部在盘内严格大于零，故 $B$ 全纯且 $|B|<1$。在非节点的圆周，$H$ 为纯虚数，因而 $H+1\ne0$ 且 $|B|=1$。节点处写成 $B=\alpha(1-2/(H+1))$，商 $1/(H+1)$ 由于 $H$ 有真正的简单极点而延拓为全纯且取零。于是 $B$ 在闭盘邻域全纯，并在整个圆周为单位模。取走所有盘内零点对应的 Blaschke 因子后，剩下的函数及其倒数均在闭盘全纯，边界均为单位模。最大模原理推出余因子为单位常数，故 $B$ 是有限积。在非节点 $B$ 不能等于 $\alpha$，在节点它确实等于 $\alpha$，所以由定理 28.2 知次数是 $n$。式（28.5）和 $H(0)=1$ 给 $B(0)=0$ 与指定的测度。唯一性则是因为 $B(0)=0$ 固定了 $H(0)=1$，消除了式（28.1）中的纯虚常数。

下一章会把这些原本来自复函数的权，解释为一组正交边界读数的权。在那以前应记住范围：对一般内函数，式（28.1）与原子公式都成立，但有限的纤维计数和有限求和不能直接搬过去。

## 习题

[本章习题解答](SOLUTIONS.md#第二十八章)

<div data-mb-exercise="ch28-ex01">

**练习 28.1。** 取 $B(z)=\gamma z^n$。写出 $\mu_\alpha$ 的所有节点、权与总质量，并用几何级数直接核对式（28.1）。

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

**练习 28.5。** 设 $S_t(z)=\exp(-t(1+z)/(1-z))$，$t>0$，取 $\alpha=1$。计算 $\mu_1$ 在 $1$ 与 $-1$ 的原子质量及总质量。再找出圆周上所有可能有原子的点，说明为何有限型纤维计数不能搬来。

</div>
