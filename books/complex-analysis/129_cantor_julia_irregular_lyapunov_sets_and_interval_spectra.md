# 第一百二十九章 Cantor Julia 不规则 Lyapunov 点集及区间极限谱

前两章计算了 Lyapunov 时间平均确实收敛时的水平集维数。还有一些点的平均量会持续在不同值间振荡，使任何单一 Lyapunov 指数乃至 Green 测度的局部维数都不存在。这样的点在自然遍历概率下不典型，但按 Hausdorff 维数衡量可能非常丰富。本章把受控符号块交替拼接，得到给定上下极限的精确维数，并证明整个不规则集合具有与 Julia 集相同的 Hausdorff 维数。

## 129.1 时间平均的极限值集合

沿用第128章设定，记

$$
A_n(\omega)=\frac1n\sum_{j=0}^{n-1}\phi(\sigma^j\omega).
$$

由于 $\phi$ 有界，时间平均序列有界，并且

$$
|A_{n+1}(\omega)-A_n(\omega)|
=\frac{|\phi(\sigma^n\omega)-A_n(\omega)|}{n+1}
\le\frac{2\|\phi\|_\infty}{n+1}.
$$

每个聚点都在 $[a_-,a_+]$：若一子列平均收敛到 $a$，相应经验轨道概率有弱聚点，其不变性由有限首尾相消得到，且 $\phi$ 积分恰为 $a$。

事实上全部聚点构成闭区间

$$
\mathcal L(\omega)=
[\liminf_n A_n(\omega),\limsup_n A_n(\omega)].
$$

证明只使用有界性和相邻项差趋零：端点必是聚点，而任一严格位于两端之间的数 $c_0$，序列有无穷次在其上下两侧取值。可以选择交替大指标，在每次从一侧越到另一侧时，第一次跨越的两个连续平均量差趋零，所以得到趋向 $c_0$ 的子列。区间外不可能是聚点。特别不规则性恰等价于这个区间含多于一个点。

对任意 $a,b$ 满足 $a_-\le a<b\le a_+$，定义

$$
E(a,b)=\{x=\pi_{\rm cod}(\omega):\liminf A_n(\omega)=a,\ \limsup A_n(\omega)=b\}.
$$

这是 Borel 集，且恰描述聚点集合为 $[a,b]$ 的点。

## 129.2 用无穷次圆柱覆盖取得上界

记前一章完整的维数谱

$$
D(a)=\frac{H(a)}a=\inf_s\frac{P(s)+sa}{a}.
$$

固定任意 $a\in[a_-,a_+]$，考虑至少有子列时间平均趋于 $a$ 的全部点 $L(a)$。由圆柱长度与 Birkhoff 和统一对数差界，对每个小 $\epsilon>0$，这样的点在无穷多个长度 $n$ 具有满足

$$
e^{-n(a+\epsilon)}\le l_w\le e^{-n(a-\epsilon)}
$$

的前缀 $w$。第127.3节给对任意实数 $s$ 的计数上界

$$
\#\mathcal W_n(a,\epsilon)\le C^{|s|}e^{n(P(s)+sa+|s|\epsilon)}.
$$

令 $t>(P(s)+sa)/a$，取小 $\epsilon>0$ 使 $t(a-\epsilon)>P(s)+sa+|s|\epsilon$（因为 $a>0$）。对应第 $n$ 层圆柱覆盖的 $t$ 次直径代价至多常数乘 $e^{-n\delta}$，其中 $\delta>0$。对 $n\ge N$ 全部求和依然是有限几何和的尾，并随 $N\to\infty$ 趋零。由于聚点为 $a$ 的每个点均在这些层的无穷次圆柱并中，所得尾覆盖在 $N$ 增大时最大直径趋零，所以 $\mathcal H^t(L(a))=0$。

令 $t$ 趋于相应阈值，再对 $s$ 取下确界，得到

$$
\dim_H L(a)\le D(a).
$$

这比第127.3节只覆盖平均收敛点更强，因为这里只需要有子列收敛。特别若点属于 $E(a,b)$，它既属于 $L(a)$ 又属于 $L(b)$，故

$$
\dim_H E(a,b)\le\min(D(a),D(b)).
$$

## 129.3 交替阶段构造任意上下极限

对于给定 $a<b$，选有限 Gibbs 参数序列，使其指数熵对 $(a_j,h_j)$ 在奇数阶段趋于 $(a,H(a))$，在偶数阶段趋于 $(b,H(b))$。若目标是内部指数，直接使用对应的固定有限参数；若是边界指数，使用上一章的端点参数列。选择 $\epsilon_j\to0,m_j,\mathcal W_j$ 如第128.2–3节。

除上一章的条件 $N_j\ge j m_{j+1}$ 外，要求每一阶段足够长以压倒此前总长度，即

$$
N_j\ge jN_{j-1}.
$$

两条都是对重复次数 $r_j$ 的有限下界，可以同时实现。由上一章的拼接引理，对于构造集合上的所有编码，

$$
-\log l_{\omega|_n}=\sum_{B\in\mathcal B_n}m_{j(B)}a_{j(B)}+o(n).
$$

在阶段端点 $n=N_j$，该平均值与当前 $a_j$ 的差至多 $2\|\phi\|_\infty N_{j-1}/N_j+o(1)\to0$；早先阶段只占至多 $1/j$ 的长度比例。因此奇数阶段端点给子列极限 $a$，偶数阶段端点给子列极限 $b$。

对于任意长度 $n$，完整块总长度为 $n-o(n)$。其目标指数的加权平均，由于充分晚的阶段指数均落在任意略扩大区间 $[a-\epsilon,b+\epsilon]$ 中，而固定有限个早期阶段的总贡献除以 $n$ 趋零，故所有极限值均在 $[a,b]$。由第129.1节相邻平均差趋零，聚点集合恰为整个区间。得到拼接 Julia 子集完全包含于 $E(a,b)$，因此每个这样的上下极限对均可实现。

## 129.4 下界与精确区间谱

把第128.3节的均匀块乘积概率推前到 Julia 集上，记为 $\vartheta$。对构造集合内的每个点，其长度及质量的对数满足

$$
\begin{aligned}
-\log l_{\omega|_n}&=\sum_{B\in\mathcal B_n}m_{j(B)}a_{j(B)}+o(n),\\
-\log\vartheta([\omega|_n])&=\sum_{B\in\mathcal B_n}m_{j(B)}h_{j(B)}+o(n).
\end{aligned}
$$

令 $d_0=\min(H(a)/a,H(b)/b)$。由奇偶阶段的目标指数熵收敛，对于任意 $\epsilon>0$，充分晚的每个阶段均有 $h_j\ge(d_0-\epsilon)a_j$。将其乘以相应完整块长度并求和，固定早期阶段贡献是有界常数（与 $n$ 无关）。因为 $a_j\ge a_->0$，第一行的分母至少是正常数乘 $n$，所以

$$
\liminf_n\frac{-\log\vartheta([\omega|_n])}{-\log l_{\omega|_n}}
\ge d_0-\epsilon.
$$

令 $\epsilon\downarrow0$ 得下界 $d_0$。从圆柱转到任意球：第127.1节给对小半径 $r$ 选择 $n$，使 $\vartheta(B(x,r))\le\vartheta([\omega|_n])$，且 $-\log r=-\log l_{\omega|_n}+O(1)$。因此除以负的半径对数，得到局部下维数

$$
\liminf_{r\downarrow0}\frac{\log\vartheta(B(x,r))}{\log r}\ge d_0.
$$

为说明这一点态下界如何推出集合维数，若 $0<t<d_0$，将支持分成可数个集合，按某个半径阈值分类使每个点在阈值以下有 $\vartheta(B(x,r))\le r^t$。这些集合可用有理半径的 Borel 球质量条件定义，再由开球半径从下逼近推广到所有半径；至少一个这样的集合有正概率。对该集合取充分小的任意覆盖，保留与集合相交的覆盖元并从交集中选中心，它的覆盖元包含于以该中心为圆心、半径两倍直径的球内。每个覆盖元的概率至多其直径的 $t$ 次方乘 $2^t$（若直径为零，点质量由球界为零），故正概率下界迫使 $t$ 次 Hausdorff 测度为正。令 $t\uparrow d_0$ 得维数至少 $d_0$；若 $d_0=0$，这个下界由非空性自然成立。

结合第129.2节上界，证明

$$
\boxed{\dim_H E(a,b)=\min(D(a),D(b)).}
$$

需要注意：构造集合一般没有统一的精确局部维数。证明只要求局部下维数界，因而能处理在多种尺度结构之间无限切换的点。

## 129.5 不规则集合的完整维数

定义全不规则集合

$$
E_{\rm irr}=\{x=\pi_{\rm cod}(\omega):A_n(\omega)\text{ 不收敛}\}.
$$

它包含所有 $E(a,b)$、$a<b$。第127章证明零压力参数 $s_*$ 对应内部指数 $a_{s_*}$，且

$$
D(a_{s_*})=s_*=\dim_H J.
$$

由第128章维数谱连续，对任意小 $\epsilon>0$，可选两个不同的内部指数 $a,b$ 都接近 $a_{s_*}$，使 $\min(D(a),D(b))>s_*-\epsilon$。所以

$$
\dim_H E_{\rm irr}\ge\dim_H E(a,b)>s_*-\epsilon.
$$

由于 $E_{\rm irr}\subset J$，令 $\epsilon\downarrow0$ 即得

$$
\boxed{\dim_H E_{\rm irr}=\dim_H J.}
$$

该集合却对每个 Gibbs 遍历概率为零，因为由 Birkhoff 定理，这些概率的几乎每个点的平均都有极限；特别 Green 测度和临界 Ahlfors Gibbs 概率都给全不规则集合零质量。因此“几乎处处没有不规则性”与“全不规则集合具有最大维数”可以同时成立。

对 Green 测度，根据第127.5节的正局部维数与 Lyapunov 指数的双向等价，以及圆柱长度的统一正指数范围（排除局部维数0和无穷的可能有限极限），Lyapunov 不规则性也恰意味着 Green 测度的局部维数不存在。故 Green 局部维数不规则集合具有完整 Julia 维数。这里说的是 Hausdorff 维数，不是 Green 测度的正质量。

## 习题

<div data-mb-exercise="ch129-ex01">

证明有界实序列且相邻项差趋零时，其聚点集合必为上下极限之间的整个闭区间。应用到 Lyapunov 时间平均。

</div>
<div data-mb-exercise="ch129-ex02">

用无穷次圆柱覆盖证明 $L(a)$ 的维数上界，明确它与只覆盖“从某层起所有层均合格”的普通水平集证明在求和上有什么区别。

</div>
<div data-mb-exercise="ch129-ex03">

说明如何同时选择 $N_j\ge jN_{j-1}$ 和 $N_j\ge j m_{j+1}$，并验证交替拼接的全部 Lyapunov 聚点恰为区间 $[a,b]$。

</div>
<div data-mb-exercise="ch129-ex04">

对拼接概率推导局部下维数至少 $\min(D(a),D(b))$，并详细证明正概率集合的下维数估计如何转换成 Hausdorff 下界。

</div>
<div data-mb-exercise="ch129-ex05">

证明整个不规则集合具有完整 Julia 集维数但任意 Gibbs 遍历概率均给它零质量；说明这两种结论为什么不矛盾。

</div>

[本章习题解答](SOLUTIONS.md#第一百二十九章)
