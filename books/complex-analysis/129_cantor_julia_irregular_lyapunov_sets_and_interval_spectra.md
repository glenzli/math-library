# 第一百二十九章 Cantor Julia 集的 Lyapunov 不规则集与区间维数谱

前两章确定了 Lyapunov 时间平均收敛时的水平集维数。本章研究该平均量不收敛的点集：这些点没有单一的 Lyapunov 指数，Green 测度的局部维数亦可能不存在。利用受控符号块的交替拼接，我们确定给定上下极限的水平集维数，并证明全不规则集的 Hausdorff 维数等于整个 Julia 集的维数，即使其在各 Gibbs 遍历概率下均为零测集。

## 129.1 Lyapunov 时间平均的聚点集合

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

每个聚点均属于 $[a_-,a_+]$：若某子列平均收敛于 $a$，则相应经验轨道概率具有弱聚点，其不变性由时间平均的首尾差得到，且对 $\phi$ 的积分恰为 $a$。

事实上全部聚点构成闭区间

$$
\mathcal L(\omega)=
[\liminf_n A_n(\omega),\limsup_n A_n(\omega)].
$$

证明仅依赖序列有界及相邻项之差趋零。上下极限均为聚点；任取严格介于两端之间的 $c_0$，序列在其两侧均有无穷多项。选取交替的、递增的指标；每次跨越时取首次跨越的相邻两项，由其差趋零得到收敛于 $c_0$ 的子列。区间外不存在聚点。特别地，时间平均不收敛当且仅当该区间不退化为单点。

对任意 $a,b$ 满足 $a_-\le a<b\le a_+$，定义

$$
E(a,b)=\{x=\pi_{\rm cod}(\omega):\liminf A_n(\omega)=a,\ \limsup A_n(\omega)=b\}.
$$

该集合为 Borel 集，恰由聚点集合等于 $[a,b]$ 的点组成。

## 129.2 无穷次圆柱覆盖与维数上界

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

令 $t>(P(s)+sa)/a$，取充分小的 $\epsilon>0$，使 $t(a-\epsilon)>P(s)+sa+|s|\epsilon$（因 $a>0$）。相应第 $n$ 层圆柱的 $t$ 阶覆盖代价不超过常数乘 $e^{-n\delta}$，其中 $\delta>0$。对 $n\ge N$ 求和所得几何级数尾项随 $N\to\infty$ 趋零。因聚点为 $a$ 的每个点均在无穷多个合格圆柱层中，故上述尾层圆柱覆盖该集合，且随 $N$ 增大最大直径趋零。因此 $\mathcal H^t(L(a))=0$。

令 $t$ 趋于相应阈值，再对 $s$ 取下确界，得到

$$
\dim_H L(a)\le D(a).
$$

上述结果推广了第127.3节对收敛水平集的上界，因为此处仅要求存在收敛子列。特别地，若点属于 $E(a,b)$，则同时属于 $L(a)$ 与 $L(b)$，故

$$
\dim_H E(a,b)\le\min(D(a),D(b)).
$$

## 129.3 交替符号块拼接与指定上下极限实现

对于给定 $a<b$，选有限 Gibbs 参数序列，使其指数熵对 $(a_j,h_j)$ 在奇数阶段趋于 $(a,H(a))$，在偶数阶段趋于 $(b,H(b))$。若目标是内部指数，直接使用对应的固定有限参数；若是边界指数，使用上一章的端点参数列。选择 $\epsilon_j\to0,m_j,\mathcal W_j$ 如第128.2–3节。

除上一章的条件 $N_j\ge j m_{j+1}$ 外，还要求每一阶段长度相对于此前总长度充分大，即

$$
N_j\ge jN_{j-1}.
$$

两条条件均为重复次数 $r_j$ 的有限下界，故可同时满足。应用上一章的拼接引理，对构造集合内所有编码有

$$
-\log l_{\omega|_n}=\sum_{B\in\mathcal B_n}m_{j(B)}a_{j(B)}+o(n).
$$

在阶段端点 $n=N_j$，上述平均值与当前目标指数 $a_j$ 的差至多为 $2\|\phi\|_\infty N_{j-1}/N_j+o(1)\to0$，因为此前阶段的总长度比例至多为 $1/j$。因此奇数和偶数阶段的端点分别给出子列极限 $a$ 和 $b$。

对任意前缀长度 $n$，完整块总长度为 $n-o(n)$。充分晚的阶段指数均属于任意给定的扩大区间 $[a-\epsilon,b+\epsilon]$，而固定有限个早期阶段对加权平均的贡献除以 $n$ 趋零，因此全部聚点均在 $[a,b]$ 中。结合第129.1节的相邻平均差估计，聚点集合恰为该闭区间。由此所得 Julia 子集包含于 $E(a,b)$，从而任意给定的上下极限对均可实现。

## 129.4 局部下维数与区间水平集的维数公式

把第128.3节的均匀块乘积概率推前到 Julia 集上，记为 $\vartheta$。对构造集合内的每个点，其长度及质量的对数满足

$$
\begin{aligned}
-\log l_{\omega|_n}&=\sum_{B\in\mathcal B_n}m_{j(B)}a_{j(B)}+o(n),\\
-\log\vartheta([\omega|_n])&=\sum_{B\in\mathcal B_n}m_{j(B)}h_{j(B)}+o(n).
\end{aligned}
$$

令 $d_0=\min(H(a)/a,H(b)/b)$。由奇偶阶段的目标指数与熵的收敛性，对任意 $\epsilon>0$，充分晚的阶段均满足 $h_j\ge(d_0-\epsilon)a_j$。乘以对应完整块的长度并求和；固定的早期阶段仅贡献与 $n$ 无关的有界量。又 $a_j\ge a_->0$，故第一式的分母具有与 $n$ 成正比的下界，于是

$$
\liminf_n\frac{-\log\vartheta([\omega|_n])}{-\log l_{\omega|_n}}
\ge d_0-\epsilon.
$$

令 $\epsilon\downarrow0$ 得下界 $d_0$。从圆柱转到任意球：第127.1节给对小半径 $r$ 选择 $n$，使 $\vartheta(B(x,r))\le\vartheta([\omega|_n])$，且 $-\log r=-\log l_{\omega|_n}+O(1)$。因此除以负的半径对数，得到局部下维数

$$
\liminf_{r\downarrow0}\frac{\log\vartheta(B(x,r))}{\log r}\ge d_0.
$$

为说明这一点态下界如何推出集合维数，若 $0<t<d_0$，将支持分成可数个集合，按某个半径阈值分类使每个点在阈值以下有 $\vartheta(B(x,r))\le r^t$。这些集合可用有理半径的 Borel 球质量条件定义，再由开球半径从下逼近推广到所有半径；至少一个这样的集合有正概率。对该集合取充分小的任意覆盖，保留与集合相交的覆盖元并从交集中选中心，它的覆盖元包含于以该中心为圆心、半径两倍直径的球内。每个覆盖元的概率外测度至多其直径的 $t$ 次方乘 $2^t$（若直径为零，点质量由球界为零），故正概率下界迫使 $t$ 次 Hausdorff 测度为正。令 $t\uparrow d_0$ 得维数至少 $d_0$；若 $d_0=0$，这个下界由非空性自然成立。

结合第129.2节上界，证明

$$
\boxed{\dim_H E(a,b)=\min(D(a),D(b)).}
$$

上述构造集合一般不具有统一的精确局部维数。此处只需局部下维数估计，因此允许时间平均在不同指数之间不收敛。

## 129.5 全不规则集的 Hausdorff 维数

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

然而各 Gibbs 遍历概率均对该集合赋予零质量：由 Birkhoff 定理，对相应概率几乎每个点的时间平均均收敛。特别地，Green 测度和零压力 Ahlfors 正则 Gibbs 概率均赋全不规则集零质量。这与该集合的 Hausdorff 维数等于整个 Julia 集的维数并不矛盾。

对 Green 测度，根据第127.5节的正局部维数与 Lyapunov 指数的双向等价，以及第127.5节对局部下维数与上维数所建立的统一有限正界，Lyapunov 不规则性也恰意味着 Green 测度的局部维数不存在。故 Green 局部维数不规则集合具有完整 Julia 维数。这里说的是 Hausdorff 维数，不是 Green 测度的正质量。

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
