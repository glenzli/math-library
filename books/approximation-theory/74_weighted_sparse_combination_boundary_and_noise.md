# 第七十四章　加权稀疏组合式、边界层计数与点噪声

前一章的各向异性稀疏规则可以降低临界方向以外的网格成本，却不再有等权重情形按总次数分类的简洁二项式组合。为了实际实现，需要知道哪些张量网格在展开所有差值后仍会保留，以及正负权重怎样影响观测噪声。本章给出适用于一般正权重的组合系数公式，证明非零组合系数只可能落在一个固定宽度的外部边带，并把这个结构用于误差与采样预算。

## 74.1 用二元子集表示组合系数

固定 $d$ 及所有 $w_i>0$，令 $\mathcal I_L=\{\boldsymbol\ell\ge0:\boldsymbol w\cdot\boldsymbol\ell\le L\}$，仍定义 $A_L^{\boldsymbol w}=\sum_{\boldsymbol\ell\in\mathcal I_L}D_{\boldsymbol\ell}$。按一维差值展开 $\Delta_\ell=Q_\ell-Q_{\ell-1}$，其中 $Q_{-1}=0$。令 $Q_{\boldsymbol j}=\bigotimes_iQ_{j_i}$，固定非负多指标 $\boldsymbol j$。展开项若产生这个张量，必须来自 $\boldsymbol\ell=\boldsymbol j+\boldsymbol\epsilon$ 且 $\boldsymbol\epsilon\in\{0,1\}^d$，其符号为 $(-1)^{|\boldsymbol\epsilon|}$。

因此

$$
A_L^{\boldsymbol w}=\sum_{\boldsymbol j\in\mathcal I_L}
c_{\boldsymbol j}Q_{\boldsymbol j},\qquad
c_{\boldsymbol j}=\sum_{\boldsymbol\epsilon\in\{0,1\}^d}
(-1)^{|\boldsymbol\epsilon|}
\mathbf1_{\{\boldsymbol w\cdot\boldsymbol\epsilon\le L-\boldsymbol w\cdot\boldsymbol j\}}.
$$

该式包含有限的 $2^d$ 个子集检查，且不要求 $w_i$ 为整数或有理数。等权重时，子集只需按大小分组，恢复第72章的二项式系数。

令 $W=\sum_i w_i$。若 $\boldsymbol w\cdot\boldsymbol j\le L-W$，所有子集均满足条件，系数为 $\sum_{\boldsymbol\epsilon}(-1)^{|\boldsymbol\epsilon|}=0$。因此非零系数只可能位于外带

$$
\mathcal B_L=\{\boldsymbol j\in\mathbb N_0^d:
L-W<\boldsymbol w\cdot\boldsymbol j\le L\}.
$$

另外 $|c_{\boldsymbol j}|\le2^{d-1}$，因为偶数和奇数基数子集各有 $2^{d-1}$ 个，系数是其中纳入者的计数差，二者都介于零和该上限之间。特别即使权重不等，常数仍被精确积分：$D_{\boldsymbol 0}1=1$，其余差值张量作用于一皆为零。

## 74.2 外带计数及噪声上界

固定前 $d-1$ 个坐标 $j_i$，设 $a=\sum_{i<d}w_i j_i$。若 $\boldsymbol j\in\mathcal B_L$，则最后坐标 $j_d$ 满足

$$
\frac{L-W-a}{w_d}<j_d\le \frac{L-a}{w_d}.
$$

这是一个长度为 $W/w_d$ 的半开区间，所含整数个数至多 $\lceil W/w_d\rceil$，非负约束只会进一步减少候选。同时前 $d-1$ 个坐标必须满足 $0\le j_i\le L/w_i$。故

$$
|\mathcal B_L|
\le\left\lceil\frac{W}{w_d}\right\rceil
\prod_{i<d}\left(\lfloor L/w_i\rfloor+1\right)
\le C_{\boldsymbol w,d}(1+L)^{d-1}.
$$

当 $d=1$ 时乘积为空、值一，同样适用。用任一个坐标作最后坐标都可得到对应的上界，实际计算时可以挑选较紧的那一个。

若在全部公共采样点观测误差 $\eta(x)$ 满足 $|\eta(x)|\le\delta$，则每个正梯形张量均值的误差至多 $\delta$，由组合式

$$
|\widetilde A_L^{\boldsymbol w}f-A_L^{\boldsymbol w}f|
\le\delta\sum_{\boldsymbol j\in\mathcal B_L}|c_{\boldsymbol j}|
\le\delta\,2^{d-1}|\mathcal B_L|.
$$

如第72章所述，若合并公共节点的实权重为 $a_x$，实际最坏噪声响应是 $\delta\sum_x|a_x|$（取噪声为相应符号便可达到），通常较外带上界小。此处仍按总维数 $d$ 控制噪声上界，而不是未经证明将其替换为上一章无噪声误差中的临界维数 $m$。

## 74.3 二维例子的组合与精确权重

若 $d=2$、$(w_1,w_2)=(1,a)$ 其中 $a>1$，固定第二方向层级 $j$，可将第一方向的差值望远镜求和：

$$
A_L^{(1,a)}
=\sum_{j=0}^{\lfloor L/a\rfloor}Q_{\lfloor L-aj\rfloor}\otimes\Delta_j .
$$

式中每个张量的第一方向网格根据第二方向层级自动缩小。展开第二方向差值，若 $J=\lfloor L/a\rfloor$，则

$$
A_L^{(1,a)}
=Q_{\lfloor L\rfloor}\otimes Q_0+
\sum_{j=1}^{J}Q_{\lfloor L-aj\rfloor}\otimes
(Q_j-Q_{j-1}).
$$

因此只按此展开的噪声上界为 $\delta(1+2J)$。若 $L=3,a=2$，只含 $j=0,1$，规则为

$$
Q_3\otimes Q_0+Q_1\otimes Q_1-Q_1\otimes Q_0 .
$$

公共网格由 $G_3\times G_0$ 和 $G_1\times G_1$ 的并组成，共 $8+4-2=10$ 个点。点 $(0,0),(\pi,0)$ 的权重各为 $1/8+1/4-1/2=-1/8$；第一方向八点网格上其余六点各为 $1/8$，额外两个点 $(0,\pi),(\pi,\pi)$ 各为 $1/4$。权重之和为一，绝对值之和为 $2(1/8)+6(1/8)+2(1/4)=3/2$。所以本例精确噪声响应为 $3\delta/2$，比组合项上界 $3\delta$ 更紧。

## 74.4 综合误差和可行层级选择

对第73章的混合 Fourier 类，假定权重满足临界方向条件 $w_i=1$ 当 $s_i=s$，其余 $1<w_i<s_i/s$，且临界方向数为 $m$。综合两种误差，

$$
|\widetilde A_L^{\boldsymbol w}f-I(f)|
\le C_1 M (1+L)^{m-1}2^{-sL}
+C_2\delta(1+L)^{d-1},
$$

常数依赖固定的维数、权重及衰减指数。给定样本预算 $P$，由上一章的差层公式可精确计算每个 $N_L^{\boldsymbol w}$，而且随 $L$ 非减。可在满足 $N_L^{\boldsymbol w}\le P$ 的整数层级中选择使右端最小的值；如果实际合并了节点权重，可以把第二项进一步替换为精确噪声响应 $\delta\sum_x|a_x|$。这样可避免在噪声主导的区域继续加密。

若仅考虑一个不受节点预算限制的保守选择，令 $0<\delta<M$，取 $L=\lceil s^{-1}\log_2(M/\delta)\rceil$。则第一项至多 $C_1\delta(1+L)^{m-1}$，第二项为 $C_2\delta(1+L)^{d-1}$，故综合误差界为

$$
O_{\boldsymbol s,\boldsymbol w,d}
\left(\delta(1+\log(M/\delta))^{d-1}\right).
$$

这不保证实际最优层级就是这一值，也不是对所有算法的带噪最优性结论。它明确区分平滑性决定的截断误差与组合权重决定的噪声放大。

## 74.5 习题

<div data-mb-exercise="ch74-ex01">

证明加权稀疏规则的二元子集组合系数公式，并证明非零系数只可能位于固定宽度的外带内。

</div>

<div data-mb-exercise="ch74-ex02">

证明 $|c_{\boldsymbol j}|\le2^{d-1}$，再用固定 $d-1$ 个坐标的方法证明外带数量为 $O_{\boldsymbol w,d}((1+L)^{d-1})$。

</div>

<div data-mb-exercise="ch74-ex03">

说明组合系数如何给确定性点噪声的上界，以及合并节点后噪声响应的精确表达。证明常数精确性使此响应倍数至少为一。

</div>

<div data-mb-exercise="ch74-ex04">

证明二维 $(1,a)$ 权重的望远镜表达。当 $a=2,L=3$，计算网格点数、各类非零权重及其绝对和。

</div>

<div data-mb-exercise="ch74-ex05">

对 $d=3$、指数 $(2,3,5)$、权重 $(1,5/4,2)$，验证权重条件；若 $M=1,\delta=2^{-20}$，求本章推荐的保守层级及综合误差界的阶。说明固定预算时如何挑选实际层级。

</div>

[本章习题解答](SOLUTIONS.md#第七十四章)
