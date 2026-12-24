# 第七十二章　稀疏梯形求积的锐性、组合式与噪声预算

上一章证明了 Smolyak 差值截取在混合 Fourier 系数类上的误差上界与网格规模。本章检查上界中的多项式层数因子是否只是证明损失，推导只含靠近最外层的少数张量公式的组合表示，并进一步分析点值噪声带来的代价。这些结论研究的是这一特定求积规则的最坏误差，不将其未经证明推广为所有算法的最优性。

## 72.1 乘积模式给出误差下界

沿用第七十一章的系数类与 $A_L$。假设 $L\ge d-1$，考虑全部正整数多指标

$$
\mathcal J=\{\boldsymbol\ell:\ell_i\ge1,\ |\boldsymbol\ell|=L+1\}.
$$

它的基数为 $\binom{L}{d-1}$。每个这样的指标对应一个正频率向量 $\boldsymbol k(\boldsymbol\ell)=(2^{\ell_1-1},\ldots,2^{\ell_d-1})$，这些向量互不相同。对模式 $e^{i\boldsymbol k(\boldsymbol\ell)\cdot x}$，第 $i$ 个方向的差值响应只有两个非零位置：零层响应一，层级 $\ell_i$ 响应负一。因此张量差值的非零多指标相当于选择一个坐标子集 $S$，选中方向取 $\ell_i$、其余取零层，其响应为 $(-1)^{|S|}$。

所有真子集的层级和最多为 $L$，唯一超出 $L$ 的选择是完整坐标集。因此

$$
A_L e^{i\boldsymbol k(\boldsymbol\ell)\cdot x}
=\sum_{S\subsetneq\{1,\ldots,d\}}(-1)^{|S|}
=-(-1)^d=(-1)^{d+1}.
$$

而该模式的真实积分为零。其共轭模式在同一规则下有相同实响应。构造实函数

$$
f_L(x)=2M\sum_{\boldsymbol\ell\in\mathcal J}
\left(\prod_i(1+2^{\ell_i-1})^{-s}\right)
\cos(\boldsymbol k(\boldsymbol\ell)\cdot x).
$$

展开每项余弦为一对指数模式，其 Fourier 系数恰达到允许的幅值，不同项无重叠；故 $f_L$ 属于假设类。每个模式的误差同号，并且 $1+2^{\ell_i-1}\le2^{\ell_i}$，于是

$$
|I(f_L)-A_L f_L|\ge2M\binom L{d-1}2^{-s(L+1)}.
$$

和上一章的上界结合，对于固定 $d,s$、充分大 $L$，该规则的最坏误差满足

$$
\sup_f|I(f)-A_Lf|\asymp_{d,s} M(L+1)^{d-1}2^{-sL}.
$$

该下界没有比较依赖全部样本的其他求积规则，只说明这里的 Smolyak 规则确实存在造成上述误差阶的函数。

## 72.2 总层级组合表示

定义 $Q_{-1}=0$，可将任意 $\Delta_\ell$ 写成 $Q_\ell-Q_{\ell-1}$。展开所有差值张量并按 $Q_{\boldsymbol j}=Q_{j_1}\otimes\cdots\otimes Q_{j_d}$ 合并。固定 $\boldsymbol j\ge0$，来自 $\boldsymbol\ell=\boldsymbol j+\boldsymbol\epsilon$ 的项才可能产生它，其中 $\boldsymbol\epsilon\in\{0,1\}^d$，符号为 $(-1)^{|\boldsymbol\epsilon|}$。设 $m=L-|\boldsymbol j|$。如果 $m\ge0$，合并系数为

$$
\sum_{r=0}^{\min(d,m)}(-1)^r\binom dr.
$$

当 $m\ge d$，由二项式定理，该和为零；当 $0\le m<d$，由 Pascal 恒等式或归纳，

$$
\sum_{r=0}^m(-1)^r\binom dr=(-1)^m\binom{d-1}{m}.
$$

故

$$
\boxed{A_L=\sum_{\max(0,L-d+1)\le|\boldsymbol j|\le L}
(-1)^{L-|\boldsymbol j|}\binom{d-1}{L-|\boldsymbol j|}Q_{\boldsymbol j}.}
$$

它只使用总层级最靠外的至多 $d$ 个壳层。尤其对常数函数，因在其上所有正差层都为零，有 $A_L1=1$。组合表示含有正负系数，并不意味着最终合并后的所有点权重均为非负。

## 72.3 点值误差和负权重

设在公共网格 $\mathcal G_L$ 上，观测为 $f(x)+\eta(x)$，所有点误差满足 $|\eta(x)|\le\delta$。重复采样点共用同一观测值。记 $\widetilde A_Lf$ 为使用这些观测计算的结果。每个 $Q_{\boldsymbol j}$ 本身是正权重的均值，单独的噪声误差至多 $\delta$；组合表示从而给出

$$
|\widetilde A_Lf-A_Lf|
\le\delta\sum_{m=0}^{\min(d-1,L)}
\binom{d-1}{m}\binom{L-m+d-1}{d-1}
\le\delta\,2^{d-1}\binom{L+d-1}{d-1}.
$$

若实际合并获得点权重 $w_x$，则针对该规则的精确噪声放大倍数为 $\sum_x|w_x|$：上界来自三角不等式，而实权重时令 $\eta(x)=\delta\operatorname{sgn}(w_x)$ 就能取等（零权重处任取）。常数精确性给 $\sum_xw_x=1$，所以放大倍数至少为一。

以 $d=2,L=2$ 为例，组合式为

$$
A_2=Q_2\otimes Q_0+Q_1\otimes Q_1+Q_0\otimes Q_2
-Q_1\otimes Q_0-Q_0\otimes Q_1.
$$

原点合并权重为 $1/4+1/4+1/4-1/2-1/2=-1/4$。轴上两个半圈点的权重均为零；四个轴上四分之一或四分之三圈点和 $(\pi,\pi)$ 的权重均为 $1/4$。总权重为一，但绝对权重和为 $3/2$，所以其噪声放大恰为 $3\delta/2$。这比仅按组合系数绝对值相加所得的界更紧。

## 72.4 用采样点数和噪声安排层级

固定 $d,s$，当 $L$ 充分大时，完整选择的网格点数 $N_L\asymp_d2^L(L+1)^{d-1}$，所以 $\log N_L\asymp_d L+1$。由此把本规则的无噪声最坏误差写成

$$
\sup_f |I(f)-A_L f|
\asymp_{d,s} M N_L^{-s}(1+\log N_L)^{(s+1)(d-1)}.
$$

这是按全部预定网格点数来衡量的级别，不声称是按最少非零权重节点数得到的下界。与等边完整张量相比，后者若每个方向使用 $n$ 个点，单方向最低混叠频率为 $n$，其最坏误差通常受 $M n^{-s}$ 控制；总成本为 $n^d$。稀疏层级在乘积型系数假设下更有效。

对噪声观测，将两种误差一起估计，

$$
|\widetilde A_L f-I(f)|
\le M K_{d,s}(L+d)^{d-1}2^{-sL}
+\delta\,2^{d-1}\binom{L+d-1}{d-1}.
$$

若 $0<\delta<M$，并且点数允许，可选

$$
L=\left\lceil\frac1s\log_2(M/\delta)\right\rceil.
$$

则 $M2^{-sL}\le\delta$，右侧至多是固定 $d,s$ 下的常数乘 $\delta(1+\log(M/\delta))^{d-1}$。这只是依据显式上界的一种稳定层级选择，而不是带噪最坏误差的全算法最优定理。若有固定点数预算，可只允许满足 $N_L$ 不超预算的层级，再依据该上界进行有限枚举选择。

## 72.5 习题

<div data-mb-exercise="ch72-ex01">

用全部正层级且总和 $L+1$ 的模式构造 $A_L$ 的最坏误差下界，并验证实余弦叠加确实属于混合 Fourier 类。

</div>

<div data-mb-exercise="ch72-ex02">

逐项展开差值张量并证明组合式中的交错二项式系数，写出 $d=3,L=1$ 时的显式组合。

</div>

<div data-mb-exercise="ch72-ex03">

证明噪声响应上界与固定权重的精确噪声放大，直接计算 $d=2,L=2$ 的所有非零权重及其绝对值和。

</div>

<div data-mb-exercise="ch72-ex04">

根据上一章的点数阶与本章的误差上下界，推导按 $N_L$ 衡量的误差级，并说明这一结论为什么不能直接用作一般算法下界。

</div>

<div data-mb-exercise="ch72-ex05">

当 $d=2,s=2,M=1,\delta=2^{-16}$ 时，使用 72.4 的层级选取计算 $L$、公共网格的点数 $N_L$ 及组合式给出的噪声上界。若层级继续增大，说明为何其最坏误差证书未必继续下降。

</div>

[本章习题解答](SOLUTIONS.md#第七十二章)
