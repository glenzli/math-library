# 第七十七章　整数加权稀疏网格的合并权重与确定噪声渐近

第74章为一般正权重的稀疏梯形规则建立了确定噪声放大上界，第75章进一步对等权情形算出合并节点权重及精确渐近常数。本章说明，当各向异性权重为正整数时，仍可以利用生成函数得出精确合并权重，并用有理函数的单位圆极点计算确定性最坏噪声的首项。与等权情形不同，点的权重依赖其总加权层级以及未加权的坐标层级和。

## 77.1 整数权重与节点层级

沿用第71至76章的嵌套梯形网格 $G_\ell$、差值规则 $\Delta_\ell=Q_\ell-Q_{\ell-1}$ 及新节点集 $H_j$（$h_0=1,h_j=2^{j-1}$ 当 $j\ge1$）。现固定正整数权重 $\boldsymbol w=(w_1,\ldots,w_d)$、整数层级预算 $L\ge0$，定义

$$
A_L^{\boldsymbol w}=\sum_{\boldsymbol w\cdot\boldsymbol\ell\le L}\bigotimes_i\Delta_{\ell_i}.
$$

若权重具有公因子 $g>1$，层级条件等价于各权重除以 $g$ 且预算取 $\lfloor L/g\rfloor$；所以以下可假设 $\gcd(w_1,\ldots,w_d)=1$。这不涵盖不可公度实权重的情形，第74章的组合系数公式仍适用于后者。

固定公共网格中的节点 $x$，令 $x_i\in H_{j_i}$ 给唯一最小层号 $\boldsymbol j$。记未加权层级 $|\boldsymbol j|_1=\sum_i j_i$、加权层级 $q=\boldsymbol w\cdot\boldsymbol j$。网格恰含所有满足 $q\le L$ 的节点，因该条件等价于至少有一个所包含的张量网格以不小于 $\boldsymbol j$ 的坐标层级覆盖 $x$。

第75章的一维差值权重为 $2^{-j_i}v_{\ell_i-j_i}$，其中 $v_0=1,v_k=-2^{-k}$ 对 $k\ge1$（负索引时权重零），且 $V(z)=(1-z)/(1-z/2)$。因此全节点合并权重

$$
a_L^{\boldsymbol w}(x)=2^{-|\boldsymbol j|_1}c_{\boldsymbol w,L-q},\qquad
c_{\boldsymbol w,t}=\sum_{\substack{u_i\ge0\\\boldsymbol w\cdot\boldsymbol u\le t}}\prod_i v_{u_i}.
$$

按加权层号收集级数，再作系数累计和，即有

$$
\boxed{C_{\boldsymbol w}(z):=\sum_{t\ge0}c_{\boldsymbol w,t}z^t
=\frac1{1-z}\prod_{i=1}^d\frac{1-z^{w_i}}{1-z^{w_i}/2}.}
$$

因每个分子 $1-z^{w_i}$ 均有因子 $1-z$，$d\ge1$ 时表面的 $z=1$ 极点可去。令 $M=\max_i w_i$，剩余分母的根模至少 $2^{1/M}>1$。故任取 $1<R<2^{1/M}$，通过 Cauchy 系数公式有 $|c_{\boldsymbol w,t}|\le C_RR^{-t}$。特别是

$$
\sum_{t\ge0}|c_{\boldsymbol w,t}|<\infty,\qquad
\sum_{t\ge0}2^{t/M}c_{\boldsymbol w,t}^2<\infty,
$$

第二个结论只需选 $R>2^{1/(2M)}$。而 $c_{\boldsymbol w,0}=1$，最外加权层的节点不发生合并相消。

## 77.2 归一化加权层计数

对于 $q\ge0$，定义归一化节点计数

$$
b_{\boldsymbol w,q}=\sum_{\boldsymbol w\cdot\boldsymbol j=q}\prod_i2^{-j_i}h_{j_i}.
$$

这里每个非零最小坐标层的归一化新节点数为 $1/2$，零层为一。利用乘积级数，

$$
B_{\boldsymbol w}(z):=\sum_{q\ge0}b_{\boldsymbol w,q}z^q
=\prod_i\left(1+\frac{z^{w_i}}{2(1-z^{w_i})}\right)
=\frac{\prod_i(1-z^{w_i}/2)}{\prod_i(1-z^{w_i})}.
$$

在 $z=1$，分子趋于 $2^{-d}$。因为 $(1-z^{w_i})/(1-z)\to w_i$，有

$$
(1-z)^dB_{\boldsymbol w}(z)\longrightarrow
\frac{2^{-d}}{\prod_i w_i}=A.
$$

因此 $z=1$ 是 $d$ 阶极点。其他可能极点全是单位根；由于 $\gcd(w_i)=1$，若某根 $\zeta$ 同时满足 $\zeta^{w_i}=1$ 对所有 $i$ 成立，则必 $\zeta=1$。所以其他极点的阶数最多 $d-1$。这里最大公因子归一化的作用正是排除与 $z=1$ 同阶的其他极点。

当 $d\ge2$，用有理函数部分分式展开得到 $B_{\boldsymbol w}(z)$ 的首个极点项 $A(1-z)^{-d}$；其余极点项形如 $C(1-z/\zeta)^{-k}$，$k\le d-1$、$|\zeta|=1$，各系数模最多 $O((1+q)^{d-2})$。若有多项式部分，只影响有限系数。故

$$
b_{\boldsymbol w,q}
=A\binom{q+d-1}{d-1}+O_{\boldsymbol w,d}((1+q)^{d-2}),
\qquad
b_{\boldsymbol w,q}\sim K_{\boldsymbol w}q^{d-1},\quad
K_{\boldsymbol w}=\frac{2^{-d}}{(d-1)!\prod_iw_i}.
$$

对于 $d=1$，最大公因子为一即 $w_1=1$，直接得 $b_{\boldsymbol w,0}=1$、$b_{\boldsymbol w,q}=1/2$ 对 $q\ge1$，同样满足渐近结论。两种情形均有统一增长界 $b_{\boldsymbol w,q}\le C(1+q)^{d-1}$。

## 77.3 确定噪声的首项常数

在所有不同公共节点上各给一次确定噪声 $\eta(x)$，满足 $|\eta(x)|\le\delta$。合并后的线性组合误差为 $\sum_x a_L^{\boldsymbol w}(x)\eta(x)$，最坏绝对值恰为 $\delta T_{\boldsymbol w,L}$，其中

$$
T_{\boldsymbol w,L}=\sum_x|a_L^{\boldsymbol w}(x)|
=\sum_{q=0}^L b_{\boldsymbol w,q}|c_{\boldsymbol w,L-q}|.
$$

等号由选择 $\eta(x)=\delta\operatorname{sign}a_L^{\boldsymbol w}(x)$（零权重点任取）达到。重新令 $t=L-q$ 并除以 $L^{d-1}$，对每个固定 $t$，$b_{\boldsymbol w,L-t}/L^{d-1}\to K_{\boldsymbol w}$；超出求和范围的项取零。由 77.2 的统一多项式界以及 $\sum_t|c_{\boldsymbol w,t}|<\infty$，可数和的支配收敛直接给

$$
\boxed{\lim_{L\to\infty}\frac{T_{\boldsymbol w,L}}{L^{d-1}}
=K_{\boldsymbol w}\sum_{t\ge0}|c_{\boldsymbol w,t}|.}
$$

由于 $c_{\boldsymbol w,0}=1$，右端严格正。这证明对于固定正整数各向异性权重（公因子已约掉），确定噪声放大仍有精确的 $L^{d-1}$ 量级，不会因为某些方向具有更高权重便自动降到较少临界方向的次数。常数则真实依赖所有权重。

## 77.4 权重 (1,2) 的显式计算

取 $d=2,(w_1,w_2)=(1,2)$。消去分子的一项 $1-z$ 后，

$$
C_{\boldsymbol w}(z)=\frac{1-z^2}{(1-z/2)(1-z^2/2)}.
$$

由于 $(1-z^2)/(1-z^2/2)=\sum_{j\ge0}v_jz^{2j}$，乘以 $(1-z/2)^{-1}$ 后，对 $k\ge0$ 有

$$
c_{\boldsymbol w,2k}=4^{-k}\left(1-\sum_{j=1}^k2^j\right)=3\cdot4^{-k}-2^{1-k},
\qquad c_{\boldsymbol w,2k+1}=\tfrac12 c_{\boldsymbol w,2k}.
$$

偶数序列首项为一，其余均为负（因为 $3-2^{k+1}<0$ 当 $k\ge1$）。所以

$$
\sum_{k\ge0}|c_{\boldsymbol w,2k}|=1+\sum_{k\ge1}(2^{1-k}-3\cdot4^{-k})=2,
\qquad \sum_{t\ge0}|c_{\boldsymbol w,t}|=3.
$$

$K_{\boldsymbol w}=1/8$，从而确定性最坏噪声放大系数 $T_{(1,2),L}\sim3L/8$，小于等权二维的首项 $L/2$，但增长次数相同。

注意 $q$ 是加权层级，不是第一章的普通总层级。因此每个节点仍须按 $2^{-|\boldsymbol j|_1}$ 计算具体权重；只将 $q$ 作为点权重的指数会得到错误的总变差及随机噪声方差。

## 77.5 习题

<div data-mb-exercise="ch77-ex01">

推导整数加权网格的合并节点权重与 $C_{\boldsymbol w}$ 生成函数；证明它具有指数衰减的系数，并推导两种绝对和的可和性。

</div>

<div data-mb-exercise="ch77-ex02">

推导归一化加权层计数生成函数 $B_{\boldsymbol w}$，并证明在最大公因子为一时只有 $z=1$ 具有 $d$ 阶极点。

</div>

<div data-mb-exercise="ch77-ex03">

通过部分分式及系数比较证明 $b_{\boldsymbol w,q}$ 的首项常数和增长上界，明确一维的退化情形。

</div>

<div data-mb-exercise="ch77-ex04">

证明确定性最坏噪声放大系数等于 $T_{\boldsymbol w,L}$ 及其精确渐近。解释为何其次数仍是总维数减一。

</div>

<div data-mb-exercise="ch77-ex05">

取权重 $(1,2)$，推导偶数与奇数系数的显式闭式，计算总绝对和以及 $T_{(1,2),L}$ 的首项常数。

</div>

[本章习题解答](SOLUTIONS.md#第七十七章)
