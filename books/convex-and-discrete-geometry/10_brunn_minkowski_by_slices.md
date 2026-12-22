# 第十章　把截面对齐，体积的几次方根就变成凹的

把一个又窄又高的长方形与一个又宽又矮的长方形作 Minkowski 平均，即从两个图形各取一点，再取两点的中点。新的长方形可能比两个旧长方形都大。要把这种现象推广到没有平边的凸体，不能只按相同高度配对，因为两个凸体在相同高度截得的体积不一定相近。下面按累计体积配对截面；体积变化的尺度恰好补偿切片宽度的变化。

## 10.1 按体积进度配对一叠截面

记 $\operatorname{vol}_d$ 为 $\mathbb R^d$ 中的 Lebesgue 体积。沿用第四章对 Minkowski 和及非负数乘的定义。本章讨论非空紧凸集，称其中有非空内部者为**凸体**。为按第一坐标切片，对 $K\subset\mathbb R^d$ 和 $s\in\mathbb R$ 记
$$
K_s=\{z\in\mathbb R^{d-1}:(s,z)\in K\}.
$$
若 $K$ 是凸体，第一坐标的投影为闭区间 $[s_-,s_+]$，且任一内部高度的切片 $K_s$ 都有正的 $(d-1)$ 维体积。为看见这一点，取 $K$ 的一个球形内点邻域。若其中心的高度不是 $s$，则在 $s$ 另一侧选 $K$ 中一点，把该邻域以凸组合缩到高度 $s$ 的周围；相应组合仍在 $K$ 并包含一个小球。用 Fubini 可将 $d$ 维体积写为各切片体积的积分。

切片之间有两条包含关系。若两个高度 $s_0,s_1$ 在同一凸集 $K$ 上，则
$$
(1-\lambda)K_{s_0}+\lambda K_{s_1}
 \subset K_{(1-\lambda)s_0+\lambda s_1}.
\tag{10.1}
$$
若切片各来自 $K,L$，对 $C=(1-\lambda)K+\lambda L$ 则有
$$
(1-\lambda)K_s+\lambda L_t\subset C_{(1-\lambda)s+\lambda t}.
\tag{10.2}
$$
这两式都直接代入 Minkowski 组合的定义得到。把两式分开写，是因为第一条用来证明各截面体积连续，第二条才真正比较两个不同凸体。

## 10.2 用一维配对完成归纳

**定理 10.1（凸集的 Brunn–Minkowski 不等式）。** 设 $d\ge1$，$K,L\subset\mathbb R^d$ 非空、紧且凸。对任意 $0\le\lambda\le1$，
$$
\operatorname{vol}_d((1-\lambda)K+\lambda L)^{1/d}
 \ge (1-\lambda)\operatorname{vol}_d(K)^{1/d}
       +\lambda\operatorname{vol}_d(L)^{1/d}.
\tag{10.3}
$$

**证明。** 当 $d=1$ 时，$K,L$ 是闭区间（也允许退化为点），组合的长度等于两长度的加权和。下面设 $d\ge2$，并假设结论已经在 $m=d-1$ 维成立。先对 $d$ 维体积都是 $1$ 的两个凸体 $K,L$ 证明组合体积至少为 $1$；$\lambda=0,1$ 已有等号，只需考察中间的权重。

记 $a(s)=\operatorname{vol}_m(K_s)$、$b(t)=\operatorname{vol}_m(L_t)$，其中 $s,t$ 分别处在各自投影区间的内部。在每个区间内部，它们正且连续：式 (10.1) 与归纳假设给出 $a^{1/m}$、$b^{1/m}$ 为实值凹函数，而实值凹函数在开区间内连续（局部割线斜率被两侧较长割线的斜率控制）。定义累计体积
$$
F_K(s)=\int_{-\infty}^s a(v)\,dv,\qquad
F_L(t)=\int_{-\infty}^t b(w)\,dw,
$$
这里延用切片体积的一般定义，空切片体积取零。两者从投影区间的内部严格递增到 $(0,1)$，且连续可微、导数为正。对 $0<u<1$，分别取反函数 $s(u),t(u)$，即把各自下方都累到体积 $u$ 的两层高度配在一起。这些高度随 $u$ 变化的速度是
$$
s'(u)=\frac1{a(s(u))},\qquad t'(u)=\frac1{b(t(u))}.
$$
记 $r(u)=(1-\lambda)s(u)+\lambda t(u)$。它严格递增且连续可微。令 $C=(1-\lambda)K+\lambda L$，$c(r)=\operatorname{vol}_m(C_r)$。将式 (10.2) 和 $m$ 维归纳假设结合，得
$$
c(r(u))\ge
 \bigl((1-\lambda)a(s(u))^{1/m}+\lambda b(t(u))^{1/m}\bigr)^m .
$$
把 $\alpha=a(s(u))^{1/m}$、$\beta=b(t(u))^{1/m}$ 代入，利用 $v\mapsto v^{-m}$ 在 $(0,\infty)$ 上凸，得到
$$
\begin{aligned}
c(r(u))\,r'(u)
&\ge ((1-\lambda)\alpha+\lambda\beta)^m
      \bigl((1-\lambda)\alpha^{-m}+\lambda\beta^{-m}\bigr)\\
&\ge 1 .
\end{aligned}
\tag{10.4}
$$
对 $u\in[\varepsilon,1-\varepsilon]$ 积分，用一维换元推得 $\operatorname{vol}_d(C)\ge1-2\varepsilon$。令 $\varepsilon\downarrow0$ 就得到体积至少为 $1$。限制在紧子区间换元，也避免了在投影端点要求反函数导数有限。

对体积为任意正数的凸体，令 $k=\operatorname{vol}_d(K)^{1/d}$、$\ell=\operatorname{vol}_d(L)^{1/d}$，则 $K/k,L/\ell$ 的体积都为 $1$。令 $M=(1-\lambda)k+\lambda\ell>0$，取 $\theta=\lambda\ell/M$。所考察的组合写为
$$
(1-\lambda)K+\lambda L
 =M\bigl((1-\theta)K/k+\theta L/\ell\bigr).
$$
体积在缩放下乘 $M^d$，单位体积的结论便给出式 (10.3)。终于，对可能没有内部的 $K,L$，把两者都换成各自加上 $\varepsilon B_d$，其中 $B_d$ 是闭单位球。它们是凸体，所得组合恰为 $C+\varepsilon B_d$。取 $\varepsilon\downarrow0$ 的递减序列，这三个紧集列分别下降到 $K,L,C$，且第一项体积有限。由测度从上连续可取极限，得到原式。这也完成了对所有紧凸集的维数归纳。

证明的关键不是每一层都更厚：厚切片的高度变化恰好较慢。式 (10.4) 同时乘上截面下界和高度速度之后，才得到不依赖于原形状的常数 $1$。

**例题 10.2（中点集合可以更大）。** 求两个单位面积长方形的等权组合的面积。

**解。** 将边长 $2,1/2$ 的轴向长方形和边长 $1/2,2$ 的轴向长方形作等权组合。每个坐标的区间按端点平均，故得到边长 $5/4$ 的正方形，面积为 $25/16$，严格超过原来各自的面积 $1$。反过来，若 $L=b+aK$、$a>0$，则凸性给出 $(1-\lambda)K+\lambda L=\lambda b+(1-\lambda+\lambda a)K$，式 (10.3) 取等号。本章没有断言所有等号情形都已分类。

## 10.3 加球以后，体积根的增长越来越慢

**推论 10.3（平行体积的凹性）。** 对非空紧凸集 $K\subset\mathbb R^d$，记 $\kappa_d=\operatorname{vol}_d(B_d)$。函数
$$
\Phi_K(r)=\operatorname{vol}_d(K+rB_d)^{1/d},\qquad r\ge0,
$$
为凹函数，且满足
$$
\Phi_K(r)\ge \operatorname{vol}_d(K)^{1/d}+r\kappa_d^{1/d}.
\tag{10.5}
$$

**证明。** 由凸性，$(1-\lambda)K+\lambda K=K$，并且两个同心球的 Minkowski 和的半径是半径之和。所以 $K+r_0B_d,K+r_1B_d$ 的组合正好是半径取相同加权平均的平行体，再用式 (10.3) 得凹性。为得式 (10.5)，把定理在 $\lambda=1/2$ 的结论乘 $2$，即知两个紧凸集的 Minkowski 和的体积根至少等于两个体积根之和。用于 $K$ 与 $rB_d$ 即得。

下章会证明，这个看似只涉及整体体积的下界可以在 $r=0$ 处读成周长或表面积的下界。想进一步比较切片证明与其他证明，可对照 Richard Gardner 的 [The Brunn–Minkowski Inequality](https://sites.stat.washington.edu/jaw/COURSES/520s/523/HO.523.20/Gardner.BullAMS.02.pdf) 与 Rolf Schneider 的 [Convex Bodies: The Brunn–Minkowski Theory](https://doi.org/10.1017/CBO9781139003858)。

## 习题

[查看本章题解](SOLUTIONS.md#第十章)

<div data-mb-exercise="ch10-ex01">

**练习 10.1。** 两个轴向盒子的正边长分别是 $(a_1,\ldots,a_d)$、$(b_1,\ldots,b_d)$。不用定理 10.1，直接用加权算术—几何平均证明它们的 Brunn–Minkowski 不等式，并说明 $0<\lambda<1$ 时何时取等号。

</div>

<div data-mb-exercise="ch10-ex02">

**练习 10.2。** 设 $d\ge2$，凸锥的底为 $\mathbb R^{d-1}\times\{0\}$ 中的凸体 $L$，尖端为 $(p,h)$，$h>0$。求高度 $s$ 的截面及锥体积，并说明横向移动尖端是否改变体积。

</div>

<div data-mb-exercise="ch10-ex03">

**练习 10.3。** 在 $\mathbb R^2$ 中，令 $K=[0,1]\times\{0\}$、$L=\{0\}\times[0,1]$。求 $(1-\lambda)K+\lambda L$ 的面积并比较式 (10.3) 两边。找一对同为线段但任意 $\lambda$ 都取等号的例子。

</div>

<div data-mb-exercise="ch10-ex04">

**练习 10.4。** 设 $d\ge2$，对 $d$ 维凸体 $K$ 证明其内部高度的截面体积函数 $a(s)$ 对数凹，即
$$
a((1-\lambda)s_0+\lambda s_1)\ge a(s_0)^{1-\lambda}a(s_1)^\lambda .
$$
并写出单位球的截面体积，检验它的 $(d-1)$ 次方根确是凹函数。

</div>

<div data-mb-exercise="ch10-ex05">

**练习 10.5。** 当 $K$ 为非空紧凸集时，证明 $r>0$ 上的差商 $(\Phi_K(r)-\Phi_K(0))/r$ 不增，且当 $r\to\infty$ 时趋于 $\kappa_d^{1/d}$。若 $K$ 是一个球，求这个差商在任意 $r$ 的值。

</div>
