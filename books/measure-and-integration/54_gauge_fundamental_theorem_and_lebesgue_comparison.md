# 第五十四章　Henstock–Kurzweil 积分基本定理与 Lebesgue 积分

Newton–Leibniz 公式常与一个额外条件一起出现：导函数连续，或者至少绝对可积。然而给定一个处处可微函数，定义已经在每一点提供了一条“距离够近时，割线可用导数代替”的估计。把这个逐点尺度直接当成网径，就能将导数和变回函数增量。失去绝对可积时，并不一定失去积分值。

## 54.1 用导数的定义选网径

设 $F:[a,b]\to\mathbb R$ 连续，在内部除一个可数集外可微且导数有限。将两个端点也放进例外集 $E$；若 $f=F'$ 于 $[a,b]\setminus E$，并在 $E$ 上任给有限值，则

$$
\int_a^b f\,d_{\mathrm{HK}}x=F(b)-F(a).
$$

对非例外标签 $t$，给定 $\varepsilon>0$，用导数定义选 $\delta(t)$，使对 $|u-t|<\delta(t)$ 有

$$
|F(u)-F(t)-f(t)(u-t)|\le\varepsilon|u-t|.
$$

设标签 $t$ 的区间是 $[u,v]$。两端的线性化误差相加至多 $\varepsilon(v-u)$，故局部积分近似的总误差至多 $\varepsilon(b-a)$。对排为 $t_1,t_2,\ldots$ 的例外标签，连续性及 $f(t_j)$ 有限使我们可以另选小网径，令

$$
|F(u)-F(t_j)-f(t_j)(u-t_j)|<\varepsilon 2^{-j-2}
$$

对附近的 $u$ 成立。一段上两端之差贡献至多 $2\varepsilon 2^{-j-2}$；同一标签出现在至多两段中，因为所有非退化段的内部互不相交，并且必须都含这个标签。于是所有例外的总误差至多 $\varepsilon$。最后将各段的 $F(v)-F(u)$ 望远镜相消，并任意缩小 $\varepsilon$。导函数不用有界，也未使用 $\int |f|$ 的存在性。

## 54.2 Lebesgue 可积函数没有被排除

先给一个上和估计。设 $g:[a,b]\to[0,\infty)$ 处处有限且 Lebesgue 可积。给定 $\eta>0$，按 $g$ 的值划分为 $E_k=\{(k-1)\eta\le g<k\eta\}$，$k\ge1$。Lebesgue 测度的外正则性给相对开集 $O_k\supset E_k$，可使

$$
|O_k\setminus E_k|<\frac{\varepsilon\,2^{-k}}{k\eta}.
$$

对 $t\in E_k$，选网径使以它为标签的细区间都落在 $O_k$ 中。该类区间内部互不相交，总长不超过 $|O_k|$。把每个标签值用 $k\eta$ 向上替换，得到对所有细分的一边估计

$$
S(g,P)\le\sum_{k\ge1} k\eta |O_k|
\le\int_a^b g(x)\,dx+\eta(b-a)+\varepsilon.
$$

对实的 Lebesgue 可积函数 $f$，取连续函数 $h$ 在 $L^1$ 中逼近它，把上式用到 $g=|f-h|$，并同时取能控制 $h$ 的 Riemann 和的网径。于是

$$
\left|S(f,P)-\int f(x)\,dx\right|
\le S(|f-h|,P)+\left|S(h,P)-\int h(x)\,dx\right|+\int|f-h|(x)\,dx.
$$

先让 $L^1$ 误差小，再让两种网径误差小，便有 HK 可积，且积分就是 Lebesgue 积分。这条推导只用 [连续函数的 $L^1$ 逼近](19_lusin_continuous_approximation_and_lp_density.md)、外正则性与 [网径的最小值](53_henstock_kurzweil_gauges_and_tagged_partitions.md)，不假定可积函数在每一点都良好。只要选择处处有限的代表，改变零测集上的值不影响这个结论。

## 54.3 非负时没有额外的条件收敛

如果非负可测 $g$ HK 可积且积分为有限值，但尚不知道它是否 Lebesgue 可积，则从 $g_M=\min(g,M)$ 开始。$g_M$ 在有限区间上有界，故其 Lebesgue 积分与 HK 积分相同。由 HK 单调性，

$$
\int g_M(x)\,dx\le\int g\,d_{\mathrm{HK}}x.
$$

再用单调收敛得到 $\int g(x)\,dx<\infty$ 和两个积分相同。在处处有限的实可测函数范围内，$f$ 和 $|f|$ 都 HK 可积当且仅当 $f\in L^1$。因此 HK 超出 Lebesgue $L^1$ 的部分来自符号抵消，而不是让非负的无穷面积变成有限。

## 54.4 一个处处可微的非绝对可积例子

令 $F(0)=0$、$F(x)=x^2\sin(x^{-2})$ 对 $0<x\le1$。在零点有 $F'(0)=0$，而在 $x>0$ 有

$$
F'(x)=2x\sin(x^{-2})-\frac{2}{x}\cos(x^{-2}).
$$

第一项绝对可积；第二项的绝对值积分换元 $t=x^{-2}$ 后为 $\int_1^\infty|\cos t|\,dt/t$。在每个离 $2\pi k$ 不超过 $\pi/3$ 的区间里，$|\cos t|\ge1/2$，这些区间的贡献下界与调和级数同阶，故发散。因此 $F'\notin L^1$；然而 54.1 立即给出 $\int_0^1 F'\,d_{\mathrm{HK}}x=\sin 1$。这个例子还说明，导数问题不能靠统一的矩形网格一概解决，因为 $F'$ 无界。

## 54.5 习题

<div data-mb-exercise="ch54-ex01">

取 $F(x)=\sqrt x$ 在 $[0,1]$ 上。给它的导数在零点任意指定一个有限值，用 54.1 求 HK 积分，再直接核对 Lebesgue 积分。

</div>

<div data-mb-exercise="ch54-ex02">

令 $F(0)=0$、$F(x)=x^{1+\beta}\sin(x^{-\gamma})$，其中 $\beta,\gamma>0$。证明 $F'$ 在 $[0,1]$ 上 HK 可积，且 $F'\in L^1$ 当且仅当 $\gamma<\beta+1$。

</div>

<div data-mb-exercise="ch54-ex03">

在 $[0,1]$ 上令 $g(0)=0$，而对 $x\in(2^{-n-1},2^{-n}]$ 令 $g(x)=2^n$，$n=0,1,\ldots$。证明该非负函数不可能有有限 HK 积分。

</div>

<div data-mb-exercise="ch54-ex04">

标准 Cantor 阶梯函数 $C$ 在 Cantor 集之外局部恒定，且 $C(0)=0$、$C(1)=1$。说明 54.1 不能只假定“导数与给定的 $f$ 几乎处处一致”。选一个明确的 $f$ 造成反例。

</div>

<div data-mb-exercise="ch54-ex05">

给 $f(x)=\sin(1/x)/x$ 在 $0<x\le1$ 的表达式，并置 $f(0)=0$。用换元和分部积分构造它在 $[0,1]$ 上的连续原函数（零点不必可微），求 HK 积分的一个收敛积分表示，并证明 $f\notin L^1$。

</div>

[本章习题解答](SOLUTIONS.md#第五十四章)
