# 第五十四章　Henstock–Kurzweil 积分基本定理与 Lebesgue 积分

HK 积分的逐点网径构造使导数定义中的局部线性化误差可以直接用于积分和的估计，从而建立 Newton–Leibniz 公式。该公式允许导函数不连续甚至不绝对可积。本章进一步证明 Lebesgue 可积函数必为 HK 可积，并比较非负函数、绝对收敛与条件收敛的情形。

## 54.1 HK 积分的 Newton–Leibniz 公式

设 $F:[a,b]\to\mathbb R$ 连续，在区间内部除可数个点外具有有限导数。将两个端点也纳入例外集 $E$；若 $f=F'$ 于 $[a,b]\setminus E$，并在 $E$ 上任给有限值，则

$$
\int_a^b f\,d_{\mathrm{HK}}x=F(b)-F(a).
$$

对非例外标签 $t$，给定 $\varepsilon>0$，根据导数的定义选取 $\delta(t)$，使对 $|u-t|<\delta(t)$ 有

$$
|F(u)-F(t)-f(t)(u-t)|\le\varepsilon|u-t|.
$$

设标签 $t$ 的区间是 $[u,v]$。两端线性化误差的绝对值之和不超过 $\varepsilon(v-u)$，故所有非例外标签的区间上的总误差不超过 $\varepsilon(b-a)$。对排为 $t_1,t_2,\ldots$ 的例外标签，连续性及 $f(t_j)$ 有限保证可另取充分小的网径，令

$$
|F(u)-F(t_j)-f(t_j)(u-t_j)|<\varepsilon 2^{-j-2}
$$

对附近的 $u$ 成立。每个子区间两端的线性化误差之和不超过 $2\varepsilon 2^{-j-2}$；同一标签至多对应两个非退化子区间，因为所有非退化段的内部互不相交，并且均须包含该标签。于是所有例外标签的总误差至多 $\varepsilon$。最后将各段的 $F(v)-F(u)$ 依次相消，得到任意合格细分的总积分和与 $F(b)-F(a)$ 的差的绝对值不超过 $\varepsilon(b-a+1)$；再任意缩小 $\varepsilon$，即得所述 HK 积分。不要求导函数有界，也不要求 $\int |f|$ 的存在性。

## 54.2 Lebesgue 可积函数的 HK 可积性

先建立非负函数的积分和上界。设 $g:[a,b]\to[0,\infty)$ 处处有限且 Lebesgue 可积。给定 $\eta>0$ 及 $\varepsilon>0$，按 $g$ 的函数值分层为 $E_k=\{(k-1)\eta\le g<k\eta\}$，$k\ge1$。Lebesgue 测度的外正则性保证存在相对开集 $O_k\supset E_k$，可使

$$
|O_k\setminus E_k|<\frac{\varepsilon\,2^{-k}}{k\eta}.
$$

对 $t\in E_k$，选网径使以它为标签的细区间都落在 $O_k$ 中。相应子区间的内部互不相交，故长度之和不超过 $|O_k|$。用 $k\eta$ 作为该层标签处的函数值上界，得到对任意满足该网径的细分的上界估计

$$
S(g,P)\le\sum_{k\ge1} k\eta |O_k|
\le\int_a^b g(x)\,dx+\eta(b-a)+\varepsilon.
$$

对实值 Lebesgue 可积函数 $f$，取连续函数 $h$ 在 $L^1$ 中逼近该函数，将上述估计应用于 $g=|f-h|$，并同时选取控制 $h$ 的 Riemann 和的网径。于是

$$
\left|S(f,P)-\int f(x)\,dx\right|
\le S(|f-h|,P)+\left|S(h,P)-\int h(x)\,dx\right|+\int|f-h|(x)\,dx.
$$

先使 $L^1$ 近似误差任意小，再选取同时满足两种积分和误差要求的网径，便得 HK 可积性及其积分等于 Lebesgue 积分。这条推导只用 [连续函数的 $L^1$ 逼近](19_lusin_continuous_approximation_and_lp_density.md)、外正则性与 [网径的最小值](53_henstock_kurzweil_gauges_and_tagged_partitions.md)，不要求可积函数连续或有界。只要采用处处有限的代表元，在零测集上修改函数值不改变积分。

## 54.3 非负 HK 积分与绝对可积性

如果非负可测 $g$ HK 可积且积分为有限值，为证明其 Lebesgue 可积性，先取 $g_M=\min(g,M)$。$g_M$ 在有限区间上有界，由上一节，其 Lebesgue 积分存在且与 HK 积分相等。由 HK 单调性，

$$
\int g_M(x)\,dx\le\int g\,d_{\mathrm{HK}}x.
$$

由单调收敛定理得 $\int g(x)\,dx<\infty$ 和两个积分相等。在处处有限的实可测函数范围内，$f$ 和 $|f|$ 都 HK 可积当且仅当 $f\in L^1$。因此在可测函数范围内，HK 积分相对于 Lebesgue $L^1$ 的推广来自非绝对收敛的积分，而非非负发散积分的重新赋值。

## 54.4 HK 可积而非 Lebesgue 绝对可积的导函数

令 $F(0)=0$、$F(x)=x^2\sin(x^{-2})$ 对 $0<x\le1$。在零点有 $F'(0)=0$，而在 $x>0$ 有

$$
F'(x)=2x\sin(x^{-2})-\frac{2}{x}\cos(x^{-2}).
$$

第一项绝对可积；第二项的绝对值积分换元 $t=x^{-2}$ 后为 $\int_1^\infty|\cos t|\,dt/t$。在以 $2\pi k$ 为中心、半径为 $\pi/3$ 的区间上，$|\cos t|\ge1/2$，各区间上的积分有与调和级数各项成比例的下界，故发散。因此 $F'\notin L^1$；然而 54.1 立即给出 $\int_0^1 F'\,d_{\mathrm{HK}}x=\sin 1$。由于 $F'\notin L^1$，而有限区间上的有界可测函数必属于 $L^1$，故 $F'$ 无界，该导函数亦非通常意义下的 Riemann 可积函数。

## 54.5 习题

<div data-mb-exercise="ch54-ex01">

取 $F(x)=\sqrt x$ 在 $[0,1]$ 上。在零点给导函数任意指定一个有限值，用 54.1 求 HK 积分，再直接计算 Lebesgue 积分。

</div>

<div data-mb-exercise="ch54-ex02">

令 $F(0)=0$、$F(x)=x^{1+\beta}\sin(x^{-\gamma})$，其中 $\beta,\gamma>0$。证明 $F'$ 在 $[0,1]$ 上 HK 可积，且 $F'\in L^1$ 当且仅当 $\gamma<\beta+1$。

</div>

<div data-mb-exercise="ch54-ex03">

在 $[0,1]$ 上令 $g(0)=0$，而对 $x\in(2^{-n-1},2^{-n}]$ 令 $g(x)=2^n$，$n=0,1,\ldots$。证明该非负函数不可能有有限 HK 积分。

</div>

<div data-mb-exercise="ch54-ex04">

标准 Cantor 函数 $C$ 在 Cantor 集之外局部恒定，且 $C(0)=0$、$C(1)=1$。说明 54.1 不能将假设放宽为导数仅与给定的 $f$ 几乎处处一致。构造具体的 $f$ 作为反例。

</div>

<div data-mb-exercise="ch54-ex05">

给定函数 $f(x)=\sin(1/x)/x$（$0<x\le1$），并置 $f(0)=0$。利用变量替换和分部积分构造它在 $[0,1]$ 上的连续原函数（零点不必可微），给出其 HK 积分的收敛反常积分表示，并证明 $f\notin L^1$。

</div>

[本章习题解答](SOLUTIONS.md#第五十四章)
