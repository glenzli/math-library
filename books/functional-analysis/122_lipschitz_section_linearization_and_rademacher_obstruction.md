# 第一百二十二章 Lipschitz 截面的有限维线性化与 Rademacher 阻碍

第121章证明可分 Banach 商具有连续齐次截面，但连续性远弱于 Lipschitz 性。本章说明，对于有限维目标，任何定义在开邻域中的 Lipschitz 截面都可以通过局部平滑及微分导出一个同样范数界的线性右逆。应用第120章的最优有限维线性截面下界，立刻得到 Rademacher 满射不仅没有有界线性右逆，甚至不存在定义在任何非空开邻域上的 Lipschitz 截面。

## 122.1 有限维方向上平滑 Banach 值截面

设 $T:X\to Y$ 为实 Banach 空间间有界线性满射，$E\subseteq Y$ 为非零有限维子空间，并以 $Y$ 的范数赋予 $E$。设存在某 $y_0\in Y$ 和 $\delta>0$，以及截面 $R:B_Y(y_0,\delta)\to X$，满足

$$
TR(y)=y,\qquad \|R(y)-R(z)\|\le L\|y-z\| .
$$

这是整个邻域内任意两点之间的 Lipschitz 界，而不只是从某固定点出发的一点增长界。令

$$
S(e)=R(y_0+e)-R(y_0),\quad e\in E, \ \|e\|<\delta .
$$

则 $S(0)=0$、$TS(e)=e$、$S$ 仍是 $L$-Lipschitz。因为 $E$ 有限维，可选择线性坐标与其对应 Lebesgue 测度。在 $E$ 上取非负 $\phi\in C_c^\infty(E)$，积分为一，支撑于足够小的范数球 $\|u\|<\delta/4$，必要时取偶对称的光滑 bump；这由有限维范数等价性与 Euclid bump 构造直接保证。

对 $\|e\|<\delta/4$，定义 Banach 值局部卷积

$$
S_\phi(e)=\int_E\phi(u)S(e-u)\,du.
$$

积分存在，因为被积函数连续且支撑紧，在有限维空间上可用 Banach 值 Riemann 积分构造（亦可视为 Bochner 积分）。当 $e$ 和 $e+h$ 都在此较小球内，有

$$
\|S_\phi(e+h)-S_\phi(e)\|\le L\|h\|.
$$

因此平滑步骤没有增大 Lipschitz 常数。

## 122.2 卷积微分给出线性右逆

为严格微分，在 $\|e\|<\delta/4$ 上换元写为 $S_\phi(e)=\int_K\phi(e-v) S(v)dv$，其中 $K$ 取含所有有效支撑的固定紧球（例如半径 $3\delta/4$）。在该球内 $S$ 连续有界。利用标量光滑核在紧集上的一阶 Taylor 一致余项，可在积分下逐坐标微分，甚至任意阶微分。因此 $S_\phi$ 在此球内光滑，导数为有界线性映射。特别

$$
A=D S_\phi(0):E\to X,\qquad \|A\|\le L.
$$

最后的范数界来自平滑映射的 Lipschitz 性：方向 $h$ 上差商的范数不超过 $L\|h\|$，取极限即得。由于 $T$ 有界线性可与积分交换，另有

$$
T S_\phi(e)=\int_E\phi(u)(e-u)\,du=e-c_\phi,
\quad c_\phi=\int_Eu\phi(u)du.
$$

若核为偶函数则 $c_\phi=0$，但无论是否偶对称，微分均给 $T A h=h$ 对 $h\in E$ 成立。

**定理 122.1。** 如果一个有界线性满射在某非空开邻域存在 $L$-Lipschitz 截面，则对目标中的每个有限维子空间 $E$，存在范数至多 $L$ 的线性提升 $A:E\to X$，满足 $T A$ 为该子空间的自然嵌入。

**证明。** 第122.1节先将原截面限制于 $y_0+E$ 的小球并作局部卷积，该卷积保持 Lipschitz 常数。第122.2节通过在平滑核上微分得到 $A$；因 $T S_\phi(e)$ 是线性自然嵌入加常向量，微分恰恢复嵌入。该证明只在有限维方向微分，不要求原截面可微，也不要求 Banach 值目标 $X$ 有 Radon–Nikodym 性质。

## 122.3 Rademacher 满射没有任何局部 Lipschitz 截面

回顾第119章 $T:L^\infty[0,1]\to\ell^2$，$Tf=(\mathbb E[f r_j])_j$。第120章已证明前 $n$ 个坐标的截断算子 $T_n:L^\infty\to\ell^2_n$ 的任何线性右逆范数至少 $\sqrt n$。现在假设 $T$ 存在某个开球上的 Lipschitz 截面，常数 $L<\infty$。对每个 $n$，第122.1节取 $E=\operatorname{span}(e_1,\ldots,e_n)$，得到 $A_n:E\to L^\infty$ 满足 $T A_n$ 自然嵌入，故 $T_nA_n=I_E$，且 $\|A_n\|\le L$。于是

$$
\sqrt n\le\|A_n\|\le L\qquad(n\ge1),
$$

矛盾。所以 $T$ 在任何非空开球上都不存在 Lipschitz 截面。

反过来，对固定的 $n$，任意定义在 $\ell^2_n$ 非空开球上的 Lipschitz 右逆其常数至少 $\sqrt n$（用定理取 $E=\ell^2_n$）；标准 Rademacher 和的线性右逆范数恰为 $\sqrt n$，所以在有限维截断问题中，非线性也不能改善局部 Lipschitz 常数的最优量级。这不排除第120章那样具有统一一点范数界的非线性截面。

## 122.4 齐次截面的非一致连续性

第121章确实构造了一个对 $T$ 的连续实齐次截面 $R$，且 $\|R(y)\|\le C\|y\|$，其中 $C$ 不依赖维数。这与上一节并不冲突：连续性不要求在邻域内具有同一个 Lipschitz 常数。

更强地，若一个实齐次截面在整个 $Y$ 上一致连续，则它必全局 Lipschitz。事实上由一致连续性取 $a>0$ 使 $\|u-v\|\le a$ 蕴含 $\|R(u)-R(v)\|\le1$（可先取得严格小于某阈值的条件再将阈值减半）。对任意 $y\ne z$ 取 $\lambda=a/\|y-z\|>0$，由齐次性，

$$
\|R(y)-R(z)\|=\lambda^{-1}\|R(\lambda y)-R(\lambda z)\|
\le a^{-1}\|y-z\|.
$$

因此 Rademacher 例中任何实齐次截面都不可能在全空间上一致连续。这并不排除在某些紧集上一致连续；连续映射在紧集上必如此。它也不直接否定非齐次截面的全空间一致连续性，因为最后一步使用了齐次性，不应去掉假设。

## 习题

<div data-mb-exercise="ch122-ex01">

证明局部卷积 $S_\phi$ 的 Lipschitz 常数不超过 $S$ 的常数。指出为何卷积必须限制到原邻域内的较小球。

</div>
<div data-mb-exercise="ch122-ex02">

严格说明 Banach 值卷积在有限维变量上可微，给出导数的积分表达式并利用差商证明导数算子范数不超过 $L$。

</div>
<div data-mb-exercise="ch122-ex03">

设 $T:X\to Y$ 为有界线性满射，$Y$ 本身有限维。证明存在 Lipschitz 局部截面当且仅当存在有界线性右逆，并比较二者最优常数。

</div>
<div data-mb-exercise="ch122-ex04">

对于前25个 Rademacher 系数组成的截断算子，求定义在任意非空开球上的 Lipschitz 截面的最小可能 Lipschitz 常数，给出达到它的截面。

</div>
<div data-mb-exercise="ch122-ex05">

证明实齐次映射在全空间一致连续时必全局 Lipschitz；对第121章的 Rademacher 连续齐次截面说明为什么它不能是一致连续的，但在原点满足线性增长界。

</div>

[本章习题解答](SOLUTIONS.md#第一百二十二章)
