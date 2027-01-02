# 第一百二十二章 Lipschitz 截面的有限维线性化与 Rademacher 阻碍

第121章证明可分 Banach 商具有连续齐次截面，但连续性不必蕴含 Lipschitz 连续性。本章研究有限维方向上的线性化：，任何定义在开邻域中的 Lipschitz 截面经局部平滑及微分可得到具有相同范数上界的线性提升。应用第120章的最优有限维线性截面下界，可证明 Rademacher 满射不仅没有有界线性右逆，甚至不存在定义在任何非空开邻域上的 Lipschitz 截面。

## 122.1 有限维方向上平滑 Banach 值截面

设 $T:X\to Y$ 为实 Banach 空间间有界线性满射，$E\subseteq Y$ 为非零有限维子空间，并以 $Y$ 的范数赋予 $E$。设存在某 $y_0\in Y$ 和 $\delta>0$，以及截面 $R:B_Y(y_0,\delta)\to X$，满足

$$
TR(y)=y,\qquad \|R(y)-R(z)\|\le L\|y-z\| .
$$

此处的 Lipschitz 估计适用于定义域内任意两点，不仅是相对于某固定点的增长估计。令

$$
S(e)=R(y_0+e)-R(y_0),\quad e\in E, \ \|e\|<\delta .
$$

则 $S(0)=0$、$TS(e)=e$、$S$ 仍是 $L$-Lipschitz。由于 $E$ 有限维，可选择一组线性坐标并赋予相应 Lebesgue 测度。在 $E$ 上取非负 $\phi\in C_c^\infty(E)$，其积分为一，支撑于足够小的范数球 $\|u\|<\delta/4$，必要时可取偶对称的光滑核；这由有限维范数等价性与 欧氏空间上的光滑紧支撑函数的构造保证其存在。

对 $\|e\|<\delta/4$，定义 Banach 值局部卷积

$$
S_\phi(e)=\int_E\phi(u)S(e-u)\,du.
$$

该积分存在，因为被积函数连续且支撑紧，可以利用有限维空间上的 Banach 值 Riemann 积分定义（亦可视为 Bochner 积分）。当 $e$ 和 $e+h$ 均在此较小球内，有

$$
\|S_\phi(e+h)-S_\phi(e)\|\le L\|h\|.
$$

故平滑所得映射的 Lipschitz 常数不超过原常数。

## 122.2 卷积微分给出线性右逆

为证明可微性，在 $\|e\|<\delta/4$ 上换元写为 $S_\phi(e)=\int_K\phi(e-v) S(v)dv$，其中 $K$ 取为包含所有非零被积项支撑的固定紧球（例如半径 $3\delta/4$）。在该球内 $S$ 连续有界。利用标量光滑核在紧集上的一阶 Taylor 一致余项，可在积分号下对各坐标逐次微分任意阶。故 $S_\phi$ 在上述小球内光滑，导数为有界线性映射。特别

$$
A=D S_\phi(0):E\to X,\qquad \|A\|\le L.
$$

导数范数界由平滑映射的 Lipschitz 性给出：方向 $h$ 上差商的范数不超过 $L\|h\|$，取极限即得所需估计。由于 $T$ 为有界线性算子可与积分交换，从而

$$
T S_\phi(e)=\int_E\phi(u)(e-u)\,du=e-c_\phi,
\quad c_\phi=\int_Eu\phi(u)du.
$$

若核为偶函数则 $c_\phi=0$，但无论是否偶对称，对等式微分均得 $T A h=h$ 对 $h\in E$ 成立。

**定理 122.1。** 如果一个有界线性满射在某非空开邻域存在 $L$-Lipschitz 截面，则对目标中的每个有限维子空间 $E$，存在范数至多 $L$ 的线性提升 $A:E\to X$，满足 $T A$ 为该子空间的自然嵌入。

**证明。** 第122.1节先将原截面限制于 $y_0+E$ 的小球并作局部卷积，该卷积保持 Lipschitz 常数。第122.2节通过在平滑核上微分得到 $A$；因 $T S_\phi(e)$ 是线性自然嵌入加常向量，微分恰恢复嵌入。该证明只在有限维方向微分，不要求原截面可微，也不要求 Banach 值目标 $X$ 有 Radon–Nikodym 性质。

## 122.3 Rademacher 满射没有任何局部 Lipschitz 截面

回顾第119章 $T:L^\infty[0,1]\to\ell^2$，$Tf=(\mathbb E[f r_j])_j$。第120章已证明前 $n$ 个坐标的截断算子 $T_n:L^\infty\to\ell^2_n$ 的任何线性右逆范数至少 $\sqrt n$。反设 $T$ 存在某个开球上的 Lipschitz 截面，常数 $L<\infty$。对每个 $n$，应用第122.1节构造，取 $E=\operatorname{span}(e_1,\ldots,e_n)$，得到 $A_n:E\to L^\infty$ 满足 $T A_n$ 自然嵌入，故 $T_nA_n=I_E$，且 $\|A_n\|\le L$。于是

$$
\sqrt n\le\|A_n\|\le L\qquad(n\ge1),
$$

矛盾。因此 $T$ 在任何非空开球上都不存在 Lipschitz 截面。

另一方面，对固定的 $n$，任意定义在 $\ell^2_n$ 非空开球上的 Lipschitz 右逆的 Lipschitz 常数不小于 $\sqrt n$（用定理取 $E=\ell^2_n$）；由 Rademacher 和定义的标准线性右逆范数恰为 $\sqrt n$，因此此有限维截断问题的最优局部 Lipschitz 常数不能由非线性截面降低。这不排除第120章那样具有相对原点的统一线性增长界的非线性截面。

## 122.4 齐次截面的非一致连续性

第121章构造了 $T$ 的连续实齐次截面 $R$，且 $\|R(y)\|\le C\|y\|$，其中 $C$ 不依赖维数。这不与上节结论矛盾，因为连续性不蕴含局部 Lipschitz 连续性。

进一步，若一个实齐次截面在整个 $Y$ 上一致连续，则必为全局 Lipschitz。由一致连续性可取 $a>0$ 使 $\|u-v\|\le a$ 蕴含 $\|R(u)-R(v)\|\le1$（先取严格小于某阈值的条件，再将该阈值减半）。对任意 $y\ne z$ 取 $\lambda=a/\|y-z\|>0$，由齐次性，

$$
\|R(y)-R(z)\|=\lambda^{-1}\|R(\lambda y)-R(\lambda z)\|
\le a^{-1}\|y-z\|.
$$

因此 Rademacher 例中任何实齐次截面都不可能在全空间上一致连续。但连续截面在每个紧集上的限制均一致连续。该论证也不能直接否定非齐次截面的全空间一致连续性，因为上述证明依赖于齐次性。

## 习题

<div data-mb-exercise="ch122-ex01">

证明局部卷积 $S_\phi$ 的 Lipschitz 常数不超过 $S$ 的常数。说明为何卷积必须限制到原邻域内的较小球。

</div>
<div data-mb-exercise="ch122-ex02">

证明 Banach 值卷积在有限维变量上可微，给出导数的积分表达式并利用差商证明导数算子范数不超过 $L$。

</div>
<div data-mb-exercise="ch122-ex03">

设 $T:X\to Y$ 为有界线性满射，$Y$ 本身有限维。证明存在 Lipschitz 局部截面当且仅当存在有界线性右逆，并比较二者最优常数。

</div>
<div data-mb-exercise="ch122-ex04">

对于前25个 Rademacher 系数组成的截断算子，求定义在任意非空开球上的 Lipschitz 截面的最小可能 Lipschitz 常数，并构造达到该常数的截面。

</div>
<div data-mb-exercise="ch122-ex05">

证明实齐次映射在全空间一致连续时必全局 Lipschitz；对第121章的 Rademacher 连续齐次截面说明其为何不可能在全空间一致连续，但在原点满足线性增长界。

</div>

[本章习题解答](SOLUTIONS.md#第一百二十二章)
