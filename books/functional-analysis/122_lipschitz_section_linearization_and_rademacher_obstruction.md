# 第一百二十二章 Lipschitz 截面的有限维线性化与 Rademacher 系数算子的反例

第121章证明可分 Banach 商具有连续齐次截面，但连续性不必蕴含 Lipschitz 连续性。本章研究有限维方向上的线性化：，任何定义在开邻域中的 Lipschitz 截面经局部平滑及微分可得到具有相同范数上界的线性提升。应用第120章的最优有限维线性截面下界，可证明 Rademacher 满射不仅没有有界线性右逆，甚至不存在定义在任何非空开邻域上的 Lipschitz 截面。

## 122.1 Banach 值截面的有限维卷积平滑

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

对 $\|e\|<\delta/4$，核支撑上的 $u$ 满足 $\|u\|<\delta/4$，故 $\|e-u\|<\delta/2$，$S(e-u)$ 在原定义域中有意义。核支撑之外将被积函数取为零。所得被积函数连续（核在其支撑边界为零，且 $S$ 在相应紧集上有界）且紧支撑，故 Banach 值 Riemann 积分或 Bochner 积分均存在。当 $e$ 和 $e+h$ 均在该较小球内，由积分的范数估计、核非负及积分一得

$$
\|S_\phi(e+h)-S_\phi(e)\|\le L\|h\|.
$$

故平滑所得映射的 Lipschitz 常数不超过原常数。

## 122.2 卷积微分与有限维线性提升

为证明可微性，令 $K=\{v\in E:\|v\|\le 3\delta/4\}$。对 $\|e\|<\delta/4$，由换元 $v=e-u$ 得 $S_\phi(e)=\int_K\phi(e-v)S(v)dv$，其中核非零的 $v$ 均在 $K$ 中，且 $K$ 紧并包含于原定义域。固定 $e$，由光滑核一阶微分的连续性及有限维紧性，对充分小的 $h$，Taylor 余项 $\phi(e+h-v)-\phi(e-v)-D\phi(e-v)[h]$ 关于 $v\in K$ 一致为 $o(\|h\|)$。因 $S$ 在 $K$ 上有界，积分余项的范数亦为 $o(\|h\|)$，故 Fréchet 导数为 $D S_\phi(e)[h]=\int_K D\phi(e-v)[h]S(v)dv$。对高阶导数重复论证知其光滑。特别地

$$
A=D S_\phi(0):E\to X,\qquad \|A\|\le L.
$$

导数范数界由平滑映射的 Lipschitz 估计得到：对固定 $h\in E$ 及充分小的非零实数 $t$，有 $\|(S_\phi(th)-S_\phi(0))/t\|\le L\|h\|$，令 $t\to0$ 得 $\|Ah\|\le L\|h\|$。有界线性算子 $T$ 与 Bochner 积分交换，故

$$
T S_\phi(e)=\int_E\phi(u)(e-u)\,du=e-c_\phi,
\quad c_\phi=\int_Eu\phi(u)du.
$$

若核为偶函数则 $c_\phi=0$，但无论是否偶对称，对等式微分均得 $T A h=h$ 对 $h\in E$ 成立。

**定理 122.1。** 设 $X,Y$ 为实 Banach 空间且 $T:X\to Y$ 为有界线性满射。若其在某非空开邻域上存在 $L$-Lipschitz 截面，则对每个有限维子空间 $E\subset Y$，存在范数不超过 $L$ 的有界线性提升 $A:E\to X$，满足 $TA=\iota_E$，其中 $\iota_E:E\hookrightarrow Y$ 为自然嵌入。

**证明。** 当 $E=\{0\}$ 时取零映射即可。对非零 $E$，第122.1节先将原截面限制于 $y_0+E$ 的小球并作局部卷积，该卷积保持 Lipschitz 常数。第122.2节通过在平滑核上微分得到 $A$；因 $T S_\phi(e)$ 是线性自然嵌入加常向量，微分恰恢复嵌入。该证明只在有限维方向微分，不要求原截面可微，也不要求 Banach 值目标 $X$ 有 Radon–Nikodym 性质。

## 122.3 Rademacher 系数算子的局部 Lipschitz 截面不存在性

回顾第119章实 Banach 空间上的算子 $T:L^\infty[0,1]\to\ell^2$，$Tf=(\mathbb E[f r_j])_j$。令 $P_n:\ell^2\to\mathbb R^n$ 为前 $n$ 坐标投影，$\iota_n:\mathbb R^n\to\ell^2$ 为前 $n$ 坐标等距嵌入，记 $E=\iota_n(\mathbb R^n)$，目标 $\mathbb R^n$ 赋欧氏范数。第120章已证明 $T_n=P_nT$ 的每个线性右逆范数至少为 $\sqrt n$。反设 $T$ 存在某非空开球上的 Lipschitz 截面，常数为 $L<\infty$。应用122.1节构造得 $A_n:E\to L^\infty$ 满足 $TA_n=\iota_E$、$\|A_n\|\le L$；故 $T_n A_n\iota_n=I_{\mathbb R^n}$，并且 $A_n\iota_n$ 的范数等于 $\|A_n\|$。于是

$$
\sqrt n\le\|A_n\|\le L\qquad(n\ge1),
$$

矛盾。因此 $T$ 在任何非空开球上都不存在 Lipschitz 截面。

另一方面，对固定的 $n$，任意定义在 $\ell^2_n$ 非空开球上的 Lipschitz 右逆的 Lipschitz 常数不小于 $\sqrt n$（用定理取 $E=\ell^2_n$）；由 Rademacher 和定义的标准线性右逆范数恰为 $\sqrt n$，因此此有限维截断问题的最优局部 Lipschitz 常数不能由非线性截面降低。这不排除第120章那样具有相对原点的统一线性增长界的非线性截面。

## 122.4 齐次截面的非一致连续性

第121章构造了 $T$ 的连续实齐次截面 $R$，且 $\|R(y)\|\le C\|y\|$，其中 $C$ 不依赖维数。这不与上节结论矛盾，因为连续性不蕴含局部 Lipschitz 连续性。

进一步，任意实赋范空间间的正齐次映射 $R:Y\to X$（不要求线性）若在全空间上一致连续，则全局 Lipschitz 连续。由一致连续性，取 $a>0$，使 $\|u-v\|\le a$ 时 $\|R(u)-R(v)\|\le1$（先选严格阈值，再将其减半）。对任意 $y\ne z$，取 $\lambda=a/\|y-z\|>0$，则 $\|\lambda y-\lambda z\|=a$，由正齐次性有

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
