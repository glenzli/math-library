# 第一百三十章 有限维自由空间的度量逼近与 Banach 空间 BAP 等价

上一章通过有限网和局部权重证明紧倍增度量的自由空间具有一个依赖倍增常数的有界逼近性质。然而，若要研究一般 Banach 空间与其自由空间的逼近性质之间的关系，仅有依赖有限维几何的常数并不够：当有限秩近似的维数增大时，该常数可能随之发散。本章用对数截断、平滑卷积和有限维值域近似，证明任意有限维实 Banach 空间的自由空间具有范数一的度量逼近性质，再利用第126章的重心提升证明可分 Banach 空间和自由空间具有等价的有界逼近性质。

## 130.1 对数截断与近单位 Lipschitz 常数

设 $E$ 为有限维实 Banach 空间，$x\mapsto\delta_x\in\mathcal F(E)$ 为基点零的标准等距嵌入。我们首先证明对给定半径 $R>0$，可以在 $\|x\|\le R$ 保持原嵌入，同时将其截断成紧支撑 Lipschitz 映射而仅付出任意小的常数损失。

给定 $\epsilon>0$，令径向权重 $\chi:[0,\infty)\to[0,1]$ 为

$$
\chi(r)=
\begin{cases}
1,&0\le r\le R,\\
1-\epsilon\log(r/R),&R<r<R e^{1/\epsilon},\\
0,&r\ge R e^{1/\epsilon}.
\end{cases}
$$

它是非增函数，并满足对 $0<r\le s$，

$$
|\chi(r)-\chi(s)|\le\epsilon\log(s/r).
$$

事实上 $u\mapsto\chi(Re^u)$ 是将仿射函数限制在区间 $[0,1]$ 的截断函数，Lipschitz 常数至多 $\epsilon$；非增性显然。定义

$$
h(x)=\chi(\|x\|)\delta_x.
$$

在球 $\|x\|\le R$ 上等于 $\delta_x$，且支撑包含于 $\|x\|\le Re^{1/\epsilon}$，这个球因有限维而紧。若 $\|x\|=r\le s=\|y\|$ 且 $r>0$，将差分解为

$$
h(x)-h(y)=\chi(s)(\delta_x-\delta_y)+(\chi(r)-\chi(s))\delta_x.
$$

由 $\|\delta_x\|=r$ 和 $\|\delta_x-\delta_y\|=\|x-y\|$，

$$
\|h(x)-h(y)\|
\le\|x-y\|+\epsilon r\log(s/r)
\le\|x-y\|+\epsilon(s-r)
\le(1+\epsilon)\|x-y\|,
$$

其中 $\log u\le u-1$。若 $r=0$，$h(x)=0$，直接由 $\|h(y)\|\le\|y\|$ 得同样估计。交换两点即可处理所有情形。

因此任意半径上的原嵌入可延伸成紧支撑且 Lipschitz 常数不超过 $1+\epsilon$ 的映射。这里使用对数跨度，是因为普通线性截断在大半径区域中乘以 $\|\delta_x\|$ 后，不容易保证常数损失任意小。

## 130.2 有限维上的 Bochner 平滑与有限维像逼近

选择 $E$ 上的线性坐标及 Lebesgue 测度，令 $\rho$ 为非负光滑紧支撑函数，积分为1，支撑包含于 $\|u\|\le\delta$。定义

$$
H(x)=\int_E h(x-u)\rho(u)\,du.
$$

由于 $h$ 连续紧支撑，积分是 Bochner 积分。由其 Lipschitz 估计，

$$
\|H-h\|_\infty\le(1+\epsilon)\delta,\qquad
\operatorname{Lip}(H)\le1+\epsilon.
$$

但是 $H$ 未必已经取值于有限维空间。为了解决这一点，由 $h$ 紧支撑、连续，像为紧子集（加上域外的零值），因此对任意 $\eta>0$ 存在一个有限值 Borel 映射 $h_\eta:E\to\mathcal F(E)$，满足

$$
\|h_\eta-h\|_\infty\le\eta.
$$

具体可在 $h$ 的紧像中取有限 $\eta$-网，按最近候选的顺序进行 Borel 分区，并令支撑之外取零。于是 $h_\eta$ 有限值且紧支撑，取值张成一个有限维子空间。

令 $H_\eta=h_\eta*\rho$，则 $H_\eta$ 的值也都在这个有限维子空间内，且 $\|H_\eta-H\|_\infty\le\eta$。更重要的是平滑使两者的 Lipschitz 常数误差也受控制。换一种卷积表示，令 $b=h_\eta-h$，

$$
H_\eta(x)-H(x)=\int_E b(v)\rho(x-v)\,dv.
$$

于是

$$
\begin{aligned}
&\|(H_\eta-H)(x)-(H_\eta-H)(y)\|\\
&\quad\le\eta\int_E|\rho(x-v)-\rho(y-v)|dv\\
&\quad\le\eta\|x-y\|\int_E\|D\rho(w)\|_{E^*}dw.
\end{aligned}
$$

最后一步沿连接 $x-v$ 与 $y-v$ 的直线使用基本积分公式，再对 $v$ 积分并平移变量。导函数紧支撑，故 $C_\rho=\int\|D\rho(w)\|_{E^*}dw<\infty$。这个常数可依赖 $\delta$ 及 $E$ 的维数，但在固定平滑核下是有限的，而 $\eta$ 可以任意缩小。因此

$$
\operatorname{Lip}(H_\eta)\le1+\epsilon+\eta C_\rho.
$$

这条 Lipschitz 误差估计是有限值粗略近似再平滑的核心；直接用不连续的有限值函数 $h_\eta$ 进行自由空间线性化一般不合法。

## 130.3 有限维空间的自由空间具有 MAP

**定理。** 对每个有限维实 Banach 空间 $E$，自由空间 $\mathcal F(E)$ 具有度量逼近性质。

**证明。** 给定需逼近的有限点集 $F\subset E$，选择 $R$ 使其都位于半径 $R$ 球内。使用前两节构造 $H_\eta$，令 $\eta C_\rho\le\epsilon$，再中心化 $u(x)=H_\eta(x)-H_\eta(0)$，于是 $u(0)=0$、取值张成有限维，且 $\operatorname{Lip}(u)\le1+2\epsilon$。由于 $h(0)=0$、在半径 $R$ 球内 $h=\delta$，有

$$
\|u(x)-\delta_x\|\le2\big((1+\epsilon)\delta+\eta\big)\qquad(x\in F).
$$

将 $u$ 再除以 $1+2\epsilon$ 得 $\widetilde u$，使 Lipschitz 常数不超过一。对 $\|x\|\le R$，

$$
\|\widetilde u(x)-\delta_x\|
\le\frac{\|u(x)-\delta_x\|+2\epsilon\|\delta_x\|}{1+2\epsilon}
\le2(1+\epsilon)\delta+2\eta+2\epsilon R.
$$

给定任意精度，先取 $\epsilon$ 小以控制最后一项，再选 $\delta$ 小（固定 $\rho$ 后 $C_\rho$ 有限），最后选 $\eta$ 同时控制 $\eta C_\rho$ 与误差。由第129.2节判据，得到具有范数不超过一的有限秩算子，任意精度逼近任意有限点评价集合，进而得到整个自由空间的 MAP。证毕。

如果 $E=\{0\}$，自由空间为零，结论显然。在正维情形中构造的关键是最终的逼近常数恰为一，而不是某个随维数增长的常数；这将使不同维数的自由空间近似可以统一组合。

## 130.4 从 Banach 空间的 BAP 到自由空间的 BAP

**定理。** 若实 Banach 空间 $X$ 具有 $\Lambda$-BAP，则 $\mathcal F(X)$ 也具有 $\Lambda$-BAP（这里不要求 $X$ 可分）。

**证明。** 给定有限点集合 $F\subset X$，选择有限秩线性算子 $T:X\to X$，$\|T\|\le\Lambda$，使 $\|Tx-x\|$ 在 $F$ 上足够小。令 $E=T(X)$，这是有限维 Banach 子空间；将 $T$ 视为保零的 Lipschitz 映射 $X\to E$，第126章泛性质作用于 $x\mapsto\delta_{Tx}$，给线性算子

$$
\widehat T:\mathcal F(X)\to\mathcal F(E),\qquad
\widehat T\delta_x=\delta_{Tx},\quad\|\widehat T\|\le\Lambda.
$$

由上一节，$\mathcal F(E)$ 有 MAP，所以对有限点集合 $\{\delta_{Tx}:x\in F\}$，取范数不超过1的有限秩算子 $S_E$，使它逼近这些点评价。记 $J:\mathcal F(E)\to\mathcal F(X)$ 为第127章的等距嵌入。则

$$
S=J S_E\widehat T
$$

有限秩、范数不超过 $\Lambda$。对 $x\in F$，

$$
\|S\delta_x-\delta_x\|\le
\|S_E\delta_{Tx}-\delta_{Tx}\|_{\mathcal F(E)}
+\|\delta_{Tx}-\delta_x\|_{\mathcal F(X)}
\le\eta+\|Tx-x\|.
$$

两个误差均可任意小，而范数界保持不变。应用第129.2节或其有限点评价的线性版本，得到 $\mathcal F(X)$ 的 $\Lambda$-BAP。证毕。

注意 $\widehat T$ 自身通常不是有限秩：即使 $T$ 只有有限维像 $E$，其自由空间 $\mathcal F(E)$ 仍可能无限维（例如 $\mathcal F(\mathbb R)\cong L^1(\mathbb R)$）。必须再通过 $S_E$ 的有限秩逼近，这正是本章证明有限维自由空间 MAP 的必要性。

## 130.5 可分 Banach 空间的等价结论

第126章的重心提升定理说明，若非零实 Banach 空间 $X$ 可分，则存在范数一重心满射 $\beta_X:\mathcal F(X)\to X$ 及范数一线性等距截面 $J_X:X\to\mathcal F(X)$，满足 $\beta_XJ_X=I_X$。

因此若 $\mathcal F(X)$ 具有 $\Lambda$-BAP，对 $X$ 中任意有限点集先用 $J_X$ 嵌入，然后取自由空间里范数不超过 $\Lambda$ 的有限秩近似算子 $S$，再组合

$$
T=\beta_X S J_X:X\to X.
$$

它是有限秩、范数不超过 $\Lambda$，且在原有限集合上逼近任意精度。结合上一节得到

**定理（可分情形的等价性）。** 对任意可分实 Banach 空间 $X$、任意 $\Lambda\ge1$，

$$
X\text{ 有 }\Lambda\text{-BAP}
\quad\Longleftrightarrow\quad
\mathcal F(X)\text{ 有 }\Lambda\text{-BAP}.
$$

尤其度量逼近性质也在可分情形完全等价。对非可分 $X$，本章已独立证明从 $X$ 到 $\mathcal F(X)$ 的方向；反方向依赖之前的可分重心提升，不能由该证明直接推广。

## 习题

<div data-mb-exercise="ch130-ex01">

证明对数截断权重的差估计，并严格验证紧支撑映射 $h$ 的 Lipschitz 常数不超过 $1+\epsilon$，特别处理一个点为零时的情况。

</div>
<div data-mb-exercise="ch130-ex02">

证明 Bochner 平滑保持原 Lipschitz 常数及统一误差界。再严谨推导有限值近似经过平滑后的 Lipschitz 误差 $\eta C_\rho$。

</div>
<div data-mb-exercise="ch130-ex03">

用中心化及缩放构造范数不超过一的有限秩算子逼近任意有限点评价集合，证明有限维实 Banach 空间的自由空间有 MAP。

</div>
<div data-mb-exercise="ch130-ex04">

证明一般 $X$ 的 $\Lambda$-BAP 推出其自由空间的同常数 BAP。解释为什么不能直接把有限秩线性 $T$ 的自由空间线性化当成有限秩算子。

</div>
<div data-mb-exercise="ch130-ex05">

用第126章的重心提升证明可分实 Banach 空间的反向蕴含，并解释可分条件在该证明中何处使用。

</div>

[本章习题解答](SOLUTIONS.md#第一百三十章)
