# 第一百三十章 有限维 Banach 空间自由空间的 MAP 与 BAP 等价性

上一章通过有限网和局部权重证明紧倍增度量的自由空间具有依赖于倍增常数的有界逼近性质。然而，要研究 Banach 空间与其自由空间的逼近性质的关系，还需与维数无关的逼近常数：当有限秩近似的维数增大时，依赖维数的常数可能无界。本章用对数截断、平滑卷积和有限维值域近似，证明任意有限维实 Banach 空间的自由空间具有范数一的度量逼近性质，并利用第126章的重心提升证明可分 Banach 空间和自由空间具有等价的有界逼近性质。

## 130.1 对数截断及 Lipschitz 常数估计

设 $E$ 为有限维实 Banach 空间，$x\mapsto\delta_x\in\mathcal F(E)$ 为基点零的标准等距嵌入。首先证明，对给定半径 $R>0$，可在 $\|x\|\le R$ 上保持原嵌入，并构造具有紧支撑、Lipschitz 常数任意接近一的映射。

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

实际上，对任意 $u\in\mathbb R$，有 $\chi(Re^u)=\max(0,\min(1,1-\epsilon u))$。截断 $s\mapsto\max(0,\min(1,s))$ 为 $1$-Lipschitz 且非减，故 $u\mapsto\chi(Re^u)$ 非增且 Lipschitz 常数不超过 $\epsilon$。令 $u=\log(r/R)$、$v=\log(s/R)$，即得上述差估计。定义

$$
h(x)=\chi(\|x\|)\delta_x.
$$

在球 $\|x\|\le R$ 上等于 $\delta_x$，且支撑包含于 $\|x\|\le Re^{1/\epsilon}$，该闭球由有限维性知为紧集。若 $\|x\|=r\le s=\|y\|$ 且 $r>0$，差可分解为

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

其中 $\log u\le u-1$。若 $r=0$，$h(x)=0$，由 $\|h(y)\|\le\|y\|$ 得同一估计。交换两点即得其余情形。

因此任意半径上的原嵌入的限制可延拓为紧支撑且 Lipschitz 常数不超过 $1+\epsilon$ 的映射。采用对数截断可控制权重变化与 $\|\delta_x\|$ 的乘积，从而使 Lipschitz 常数任意接近一。

## 130.2 Bochner 卷积平滑与有限维值域逼近

选择 $E$ 上的一组线性坐标并赋予相应的 Lebesgue 测度，取 $\rho$ 为非负光滑紧支撑函数，积分为1，支撑包含于 $\|u\|\le\delta$。定义

$$
H(x)=\int_E h(x-u)\rho(u)\,du.
$$

对正维 $E$，核 $\rho$ 连续紧支撑，$h$ 连续紧支撑且全局 Lipschitz，故对每个 $x$，$u\mapsto h(x-u)\rho(u)$ 连续紧支撑，Bochner 可积。由积分范数不等式及 $\int_E\rho=1$，有 $\|H(x)-h(x)\|\le\int_E\|h(x-u)-h(x)\|\rho(u)du\le(1+\epsilon)\delta$，且任意 $x,y$ 满足 $\|H(x)-H(y)\|\le\int_E\|h(x-u)-h(y-u)\|\rho(u)du\le(1+\epsilon)\|x-y\|$。因而

$$
\|H-h\|_\infty\le(1+\epsilon)\delta,\qquad
\operatorname{Lip}(H)\le1+\epsilon.
$$

所得 $H$ 的值域未必张成有限维子空间。为进一步构造有限维值域的映射，由 $h$ 紧支撑、连续，其像为紧集（加上域外的零值），故对任意 $\eta>0$ 存在一个有限值 Borel 映射 $h_\eta:E\to\mathcal F(E)$，满足

$$
\|h_\eta-h\|_\infty\le\eta.
$$

取紧集 $K=\{x\in E:\|x\|\le Re^{1/\epsilon}\}$，$h$ 在其外为零。紧集 $h(K)$ 具有有限 $\eta$-网，记其网点为 $v_1,\ldots,v_m$。对 $x\in K$，取满足 $\|h(x)-v_j\|\le\eta$ 的最小指标 $j$，定义 $h_\eta(x)=v_j$；该指标由有限个连续函数的闭/开条件确定，故各取值集合为 Borel 集。在 $K$ 外令 $h_\eta=0$。因此 $h_\eta$ 为有限值强可测有界且紧支撑的函数，满足上述一致误差界，像包含于 $\operatorname{span}\{v_1,\ldots,v_m\}$。

令 $H_\eta=h_\eta*\rho$，该 Bochner 积分存在（$h_\eta$ 有限值有界且核具有紧支撑），而且取值于上述有限维闭子空间。由 $\|h_\eta-h\|_\infty\le\eta$ 及非负核的积分为一，得 $\|H_\eta-H\|_\infty\le\eta$。令 $b=h_\eta-h$，其强可测且有界紧支撑。卷积换元给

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

最后一个不等式来自沿标量核自变量的线段应用微积分基本定理：$|\rho(x-v)-\rho(y-v)|\le\|x-y\|\int_0^1\|D\rho(y-v+t(x-y))\|_{E^*}dt$。由于被积函数非负，由 Tonelli 定理交换 $v,t$ 积分，然后对每个 $t$ 平移、反射变量 $v$；Lebesgue 测度保持，故右端积分为 $\|x-y\|C_\rho$，其中 $C_\rho=\int_E\|D\rho(w)\|_{E^*}dw<\infty$（导函数连续紧支撑）。固定核后 $C_\rho$ 有限，故可通过减小 $\eta$ 控制该 Lipschitz 误差。由三角不等式，

$$
\operatorname{Lip}(H_\eta)\le1+\epsilon+\eta C_\rho.
$$

上述估计说明有限值近似经卷积后可得到接近原映射的 Lipschitz 增量界；而直接对不连续的有限值函数 $h_\eta$ 应用自由空间线性化一般不满足定理的假设。

## 130.3 有限维 Banach 空间自由空间的 MAP

**定理。** 对每个有限维实 Banach 空间 $E$，自由空间 $\mathcal F(E)$ 具有度量逼近性质。

**证明。** 零维情形 $\mathcal F(E)=\{0\}$，直接成立。以下 $E$ 为正维，给定需逼近的有限点集 $F\subset E$，选择 $R>0$ 使其都位于半径 $R$ 球内。使用前两节构造 $H_\eta$，令 $\eta C_\rho\le\epsilon$，再中心化 $u(x)=H_\eta(x)-H_\eta(0)$，于是 $u(0)=0$、取值张成有限维，且 $\operatorname{Lip}(u)\le1+2\epsilon$。由于 $h(0)=0$、在半径 $R$ 球内 $h=\delta$，有

$$
\|u(x)-\delta_x\|\le2\big((1+\epsilon)\delta+\eta\big)\qquad(x\in F).
$$

将 $u$ 除以 $1+2\epsilon$ 定义 $\widetilde u$，则 $\widetilde u(0)=0$，其像张成有限维，且 Lipschitz 常数不超过一。由于上一估计的证明只需 $h(x)=\delta_x$ 及 $h(0)=0$，对整个 $\|x\|\le R$ 的球均成立；又 $\|\delta_x\|=\|x\|\le R$，故

$$
\|\widetilde u(x)-\delta_x\|
\le\frac{\|u(x)-\delta_x\|+2\epsilon\|\delta_x\|}{1+2\epsilon}
\le2(1+\epsilon)\delta+2\eta+2\epsilon R.
$$

对给定目标误差 $\tau>0$，先选 $\epsilon>0$ 使 $2\epsilon R<\tau/3$，再选 $\delta>0$ 使 $2(1+\epsilon)\delta<\tau/3$，并选定支撑半径不超过 $\delta$ 的非负光滑归一核 $\rho$。此时 $C_\rho$ 已固定且有限，故可取 $\eta>0$ 使 $2\eta<\tau/3$ 且 $\eta C_\rho\le\epsilon$。因此 $\widetilde u$ 为保基点的有限维值域映射，$\operatorname{Lip}(\widetilde u)\le1$，对所有待逼近点 $x\in F$ 误差小于 $\tau$。第129.2节判据给出自由空间的 MAP。证毕。

在正维情形中构造的关键是最终的逼近常数恰为一，而不是某个随维数增长的常数；这将使不同维数的自由空间近似可以统一组合。

## 130.4 Banach 空间 BAP 的自由空间继承性

**定理。** 若实 Banach 空间 $X$ 具有 $\Lambda$-BAP，则 $\mathcal F(X)$ 也具有 $\Lambda$-BAP（这里不要求 $X$ 可分）。

**证明。** 给定有限点集合 $F\subset X$，选取有限秩线性算子 $T:X\to X$，$\|T\|\le\Lambda$，使 $\|Tx-x\|$ 在 $F$ 上充分小。令 $E=T(X)$，这是有限维 Banach 子空间；将 $T$ 视为保零的 Lipschitz 映射 $X\to E$，将第126章泛性质应用于 $x\mapsto\delta_{Tx}$，得到有界线性算子

$$
\widehat T:\mathcal F(X)\to\mathcal F(E),\qquad
\widehat T\delta_x=\delta_{Tx},\quad\|\widehat T\|\le\Lambda.
$$

由上一节，$\mathcal F(E)$ 有 MAP，故对有限点集合 $\{\delta_{Tx}:x\in F\}$，取范数不超过1的有限秩算子 $S_E$，以任意精度逼近这些点评价泛函。记 $J:\mathcal F(E)\to\mathcal F(X)$ 为第127章的等距嵌入。则

$$
S=J S_E\widehat T
$$

为有限秩算子，且范数不超过 $\Lambda$。对 $x\in F$，

$$
\|S\delta_x-\delta_x\|\le
\|S_E\delta_{Tx}-\delta_{Tx}\|_{\mathcal F(E)}
+\|\delta_{Tx}-\delta_x\|_{\mathcal F(X)}
\le\eta+\|Tx-x\|.
$$

两项误差均可任意减小，且所取算子的范数界不变。应用第129.2节的度量判据，得到 $\mathcal F(X)$ 的 $\Lambda$-BAP。证毕。

应注意 $\widehat T$ 自身未必为有限秩：即使 $T$ 只有有限维像 $E$，其自由空间 $\mathcal F(E)$ 仍可能无限维（例如 $\mathcal F(\mathbb R)\cong L^1(\mathbb R)$）。为得到有限秩逼近，尚需引入 $S_E$ 的有限秩逼近，因此有限维 Banach 空间自由空间的 MAP 是上述证明的关键。

## 130.5 可分 Banach 空间的 BAP 等价性

第126章的重心提升定理说明，若非零实 Banach 空间 $X$ 可分，则存在范数一重心满射 $\beta_X:\mathcal F(X)\to X$ 及范数一线性等距截面 $J_X:X\to\mathcal F(X)$，满足 $\beta_XJ_X=I_X$。

因此若 $\mathcal F(X)$ 具有 $\Lambda$-BAP，对 $X$ 中任意有限集合，先用 $J_X$ 嵌入，再取自由空间上范数不超过 $\Lambda$ 的有限秩近似算子 $S$，并构造复合算子

$$
T=\beta_X S J_X:X\to X.
$$

该算子为有限秩，且 $\|T\|\le\|\beta_X\|\|S\|\|J_X\|\le\Lambda$。因为 $\beta_XJ_X=I_X$，对每个待逼近向量 $x$ 有 $\|Tx-x\|\le\|\beta_X\|\|SJ_Xx-J_Xx\|=\|SJ_Xx-J_Xx\|$，故可在原有限集合上达到任意精度的逼近。零空间情形 $X=\{0\}$、$\mathcal F(X)=\{0\}$ 均有 MAP。结合上一节得到

**定理（可分情形的等价性）。** 对任意可分实 Banach 空间 $X$、任意 $\Lambda\ge1$，

$$
X\text{ 有 }\Lambda\text{-BAP}
\quad\Longleftrightarrow\quad
\mathcal F(X)\text{ 有 }\Lambda\text{-BAP}.
$$

特别地，度量逼近性质在可分情形亦等价。对非可分 $X$，本章已证明从 $X$ 到 $\mathcal F(X)$ 的方向；反方向依赖第126章的可分重心提升定理，该证明不能直接推广至非可分情形。

## 习题

<div data-mb-exercise="ch130-ex01">

证明对数截断权重的差估计，并严格验证紧支撑映射 $h$ 的 Lipschitz 常数不超过 $1+\epsilon$，特别处理一个点为零时的情况。

</div>
<div data-mb-exercise="ch130-ex02">

证明 Bochner 平滑保持原 Lipschitz 常数及统一误差界。并推导有限值近似经过平滑后的 Lipschitz 误差 $\eta C_\rho$。

</div>
<div data-mb-exercise="ch130-ex03">

用中心化及缩放构造范数不超过一的有限秩算子逼近任意有限点评价集合，证明有限维实 Banach 空间的自由空间有 MAP。

</div>
<div data-mb-exercise="ch130-ex04">

证明一般 $X$ 的 $\Lambda$-BAP 推出其自由空间的同常数 BAP。说明为何不能一般地将有限秩线性 $T$ 的自由空间线性化视为有限秩算子。

</div>
<div data-mb-exercise="ch130-ex05">

用第126章的重心提升证明可分实 Banach 空间的反向蕴含，并解释可分条件在该证明中何处使用。

</div>

[本章习题解答](SOLUTIONS.md#第一百三十章)
