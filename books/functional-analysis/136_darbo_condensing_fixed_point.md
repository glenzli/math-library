# 第一百三十六章 Darbo 非紧性收缩、凝聚映射及不动点存在性

上一章的非紧性指标以有限覆盖尺度量化有界集的非紧性。第85章的 Schauder 不动点定理要求连续映射在有界闭凸集上的像相对紧，但不少方程还含有一个非紧的线性或非线性部分，需采用弱于相对紧性的条件。本章在 Schauder 定理的基础上，借助非紧性指标的闭凸包不变性构造紧的不变集合，并且进一步说明严格凝聚条件亦足以保证不动点存在。

## 136.1 嵌套集合的非紧性紧化

令 $X$ 为 Banach 空间，$\beta=\chi$ 或 $\alpha$ 为上一章的两个指标之一。

**引理。** 设 $C_1\supset C_2\supset\cdots$ 为非空、有界、闭集合，且 $\beta(C_n)\to0$。那么 $C_\infty=\bigcap_{n\ge1}C_n$ 非空且紧。如果各 $C_n$ 凸，则 $C_\infty$ 也凸。

证明：取 $x_n\in C_n$。因为 $\chi(C_n)\le\beta(C_n)\to0$，对于任意 $\epsilon>0$，某个 $C_N$ 可由有限个半径为 $\epsilon$ 的球覆盖；所有 $x_n$（$n\ge N$）属于 $C_N$，余下有限个点可分别覆盖。因此 $\{x_n\}$ 全有界，由空间完备性有范数收敛子列 $x_{n_j}\to x$。对于任意固定 $N$，当指标充分大时， $n_j\ge N$ 且 $x_{n_j}\in C_N$；由闭性有 $x\in C_N$，故交集非空。交集闭且指标不大于每个 $\beta(C_n)$，故其非紧性指标为零，从而它紧。凸集的交仍为凸集。证毕。

在无限维空间中，有界闭集的嵌套本身不足以推出交集非空且紧。例如 $\ell^2$ 的闭子空间尾球中嵌套集合可以持续保留大直径，必须使用趋零的有限覆盖指标才有上述紧化结论。

## 136.2 Darbo 不动点定理

**定理。** 设 $C\subset X$ 非空、有界、闭且凸，$T:C\to C$ 连续。如果存在 $0\le q<1$，对每个非空子集 $A\subset C$ 都满足
$$
\beta(TA)\le q\beta(A),
$$
则 $T$ 在 $C$ 中存在不动点。

证明：令 $C_0=C$，递归定义
$$
C_{n+1}=\overline{\operatorname{conv}}T(C_n).
$$
由于 $T(C)\subset C$ 且 $C$ 闭凸，所以 $C_1\subset C_0$。若 $C_n\subset C_{n-1}$，则 $T(C_n)\subset T(C_{n-1})$，取闭凸包亦保持包含关系，故 $C_{n+1}\subset C_n$。各集合均非空、有界、闭且凸。由上一章闭凸包不变性及假设，$\beta(C_{n+1})=\beta(T(C_n))\le q\beta(C_n)$，递推得
$$
\beta(C_n)\le q^n\beta(C_0)\longrightarrow0.
$$
因此由上一引理得到非空紧凸交集 $C_\infty$。若 $x\in C_\infty$，则 $Tx\in T(C_n)\subset C_{n+1}$ 对每个 $n$ 成立，故 $Tx\in C_\infty$。最后对连续自映射 $T:C_\infty\to C_\infty$ 应用 Schauder 定理（第85章），得不动点。

该定理不保证任意轨道 $T^n x$ 收敛，也不保证不动点唯一。例如有限维 Banach 空间的所有有界集合非紧性指标均为零，任意连续闭球自映射都满足指标收缩条件，而恒等映射的所有定义域点均为不动点。与 Banach 压缩映射原理相比，Darbo 定理的收缩条件较弱，其结论仅涉及存在性。

## 136.3 严格凝聚条件下的最小不变凸集

若对每个非空 $A\subset C$ 且 $\beta(A)>0$，有严格不等式
$$
\beta(TA)<\beta(A),
$$
称 $T$ 为关于 $\beta$ 的凝聚映射。这一条件不一定给出统一比例 $q<1$；直接迭代闭凸包可能只能得到指标单调递减，无法由严格递减本身推出极限为零。

**定理。** 在与上一节相同的 $C$ 和连续自映射条件下，如果 $T$ 为凝聚映射，则存在不动点。

**证明。** 任取 $x_0\in C$，考虑所有包含 $x_0$ 的非空闭凸不变子集 $D\subset C$（不变指 $T(D)\subset D$）。由于 $C$ 属于其中，该集合族非空。定义 $D_*$ 为全部这些集合的交。所得交集仍包含 $x_0$、闭凸、有界，而且 $T(D_*)\subset D_*$，因为若 $x$ 属于该族中的每个集合，则 $Tx$ 也属于该族中的每个集合。故 $D_*$ 是该族依包含关系的最小元素。令
$$
D'=\overline{\operatorname{conv}}\left(\{x_0\}\cup T(D_*)\right).
$$
有 $D'\subset D_*$，因为 $D_*$ 闭凸且包含构造凸包的集合。另一方面 $T(D')\subset T(D_*)\subset D'$，所以 $D'$ 也属于同一集合族。由最小性得 $D'=D_*$。因此利用闭凸包及有限并性质，
$$
\beta(D_*)=\beta(D')=\beta(\{x_0\}\cup T(D_*))=\beta(T(D_*)).
$$
若 $\beta(D_*)>0$，由凝聚性，右端严格小于左端，矛盾。故 $\beta(D_*)=0$，$D_*$ 为非空紧凸不变集，在其上应用 Schauder 定理得到不动点。最小不变闭凸集满足上述非紧性等式，因而无须在严格凝聚条件下证明递减指标序列的极限为零。

## 136.4 紧扰动与收缩项的组合

设 $C$ 如上，$T=P+Q:C\to C$ 连续，其中 $P:C\to X$ 是 Lipschitz 常数 $q<1$ 的映射；$Q:C\to X$ 连续且 $Q(C)$ 相对紧（不要求两者分别为 $C$ 的自映射）。对任意 $A\subset C$，$T(A)\subset P(A)+Q(A)$，由上一章 Kuratowski 指标的次可加性及 Lipschitz 估计得
$$
\alpha(TA)\le\alpha(PA)+\alpha(QA)\le q\alpha(A).
$$
由 Darbo 定理可知存在 $x=P(x)+Q(x)$。如果选择 Hausdorff 指标，那么当 $P$ 在整个 Banach 空间定义且有同一 Lipschitz 常数时同样成立；对于只在 $C$ 定义的 $P$，Kuratowski 指标的估计不需要映射定义于外部球心。

以 $X=C([0,1];\mathbb R)$、$C=\{u:\|u\|_\infty\le R\}$ 为例，给连续函数 $a,h$，连续核 $K(t,s)$，以及连续实函数 $\varphi$，考虑方程
$$
u(t)=a(t)u(t)+h(t)+\int_0^1 K(t,s)\varphi(u(s))ds .
$$
设 $\|a\|_\infty=q<1$，$M_R=\max_{|v|\le R}|\varphi(v)|$，$K_\infty=\max_{t,s}|K(t,s)|$。若
$$
qR+\|h\|_\infty+K_\infty M_R\le R,
$$
方程右端定义闭球的自映射。乘法算子 $P(u)=au$ 的 Lipschitz 常数为 $q$。令 $Q(u)=h+\int K\varphi(u)$；当 $u\in C$，$Q(u)$ 构成一致有界函数族，并有
$$
|Q(u)(t)-Q(u)(t')|\le |h(t)-h(t')|+
M_R\sup_{s\in[0,1]}|K(t,s)-K(t',s)|.
$$
右端独立于 $u$ 且在 $t'\to t$ 时一致趋于零，由 Arzelà–Ascoli 定理可知 $Q(C)$ 相对紧。$Q$ 连续则来自 $\varphi$ 在 $[-R,R]$ 上一致连续以及积分核有界。因此有 $u\in C$ 解方程。这里 $\varphi$ 不要求 Lipschitz，收缩条件仅用于乘积项 $P$；因此不要求整个映射满足 Banach 压缩条件。由于本例中也可直接除以 $1-a$ 再用 Schauder，这种分解亦说明非紧性收缩方法适用于紧项与非紧项的和。

## 习题

<div data-mb-exercise="ch136-ex01">

证明非紧性指标趋零的非空闭集合嵌套引理，说明交集紧性的证明中 Banach 空间完备性的作用。

</div>
<div data-mb-exercise="ch136-ex02">

证明 Darbo 定理及递推集合的非紧性指标的几何衰减估计，并给出一个不动点不唯一的反例。

</div>
<div data-mb-exercise="ch136-ex03">

在严格凝聚条件下，利用最小不变闭凸集证明不动点存在。

</div>
<div data-mb-exercise="ch136-ex04">

证明收缩项加相对紧像项满足 Kuratowski 指标收缩，并说明两项不必分别保持定义域不变。

</div>
<div data-mb-exercise="ch136-ex05">

设 $a(t)=1/2$，$h(t)=t/4$，$K(t,s)=ts/4$，$\varphi(v)=\sqrt{|v|}$。在 $R=1$ 的球上直接使用本章条件，证明存在连续解。

</div>

[本章习题解答](SOLUTIONS.md#第一百三十六章)
