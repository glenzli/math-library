# 第一百三十六章 Darbo 非紧性收缩、凝聚映射及不动点存在性

上一章的非紧性指标能将一个有界集合离紧性的距离表示为有限覆盖尺度。第85章的 Schauder 不动点定理要求连续映射在有界闭凸集上的像相对紧，但不少方程还含有一个非紧的线性或非线性部分，适合使用比紧性弱的假设。本章在 Schauder 定理的基础上，用闭凸包保持非紧性的事实构造紧的不变集合，并且进一步说明无需固定比例的收缩，只要映射能够严格降低每个有正指标子集的非紧性，就能够证明不动点存在。

## 136.1 嵌套集合的非紧性紧化

令 $X$ 为 Banach 空间，$\beta=\chi$ 或 $\alpha$ 为上一章的两个指标之一。

**引理。** 设 $C_1\supset C_2\supset\cdots$ 为非空、有界、闭集合，且 $\beta(C_n)\to0$。那么 $C_\infty=\bigcap_{n\ge1}C_n$ 非空且紧。如果各 $C_n$ 凸，则 $C_\infty$ 也凸。

证明：选 $x_n\in C_n$。因为 $\chi(C_n)\le\beta(C_n)\to0$，对于任意 $\epsilon>0$，某个 $C_N$ 可被有限半径 $\epsilon$ 球覆盖；所有 $x_n$（$n\ge N$）属于 $C_N$，剩余有限个点可单独覆盖。因此 $\{x_n\}$ 全有界，由空间完备性有范数收敛子列 $x_{n_j}\to x$。对于任意固定 $N$，最终 $n_j\ge N$ 且 $x_{n_j}\in C_N$；由闭性有 $x\in C_N$，故交集非空。交集闭且指标不大于每个 $\beta(C_n)$，所以指标零，从而它紧。凸性由交集保存。证毕。

该引理比单纯的有界闭集嵌套更强；在无限维空间，闭且有界绝不自动紧。例如 $\ell^2$ 的闭子空间尾球中嵌套集合可以持续保留大直径，必须使用趋零的有限覆盖指标才有上述紧化结论。

## 136.2 Darbo 不动点定理

**定理。** 设 $C\subset X$ 非空、有界、闭且凸，$T:C\to C$ 连续。如果存在 $0\le q<1$，对每个非空子集 $A\subset C$ 都满足
$$
\beta(TA)\le q\beta(A),
$$
则 $T$ 在 $C$ 中存在不动点。

证明：从 $C_0=C$ 开始，递推
$$
C_{n+1}=\overline{\operatorname{conv}}T(C_n).
$$
由于 $T(C)\subset C$ 且 $C$ 闭凸，所以 $C_1\subset C_0$。若 $C_n\subset C_{n-1}$，则 $T(C_n)\subset T(C_{n-1})$，闭凸包也保包含，故 $C_{n+1}\subset C_n$。各集非空、有界、闭、凸。由上一章闭凸包性质与假设，$\beta(C_{n+1})=\beta(T(C_n))\le q\beta(C_n)$，迭代给
$$
\beta(C_n)\le q^n\beta(C_0)\longrightarrow0.
$$
因此上一引理给非空紧凸交集 $C_\infty$。若 $x\in C_\infty$，则 $Tx\in T(C_n)\subset C_{n+1}$ 对每个 $n$ 成立，故 $Tx\in C_\infty$。最后对连续自映射 $T:C_\infty\to C_\infty$ 应用 Schauder 定理（第85章），得不动点。

该证明没有宣称任意轨道 $T^n x$ 收敛，更没有宣称唯一性。比如有限维 Banach 空间的所有有界集合指标均零，任意连续闭球自映射都满足指标收缩条件，而恒等映射具有全部点为不动点。与 Banach 压缩映射原理相比，Darbo 定理以更弱收缩条件换来存在性而非唯一性与算法迭代收敛。

## 136.3 严格凝聚条件下的最小不变凸集

若对每个非空 $A\subset C$ 且 $\beta(A)>0$，有严格不等式
$$
\beta(TA)<\beta(A),
$$
称 $T$ 为关于 $\beta$ 的凝聚映射。这一条件并不提供统一比例 $q<1$；直接迭代闭凸包可能只能得到指标递减，无法由严格递减本身推断极限为零。

**定理。** 在与上一节相同的 $C$ 和连续自映射条件下，如果 $T$ 为凝聚映射，则存在不动点。

为证明它，任取 $x_0\in C$，考虑所有包含 $x_0$ 的非空闭凸不变子集 $D\subset C$（不变指 $T(D)\subset D$）。这一族非空，因为 $C$ 属于其中。定义 $D_*$ 为全部这些集合的交。交集仍包含 $x_0$、闭凸、有界，而且 $T(D_*)\subset D_*$，因为若 $x$ 属于每个集合，则 $Tx$ 也属于每个集合。故 $D_*$ 是该族最小元素。令
$$
D'=\overline{\operatorname{conv}}\left(\{x_0\}\cup T(D_*)\right).
$$
有 $D'\subset D_*$，因为 $D_*$ 本身闭凸且包含被取凸包的集合。另一方面 $T(D')\subset T(D_*)\subset D'$，所以 $D'$ 也属于同一集合族。最小性得 $D'=D_*$。因此利用闭凸包及有限并性质，
$$
\beta(D_*)=\beta(D')=\beta(\{x_0\}\cup T(D_*))=\beta(T(D_*)).
$$
若 $\beta(D_*)>0$，凝聚性使最后一项严格小于左侧，矛盾。故 $\beta(D_*)=0$，$D_*$ 为非空紧凸不变集，在其上应用 Schauder 定理得到不动点。这里用最小不变闭凸集避免了把严格逐步递减误作必趋零；同时没有要求对各有界子集的指标构造连续函数或假设不变族的可数性。

## 136.4 紧扰动与收缩项的组合

设 $C$ 如上，$T=P+Q:C\to C$ 连续，其中 $P:C\to X$ 是 Lipschitz 常数 $q<1$ 的映射，$Q:C\to X$ 连续且 $Q(C)$ 相对紧（不要求两者分别为 $C$ 的自映射）。对任意 $A\subset C$，$T(A)\subset P(A)+Q(A)$，以 Kuratowski 指标用上一章性质得
$$
\alpha(TA)\le\alpha(PA)+\alpha(QA)\le q\alpha(A).
$$
故 Darbo 条件成立，存在 $x=P(x)+Q(x)$。如果选择 Hausdorff 指标，那么当 $P$ 在整个 Banach 空间定义且有同一 Lipschitz 常数时同样成立；对于只在 $C$ 定义的 $P$，使用 Kuratowski 指标直接避开外部球心问题。

以 $X=C([0,1];\mathbb R)$、$C=\{u:\|u\|_\infty\le R\}$ 为例，给连续函数 $a,h$，连续核 $K(t,s)$，以及连续实函数 $\varphi$，考虑方程
$$
u(t)=a(t)u(t)+h(t)+\int_0^1 K(t,s)\varphi(u(s))ds .
$$
设 $\|a\|_\infty=q<1$，$M_R=\max_{|v|\le R}|\varphi(v)|$，$K_\infty=\max_{t,s}|K(t,s)|$。若
$$
qR+\|h\|_\infty+K_\infty M_R\le R,
$$
右侧定义球的自映射。乘积项 $P(u)=au$ 的 Lipschitz 常数为 $q$。令 $Q(u)=h+\int K\varphi(u)$；当 $u\in C$，$Q(u)$ 一致有界，并有
$$
|Q(u)(t)-Q(u)(t')|\le |h(t)-h(t')|+
M_R\sup_{s\in[0,1]}|K(t,s)-K(t',s)|.
$$
右边独立于 $u$ 且在 $t'\to t$ 时一致趋零，由 Arzelà–Ascoli 定理知 $Q(C)$ 相对紧。$Q$ 连续则来自 $\varphi$ 在 $[-R,R]$ 上一致连续以及积分核有界。因此有 $u\in C$ 解方程。这里 $\varphi$ 不要求 Lipschitz，小收缩常数仅用于乘积项 $P$；这正是相比整体 Banach 压缩的放宽。由于此特定乘积例中也可直接除以 $1-a$ 再用 Schauder，例子说明的不动点结论并不是更弱假设下的唯一手段，而是该非紧性收缩框架如何实际处理紧项与非紧项。

## 习题

<div data-mb-exercise="ch136-ex01">

证明非紧性指标趋零的非空闭集合嵌套引理，说明交集紧性的证明为何需要 Banach 空间完备性。

</div>
<div data-mb-exercise="ch136-ex02">

证明 Darbo 定理及递推集合的几何非紧性预算，并给一个不动点不唯一的反例。

</div>
<div data-mb-exercise="ch136-ex03">

在仅严格凝聚而无统一比例的条件下，利用最小不变闭凸集证明不动点存在。

</div>
<div data-mb-exercise="ch136-ex04">

证明收缩项加相对紧像项满足 Kuratowski 指标收缩，并说明两项不必分别保持定义域不变。

</div>
<div data-mb-exercise="ch136-ex05">

设 $a(t)=1/2$，$h(t)=t/4$，$K(t,s)=ts/4$，$\varphi(v)=\sqrt{|v|}$。尝试在 $R=1$ 的球上直接使用本章条件，证明存在连续解。

</div>

[本章习题解答](SOLUTIONS.md#第一百三十六章)
