# 第一百三十六章 Darbo 非紧性收缩、凝聚映射及不动点存在性

上一章的非紧性指标以有限覆盖尺度量化有界集的非紧性。第85章的 Schauder 不动点定理要求连续映射在有界闭凸集上的像相对紧，但不少方程还含有一个非紧的线性或非线性部分，需采用弱于相对紧性的条件。本章在 Schauder 定理的基础上，借助非紧性指标的闭凸包不变性构造紧的不变集合，并且进一步说明严格凝聚条件亦足以保证不动点存在。

## 136.1 嵌套集合的非紧性紧化

令 $X$ 为 Banach 空间，$\beta=\chi$ 或 $\alpha$ 为上一章的两个指标之一。

**引理。** 设 $C_1\supset C_2\supset\cdots$ 为非空、有界、闭集合，且 $\beta(C_n)\to0$。那么 $C_\infty=\bigcap_{n\ge1}C_n$ 非空且紧。如果各 $C_n$ 凸，则 $C_\infty$ 也凸。

证明：取 $x_n\in C_n$。因为 $\chi(C_n)\le\beta(C_n)\to0$，对于任意 $\epsilon>0$，某个 $C_N$ 可由有限个半径为 $\epsilon$ 的球覆盖；所有 $x_n$（$n\ge N$）属于 $C_N$，余下有限个点可分别覆盖。因此 $\{x_n\}$ 全有界，由空间完备性有范数收敛子列 $x_{n_j}\to x$。对于任意固定 $N$，当指标充分大时， $n_j\ge N$ 且 $x_{n_j}\in C_N$；由闭性有 $x\in C_N$，故交集非空。交集闭且指标不大于每个 $\beta(C_n)$，故其非紧性指标为零，从而它紧。凸集的交仍为凸集。证毕。

在无限维空间中，有界闭集的嵌套并不足以保证交集非空。例如在 $\ell^2$ 中取 $C_n=\{x:\|x\|=1,\ x_1=\cdots=x_{n-1}=0\}$。这些集合非空（包含 $e_n$）、闭、有界且递减；但交集的所有坐标均为零，与范数为一矛盾，因而交集为空。每个 $C_n$ 含有尾部正交列，由习题135.3及单调性知 $\chi(C_n)\ge1$；另一方面半径任意大于一的原点球覆盖它，故 $\chi(C_n)=1$。趋零条件在本引理中不可省略。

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

Darbo 定理仅保证存在性。例如取 $C=[0,1]$、$T=I_C$。该有限维集合的任一子集均相对紧，两种非紧性指标均为零，故对任意 $q\in[0,1)$ 均满足指标收缩条件，却有无穷多个不动点。再取 $T(x)=1-x$，同样满足指标收缩条件且有唯一不动点 $1/2$，但若 $x\ne1/2$，轨道在 $x$ 与 $1-x$ 间交替，不收敛。相比 Banach 压缩映射原理，此处非紧性收缩条件不保证唯一性或轨道收敛。

## 136.3 严格凝聚条件下的最小不变凸集

若对每个非空 $A\subset C$ 且 $\beta(A)>0$，有严格不等式
$$
\beta(TA)<\beta(A),
$$
称 $T$ 为关于 $\beta$ 的凝聚映射。该条件不保证存在统一比例 $q<1$。虽可从逐步取闭凸包推出正指标严格减小，但严格递减的非负实数列可能有正极限（例如 $b_n=1+1/n$），故不能仅凭这种递减性证明非紧性指标趋零。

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

以 $X=C([0,1];\mathbb R)$、$C=\{u:\|u\|_\infty\le R\}$（$R>0$）为例，给 $[0,1]$ 上连续实函数 $a,h$、$[0,1]^2$ 上连续实核 $K(t,s)$，以及连续函数 $\varphi:\mathbb R\to\mathbb R$，考虑方程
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
右端独立于 $u$，且由 $h$ 与 $K$ 在相应紧域上的一致连续性，当 $|t-t'|\to0$ 时一致趋于零；故 $Q(C)$ 一致等度连续。连同一致有界性，由 Arzelà–Ascoli 定理知其相对紧。若 $u_n\to u$ 于一致范数且 $u_n,u\in C$，则由 $\varphi$ 在 $[-R,R]$ 上的一致连续性有 $\sup_s|\varphi(u_n(s))-\varphi(u(s))|\to0$，而 $\|Q(u_n)-Q(u)\|_\infty\le K_\infty\sup_s|\varphi(u_n(s))-\varphi(u(s))|$，故 $Q$ 连续。于是 $T=P+Q$ 为连续自映射，满足 Darbo 条件，方程有 $u\in C$ 为解。无需假定 $\varphi$ 为 Lipschitz。本例也可以除以 $1-a(t)$，以 $(1-a)^{-1}Q$ 构造紧自映射：$\|(1-a)^{-1}Q(u)\|_\infty\le (\|h\|_\infty+K_\infty M_R)/(1-q)\le R$，且连续乘法算子保持相对紧性。因此 Schauder 定理也能得到存在性；该例意在说明如何处理收缩项与紧项的组合。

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
