# 第一百零二章　Kakutani 序单位 AM 空间表示与格映射

上一章证明极端态恰好是实数值格同态，并且只用极端态就能恢复序单位格的范数。这启发我们将每个向量解释为定义在极端态集合上的连续函数。一般序单位空间的类似表示只能得到某个连续函数空间的子空间，但在 Banach 格的情形，格同态允许像空间保持最大值和最小值，再配合格版本的 Stone–Weierstrass 定理，就能证明它等于整个连续函数空间。这就是带序单位 AM 空间的 Kakutani 表示。

## 102.1 构造紧的极端态空间

设 $X$ 为实 Banach 格，$e>0$ 是序单位，且范数为相应的序单位范数。记 $S(X)$ 为全部态的集合，它在弱星拓扑下非空紧凸。令

$$
K=\operatorname{ext}S(X).
$$

一般凸集的极点集合未必闭；但上一章的格模刻画给

$$
K=\bigcap_{x\in X}\{f\in S(X): f(|x|)=|f(x)|\}.
$$

对每个固定向量 $x$，弱星拓扑使得两个评价泛函连续，绝对值也是连续函数，所以每个集合闭。因而 $K$ 是 $S(X)$ 的闭子集，在弱星拓扑下为非空紧 Hausdorff 空间。非空性由上一章或 Krein–Milman 定理保证。

定义评价映射

$$
J:X\longrightarrow C(K;\mathbb R),\qquad
(Jx)(f)=f(x)\quad(f\in K).
$$

弱星连续性说明 $Jx$ 是连续函数，线性性显然，且 $Je$ 为恒一函数。对任意 $x$，上一章的极端态范数确定性给

$$
\|Jx\|_\infty=\sup_{f\in K}|f(x)|=\|x\|.
$$

因此 $J$ 等距且单射。再由每个 $f\in K$ 保持格模，得到 $J|x|=|Jx|$；故 $J$ 也保持有限格上确界和下确界。因为 $X$ 完备，像空间 $JX$ 在 $C(K)$ 中是范数闭的向量子格。

## 102.2 格形式的 Stone–Weierstrass

**引理。** 若 $K$ 为非空紧 Hausdorff 空间，实连续函数空间中的向量子格 $V\subset C(K)$ 含全部常数函数，并且分离 $K$ 的点，则 $V$ 在 $C(K)$ 的一致范数中稠密。

证明：给定 $h\in C(K)$ 与 $\varepsilon>0$。对每对不同点 $a,b\in K$，选 $u\in V$ 使 $u(a)\ne u(b)$，通过仿射调整（常数和实数倍仍在 $V$）得到 $v_{a,b}\in V$ 满足 $v_{a,b}(a)=h(a)$、$v_{a,b}(b)=h(b)$。若 $a=b$，取常数 $h(a)$ 即可。固定 $a$，对每个 $b$，在 $b$ 的某个邻域内有 $v_{a,b}>h-\varepsilon$。这些邻域覆盖 $K$，取有限子覆盖，令 $g_a$ 为对应有限个 $v_{a,b}$ 的最大值。由于 $V$ 为向量子格，$g_a\in V$；它在整个 $K$ 上严格大于 $h-\varepsilon$，且 $g_a(a)=h(a)$。所以存在 $a$ 的一个邻域，在其中 $g_a<h+\varepsilon$。

随 $a$ 变化，这些邻域也覆盖 $K$。再取有限子覆盖，令 $g$ 为对应有限个 $g_a$ 的最小值。它仍属于 $V$，并在每个点有

$$
h-\varepsilon<g<h+\varepsilon.
$$

故 $\|g-h\|_\infty\le\varepsilon$，证明稠密性。

现在对 $V=JX$ 使用引理：它含常数；若 $f_1,f_2\in K$ 不同，作为线性泛函，它们必在某个 $x\in X$ 处不同，故函数 $Jx$ 分离这两个点；格性质已在 102.1 证明。由引理像空间稠密，而又已知像空间闭，故 $JX=C(K)$，从而

$$
\boxed{X\ \cong\ C(K;\mathbb R)}
$$

为等距格同构，且把序单位送到恒一函数。这正是带序单位的实 AM 空间表示（这里假定范数由序单位给出）。对上一章的主理想 $(I_u,\|\cdot\|_u)$，条件自动满足，所以也具有这样的表示。

## 102.3 对已知连续函数空间的极端态辨认

给定一个紧 Hausdorff 空间 $L$，在 $C(L)$ 上的每个点评价 $\delta_a:h\mapsto h(a)$（$a\in L$）都是保持格模的态，因而极端。反过来，设 $f$ 是 $C(L)$ 上的极端态。任取有限个函数 $h_1,\ldots,h_m\in C(L)$，令

$$
g=\sum_{i=1}^m|h_i-f(h_i)\mathbf1|.
$$

它非负且连续。由保持格模以及 $f(\mathbf1)=1$，$f(g)=0$。如果 $g$ 在 $L$ 上处处严格正，则由紧性它的最小值为正数 $\varepsilon$，于是 $f(g)\ge\varepsilon>0$，矛盾。因此至少有一个 $a\in L$ 使 $g(a)=0$，即 $h_i(a)=f(h_i)$ 对所有 $i$ 成立。于是所有闭集

$$
\{a\in L:h(a)=f(h)\}\quad(h\in C(L))
$$

具有有限交性质，紧性保证交集非空。取交中一点 $a$，便有 $f(h)=h(a)$ 对所有 $h$ 成立，所以 $f=\delta_a$。这样的点唯一，因为紧 Hausdorff 空间中的不同点可由连续函数分离。映射 $a\mapsto\delta_a$ 从 $L$ 到极端态空间连续（由评价拓扑），又是紧到 Hausdorff 的双射，故为同胚。因此构造的 $K$ 在这一例子中精确恢复原紧空间，而不是引入额外的点。

## 102.4 正算子与保单位格映射

设 $K,L$ 为非空紧 Hausdorff 空间，$T:C(K)\to C(L)$ 是处处定义的正线性算子。由于 $-\|h\|_\infty\mathbf1\le h\le\|h\|_\infty\mathbf1$，可得 $|Th|\le\|h\|_\infty T\mathbf1$，故 $\|T\|\le\|T\mathbf1\|_\infty$，又取 $h=\mathbf1$ 得等号：

$$
\|T\|=\|T\mathbf1\|_\infty.
$$

特别是保单位的正算子范数为一。

若进一步 $T\mathbf1=\mathbf1$ 且 $T|h|=|Th|$，则它恰为某个连续映射 $\phi:L\to K$ 的拉回算子。证明：对每个 $b\in L$，定义 $f_b(h)=(Th)(b)$。由正性、保单位及格模保持性，它是 $C(K)$ 上的极端态。由 102.3，存在唯一 $\phi(b)\in K$ 使 $f_b(h)=h(\phi(b))$ 对所有 $h\in C(K)$ 成立。因此 $Th=h\circ\phi$。为说明 $\phi$ 连续，注意 $b\mapsto f_b$ 在弱星拓扑下连续，因为每个评价 $b\mapsto f_b(h)=(Th)(b)$ 都连续；再由 $K$ 与其点评价极端态空间的同胚，$\phi$ 连续。反向任何连续 $\phi$ 的拉回 $h\mapsto h\circ\phi$ 显然正、保单位且保持格模。这样，绝对值结构的严格保持恰好对应对原空间点的连续映射。

## 102.5 习题

<div data-mb-exercise="ch102-ex01">

证明极端态集 $K$ 在弱星拓扑中紧，并证明 $Jx:f\mapsto f(x)$ 为等距格嵌入且像闭。

</div>

<div data-mb-exercise="ch102-ex02">

独立证明格形式的 Stone–Weierstrass 引理，并用它完成 $JX=C(K)$ 的论证。

</div>

<div data-mb-exercise="ch102-ex03">

在 $c_0$ 中取 $u_n=1/n$，利用主理想的序单位范数证明 $(I_u,\|\cdot\|_u)$ 与 $\ell^\infty$ 等距格同构。解释为什么这不意味着 $I_u$ 在原 $c_0$ 范数下等于完整的 $c_0$。

</div>

<div data-mb-exercise="ch102-ex04">

对紧 Hausdorff 空间 $L$，证明 $C(L)$ 的所有极端态都是唯一的点评价，并证明点评价映射是同胚。

</div>

<div data-mb-exercise="ch102-ex05">

设 $T:C(K)\to C(L)$ 正线性且保单位。证明 $\|T\|=1$；若还保持格模，证明 $T$ 必来自连续映射的拉回。若 $K=L=[0,1]$ 且 $(Th)(t)=\tfrac12(h(t)+h(1-t))$，说明它虽保单位、正却不是格同态。

</div>

[本章习题解答](SOLUTIONS.md#第一百零二章)
