# 第一百八十八章　完美映射与 Čech 完备性的双向保持

连续满射可以严重改变空间的完备性，即使定义域离散且具有相容完备度量，像空间也不一定 Čech 完备。然而若映射还满足闭性以及每条纤维的紧致性，就能控制紧化延拓如何处理原空间与新增点。本章证明完全正则 Hausdorff 空间间的完美满射在两个方向都保持 Čech 完备性，并解释紧纤维和闭映射的具体作用。

## 188.1 完美映射与闭集控制

设 $f:X\to Y$ 为非空完全正则 Hausdorff 空间之间的完美满射，即 $f$ 连续、满射、闭，且每个 $y\in Y$ 的纤维 $f^{-1}(\{y\})$ 紧。第153章已研究其紧性与序列性质，本章强调由闭映射得到的以下邻域控制。

若开集 $U\subseteq X$ 包含整个纤维 $f^{-1}(\{y\})$，则
$$
V=Y\setminus f(X\setminus U)
\tag{188.1}
$$
在 $Y$ 中开（因为 $f$ 闭），包含 $y$，且 $f^{-1}(V)\subseteq U$。这说明纤维的开邻域可以用目标空间中一个邻域的整条逆像来控制，而不只是在纤维的各点处分别控制。

纤维紧性意味着，将 $X$ 嵌入任何 Hausdorff 紧化后，原有纤维仍是紧闭子集；若某个新增点不在其中，可以与整个纤维分开。结合 (188.1)，将得到下文关于紧化延拓的关键结论。

## 188.2 Stone–Čech 延拓保留原空间的纤维

将 $f$ 与 $Y\hookrightarrow\beta Y$ 复合，利用第23章的泛延拓性质，得到唯一连续延拓
$$
\beta f:\beta X\to\beta Y.
$$
因为 $\beta f(X)=Y$ 稠密于 $\beta Y$，且 $\beta f(\beta X)$ 紧、从而在 Hausdorff 空间 $\beta Y$ 中闭，所以 $\beta f$ 满射。

**定理188.1。** 若 $f$ 为完美满射，则对每个 $y\in Y$，
$$
(\beta f)^{-1}(\{y\})=f^{-1}(\{y\}),
\qquad
(\beta f)^{-1}(Y)=X.
\tag{188.2}
$$

**证明。** 由于 $\beta f$ 延拓 $f$，原有纤维中的点都属于左边。为证反向，假设 $z\in\beta X$ 满足 $\beta f(z)=y$，却不属于紧纤维 $F=f^{-1}(\{y\})\subseteq X$。这纤维在 $\beta X$ 中闭，因为紧集的嵌入像仍紧、环境 Hausdorff。由紧 Hausdorff 空间的正规性，取开集 $O\subseteq\beta X$，使 $F\subseteq O$ 且 $z\notin\overline O^{\beta X}$。

令 $U=O\cap X$，它包含整个纤维。由 (188.1)，有 $Y$ 中开邻域 $V$ 含 $y$ 且 $f^{-1}(V)\subseteq U$。取 $\beta Y$ 中开集 $\widetilde V$，使 $\widetilde V\cap Y=V$；于是 $y\in\widetilde V$。集合
$$
(\beta f)^{-1}(\widetilde V)\setminus\overline O^{\beta X}
$$
是 $\beta X$ 中包含 $z$ 的非空开集，故与稠密的 $X$ 相交。选一个交点 $x$，则 $x\in X$ 且 $f(x)=\beta f(x)\in \widetilde V\cap Y=V$，所以 $x\in f^{-1}(V)\subseteq U\subseteq O$；然而选择又保证 $x\notin\overline O^{\beta X}$，矛盾。

因此纤维相等。将等式对 $y\in Y$ 取并，利用 $f$ 满射或定义域全部映入 $Y$，得 $(\beta f)^{-1}(Y)=X$。$\square$

由此也得到余部的像关系
$$
\beta f(\beta X\setminus X)=\beta Y\setminus Y.
\tag{188.3}
$$
一个方向来自 (188.2)，另一方向来自 $\beta f$ 满射且原空间 $X$ 的点全被送到 $Y$。普通连续满射的延拓一般不具有这个关系；完美性正是将原空间纤维与额外边界点分开的原因。

## 188.3 Čech 完备性在完美满射下双向保持

**定理188.2。** 在上述完全正则 Hausdorff 空间之间，若 $f:X\to Y$ 为完美满射，则 $X$ Čech 完备当且仅当 $Y$ Čech 完备。

**证明。** 先设 $Y$ Čech 完备。由定理185.2，$Y$ 在 $\beta Y$ 中是 $G_\delta$ 集。由 (188.2)，$X=(\beta f)^{-1}(Y)$。连续映射的逆像保持可数个开集的交，因此 $X$ 在 $\beta X$ 中是 $G_\delta$ 集，故 Čech 完备。

反过来设 $X$ Čech 完备。由定理185.2，可写
$$
\beta X\setminus X=\bigcup_{n\ge1}C_n,
$$
其中 $C_n$ 在 $\beta X$ 中闭紧。式 (188.3) 保证
$$
\beta Y\setminus Y=\bigcup_{n\ge1}\beta f(C_n).
$$
因为各 $C_n$ 紧，$\beta Y$ Hausdorff，所以每个 $\beta f(C_n)$ 在 $\beta Y$ 中闭。这说明余部为 $F_\sigma$ 集，从而 $Y$ 在其 Stone–Čech 紧化中为 $G_\delta$ 集，即 Čech 完备。$\square$

整个证明的两方向不同：反像方向使用连续性和精确的原空间反像关系，正像方向使用紧闭集的像闭和精确的余部像关系。若去掉完美映射的关键条件，后两种关系就不能保证，因而通常无法保留该结论。

## 188.4 例子与条件的必要性说明

若 $Z$ 为任意非空紧 Hausdorff 空间，且 $Y$ 为完全正则 Hausdorff 空间，则投影 $p:Y\times Z\to Y$ 是完美满射。它连续满射，纤维 $\{y\}\times Z$ 紧；第100章的紧因子投影闭性保证它闭。因此
$$
Y\times Z\text{ Čech 完备}\quad\Longleftrightarrow\quad Y\text{ Čech 完备}.
$$
这把第186章的乘积保持性推广至一个反向判断：如果乘上非空紧因子后得到 Čech 完备空间，则原空间也已经 Čech 完备。

普通连续满射不保持正向完备性。例如给可数集合 $\mathbb Q$ 赋予离散拓扑，写作 $D$，令 $f:D\to\mathbb Q$ 为到通常有理数拓扑的恒等集合映射。它连续满射且纤维单点紧，但不是闭映射：在 $D$ 中任何集合闭，而 $\{1/n:n\ge1\}$ 的像在通常的 $\mathbb Q$ 中不闭，因为0是其极限点。定义域 $D$ 局部紧 Hausdorff，故 Čech 完备；目标 $\mathbb Q$ 不 Baire，故不 Čech 完备（第186章）。

另一方面，闭连续满射若纤维不紧，也可能不保持反向完备性。取通常的 $\mathbb Q$ 到单点空间的常值映射。它连续、满射且闭，但唯一纤维就是非紧的 $\mathbb Q$。目标单点紧，故 Čech 完备；定义域却不是。这两个例子分别说明闭性和纤维紧性在定理188.2中不能任意删除。

## 习题

<div data-mb-exercise="ch188-ex01">

**188.1** 对完美满射 $f:X\to Y$ 和 $y\in Y$，给定包含其完整纤维的开集 $U$，证明式 (188.1) 的集合 $V$ 开且包含 $y$，并核对逆像包含关系。

</div>

<div data-mb-exercise="ch188-ex02">

**188.2** 设非空紧 Hausdorff 空间 $X$ 连续满射到 Hausdorff 空间 $Y$。证明这一映射是完美满射，再用定理188.2说明两者的 Čech 完备性。

</div>

<div data-mb-exercise="ch188-ex03">

**188.3** 对 $Y\times[0,1]\to Y$ 的投影，证明它完美，并说明 $Y\times[0,1]$ Čech 完备与 $Y$ Čech 完备等价。

</div>

<div data-mb-exercise="ch188-ex04">

**188.4** 设可数集合 $\mathbb Q$ 赋予离散拓扑为定义域，而目标为通常拓扑的 $\mathbb Q$。检验恒等集合映射的连续、满射、紧纤维、闭映射四项性质，说明缺少哪一项导致定理无法使用。

</div>

<div data-mb-exercise="ch188-ex05">

**188.5** 若 $X,Y$ 均可度量，且之间存在完美满射 $f:X\to Y$，证明 $X$ 完全可度量当且仅当 $Y$ 完全可度量，并解释它不声称某个预先固定的度量自动完备。

</div>
