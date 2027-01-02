# 第一百一十七章 基本不连通紧空间与 Grothendieck 定理的推广

上一章证明 $\ell^\infty=C(\beta\mathbb N)$ 具有 Grothendieck 性质，其中的关键是沿两两不交的开闭集定义有界标量序列到连续函数空间的有界线性算子。本章证明基本不连通紧空间具有所需的拓扑结构，并将 Phillips 引理的应用推广到这类空间。第118章进一步讨论相应的 Banach 格的可数序完备性。

## 117.1 基本不连通与开闭集基

设 $K$ 为紧 Hausdorff 空间。连续实函数 $f\in C(K)$ 的余零集是 $\{x:f(x)\ne0\}$。若每个余零集的闭包都是开集，则称 $K$ 为基本不连通（basically disconnected）。闭包本身闭，故该条件等价于这些闭包是开闭集。若任意开集的闭包均开，则称极端不连通（extremally disconnected）；后一性质蕴含前者。

基本不连通空间具有开闭集拓扑基。给定 $x\in U$ 且 $U$ 开，由紧 Hausdorff 空间的正则性，可取开邻域 $V$ 使 $x\in V\subset\overline V\subset U$。由正规性及 Urysohn 引理选取 $f:K\to[0,1]$，$f(x)=1$、$f=0$ 在 $K\setminus V$ 上。则余零集的闭包包含 $x$ 且含于 $\overline V\subset U$，又是开闭集，即得所需的开闭邻域。

任意可数族开闭集 $C_j$ 的并是余零集：函数级数 $\sum_{j\ge1}2^{-j}\mathbf1_{C_j}$ 一致收敛，且其取正值的集合为 $\bigcup_jC_j$。由基本不连通性得

$$
\overline{\bigcup_{j\in A}C_j}\text{ 是开闭集}\qquad(A\subset\mathbb N).
$$

若两组指标互不相交，且原 $C_j$ 两两不交，则相应两个并也是不交开集。这两个并的闭包仍不交：第一并集的闭包为开集，而该闭包与第二并集不相交（第二并集为开集）；于是第二并集的闭包亦与第一并集的闭包不相交。这一性质将在构造有界序列的延拓时使用。

## 117.2 不交开闭集上的有界函数拼接

设 $C_j$ 是 $K$ 上两两不交的开闭集。我们证明存在有界线性 $V:\ell^\infty\to C(K)$，满足 $\|V\|\le1$ 及

$$
Ve_j=\mathbf1_{C_j}.
$$

首先对仅取有限个标量值的有界序列 $a=(a_j)$ 定义该算子。记各标量值为 $\lambda_1,\ldots,\lambda_m$，$A_i=\{j:a_j=\lambda_i\}$，令

$$
D_i=\overline{\bigcup_{j\in A_i}C_j},\qquad
V(a)=\sum_{i=1}^m\lambda_i\mathbf1_{D_i}.
$$

各 $D_i$ 为开闭集且两两不交，因此 $V(a)$ 连续，$\|V(a)\|_\infty\le\|a\|_\infty$。在 $C_j$ 上，$V(a)$ 等于 $a_j$；在 $K\setminus \overline{\bigcup_j C_j}$ 上为零。由于有限个闭包的并等于有限个并集的闭包，这些开闭集的并恰为 $\overline{\bigcup_jC_j}$。因此该连续函数由上述取值条件唯一确定：若两个连续函数满足上述条件，则在 $\bigcup_j C_j$（及其闭包）相等，并在闭包之外同为零。由这一唯一性，算子保持有限值序列的加法与数乘，故 $V$ 线性。

有界标量序列可在 $\ell^\infty$ 范数下由有限值序列逼近（对实数取有限区间划分，对复数取有界区域的有限网格划分），于是利用范数界和 $C(K)$ 完备性，将 $V$ 唯一连续延拓至整个 $\ell^\infty$。当 $a=e_j$ 时，函数 $\mathbf1_{C_j}$ 满足上述取值与补集上为零的条件，因此即为算子的像。如果每个 $C_j$ 非空，则 $V$ 等距，因为在任意 $C_j$ 上取得 $a_j$，有 $\|V(a)\|_\infty\ge\sup_j|a_j|$。若有空集，范数估计及指标函数关系仍成立，但不一定等距。

应注意，该构造并不要求无限级数 $\sum_j a_j\mathbf1_{C_j}$ 在整个空间上一致收敛（这对一般有界序列并不成立）。该构造利用闭包的性质保证了连续延拓。

## 117.3 由 Phillips 引理推广 Grothendieck 性质

**定理。** 若紧 Hausdorff 空间 $K$ 基本不连通，则 $C(K)$ 是 Grothendieck 空间。

设 $\varphi_n\in C(K)^*$ 弱星零。由 Riesz 表示定理将其表示为正则测度 $\mu_n\in M(K)$，由一致有界原理 $\sup_n\|\mu_n\|<\infty$。采用第116章的 Dieudonné–Grothendieck 测度弱紧判据（其中充分性作为外部定理引用）。若 $\{\mu_n\}$ 不相对弱紧，则存在不交开集 $U_j$ 与递增下标 $n_j$，使 $|\mu_{n_j}|(U_j)\ge\eta>0$。与第116章相同，可令下标严格递增：任何固定有限个测度在不交开集上的变差趋零。由第116章的相位分组与开闭集近似（由117.1节，空间具有开闭集基），可找到开闭集 $C_j\subset U_j$，使

$$
|\mu_{n_j}(C_j)|\ge\eta/16.
$$

对该不交开闭集族应用 117.2 的算子 $V$，从而 $\theta_j=V^*\varphi_{n_j}$ 是 $(\ell^\infty)^*$ 中的弱星零列。由 Phillips 引理得 $\sum_k|\theta_j(e_k)|\to0$，但

$$
|\theta_j(e_j)|=|\varphi_{n_j}(\mathbf1_{C_j})|
=|\mu_{n_j}(C_j)|\ge\eta/16,
$$

矛盾。因此 $\{\mu_n\}$ 相对弱紧。由 Eberlein–Šmulian 定理，任意子序列均有弱收敛子列，且极限必须为原弱星极限零。故原序列弱收敛于零，Grothendieck 性质成立。

## 117.4 两个拓扑边界例子

离散集合 $I$ 的 Stone–Čech 紧化 $\beta I$ 极端不连通。为此考虑稠密的离散子集 $I$：任意开集 $U\subset\beta I$ 的闭包等于 $\overline{U\cap I}$。因为 $I$ 稠密，对 $U$ 中任意一点，其每个邻域都与 $U\cap I$ 相交，故得等式。任意 $A\subset I$ 的闭包是开闭集（由指标函数的连续延拓得到），因此 $U$ 的闭包为开。于是 $\ell^\infty(I)=C(\beta I)$ 对任意指标集合都具有 Grothendieck 性质。

零维紧空间（即具有开闭集基的紧空间）未必基本不连通。例如 $K=\{0\}\cup\{1/n:n\ge1\}$，其孤立点单集和包含序列尾部的零点邻域构成开闭基。令 $U=\{1/(2n):n\ge1\}$；它是可数个开闭单点的并，因而是余零集，但其闭包含零却不含奇数指标对应的各项，故非开集。该 $C(K)$ 与收敛序列空间 $c$ 等距同构，后者可分但非反身（包含闭子空间 $c_0$），故不具有 Grothendieck 性质。该例说明在孤立点上指定任意有界函数值未必能连续延拓至零点。

## 117.5 习题

<div data-mb-exercise="ch117-ex01">

证明可数个余零集的并也是余零集。若 $K$ 基本不连通，证明这类并的闭包是开闭集。

</div>

<div data-mb-exercise="ch117-ex02">

设 $U,V$ 是不交开集且 $\overline U$ 开。证明 $\overline U\cap\overline V=\emptyset$。据此证明有限值序列拼接中的开闭支撑两两不交。

</div>

<div data-mb-exercise="ch117-ex03">

证明拼接算子 $V$ 的线性性、范数界及对一般有界序列的一致延拓；若所有 $C_j$ 非空，构造一个范数一的左逆。

</div>

<div data-mb-exercise="ch117-ex04">

对 $K=\{0\}\cup\{1/n\}$，验证它有开闭基但不是基本不连通，并举例说明孤立点上的有界标量序列未必具有连续延拓。

</div>

<div data-mb-exercise="ch117-ex05">

证明对任意集合 $I$，$\beta I$ 极端不连通。若 $I$ 无限，证明 $\ell^\infty(I)$ 为非反身的 Grothendieck 空间。

</div>

[本章习题解答](SOLUTIONS.md#第一百一十七章)
