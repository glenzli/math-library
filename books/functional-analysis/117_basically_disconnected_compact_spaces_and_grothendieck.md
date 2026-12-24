# 第一百一十七章 基本不连通紧空间与 Grothendieck 定理的推广

上一章证明 $\ell^\infty=C(\beta\mathbb N)$ 具有 Grothendieck 性质，其中决定性的几何步骤是：从一列两两不交的开闭集，可以构造一个接受任意有界标量序列的有界连续函数族。这个步骤并不专属于自然数的 Stone–Čech 紧化。本章从闭包保持开性的较弱拓扑条件出发，抽象出足够的开闭集结构，并将同一 Phillips 引理方法推广到一大类紧空间上的连续函数空间。这也为下一章从 Banach 格的可数序完备性推出 Grothendieck 性质做好准备。

## 117.1 基本不连通与开闭集基

设 $K$ 为紧 Hausdorff 空间。连续实函数 $f\in C(K)$ 的余零集是 $\{x:f(x)\ne0\}$。若每个余零集的闭包都是开集，则称 $K$ 为基本不连通（basically disconnected）。闭包本身闭，故该条件实际要求这些闭包是开闭集。若任意开集的闭包均开，则称极端不连通（extremally disconnected）；显然后一性质蕴含前者。我们只需要基本不连通。

基本不连通空间具有开闭集拓扑基。给定 $x\in U$ 且 $U$ 开，使用紧 Hausdorff 空间的正则和正规性，取开邻域 $V$ 使 $x\in V\subset\overline V\subset U$。由 Urysohn 引理选 $f:K\to[0,1]$，$f(x)=1$、$f=0$ 在 $K\setminus V$ 上。则余零集的闭包包含 $x$ 且含于 $\overline V\subset U$，又是开闭集，这给所需局部基。

另外，任何可数个开闭集 $C_j$ 的并是余零集：连续函数 $\sum_{j\ge1}2^{-j}\mathbf1_{C_j}$ 一致收敛，且其严格正集恰为 $\bigcup_jC_j$。因而基本不连通条件给

$$
\overline{\bigcup_{j\in A}C_j}\text{ 是开闭集}\qquad(A\subset\mathbb N).
$$

若两组下标不交，且原 $C_j$ 两两不交，则相应两个并也是不交开集。这两个并的闭包仍不交：第一个闭包为开集，而它不交第二个并（第二个并本身开）；于是第二个闭包也不能进入第一个闭包。这是后面延拓有界序列时的重要条件。

## 117.2 不交开闭集上的有界函数拼接

设 $C_j$ 是 $K$ 上两两不交的开闭集。我们证明存在有界线性 $V:\ell^\infty\to C(K)$，满足 $\|V\|\le1$ 及

$$
Ve_j=\mathbf1_{C_j}.
$$

先对于只取有限个不同标量值的有界序列 $a=(a_j)$ 定义。记各标量值为 $\lambda_1,\ldots,\lambda_m$，$A_i=\{j:a_j=\lambda_i\}$，令

$$
D_i=\overline{\bigcup_{j\in A_i}C_j},\qquad
V(a)=\sum_{i=1}^m\lambda_i\mathbf1_{D_i}.
$$

各 $D_i$ 为开闭集且两两不交，因此 $V(a)$ 连续，$\|V(a)\|_\infty\le\|a\|_\infty$。在 $C_j$ 上，$V(a)$ 等于 $a_j$；在 $K\setminus \overline{\bigcup_j C_j}$ 上为零。还因为有限个闭包的并等于有限个并集的闭包，它们的并恰为 $\overline{\bigcup_jC_j}$。所以这个连续函数被前述取值条件唯一决定：两者若满足相同条件，则在 $\bigcup_j C_j$（及其闭包）相等，并在闭包之外同为零。由这一唯一性，有限值序列的加法和数乘对应的函数也分别相加和数乘，故 $V$ 线性。

有界标量序列可在 $\ell^\infty$ 范数下由有限值序列逼近（把有界实区间或复平面有界网格有限划分），于是利用范数界和 $C(K)$ 完备性，将 $V$ 唯一连续延拓到全部 $\ell^\infty$。当 $a=e_j$ 时，函数 $\mathbf1_{C_j}$ 满足上述指定值与零区间，因此正是延拓像。如果每个 $C_j$ 非空，则 $V$ 等距，因为在任意 $C_j$ 上取得 $a_j$，有 $\|V(a)\|_\infty\ge\sup_j|a_j|$。若有空集，仍然成立所需的范数上界和指标函数关系，但不一定等距。

注意这种拼接的本质并不是无限级数 $\sum_j a_j\mathbf1_{C_j}$ 在整个空间上的一致收敛（这对一般有界序列并不成立）。在聚点处函数值需要连续延拓，正是闭包结构保证了这一点。

## 117.3 由 Phillips 引理推广 Grothendieck 性质

**定理。** 若紧 Hausdorff 空间 $K$ 基本不连通，则 $C(K)$ 是 Grothendieck 空间。

设 $\varphi_n\in C(K)^*$ 弱星零。将其由 Riesz 表示为正则测度 $\mu_n\in M(K)$，由一致有界原理 $\sup_n\|\mu_n\|<\infty$。调用第116章陈述的 Dieudonné–Grothendieck 测度弱紧判据（其充分性仍作为经典定理使用）。若 $\{\mu_n\}$ 不相对弱紧，则存在不交开集 $U_j$ 与递增下标 $n_j$，使 $|\mu_{n_j}|(U_j)\ge\eta>0$。可令下标递增的理由与前章相同：任何固定有限个测度在不交开集上的变差趋零。由第116章的相位分组与开闭集近似（这里已有开闭集基），可找到开闭集 $C_j\subset U_j$，使

$$
|\mu_{n_j}(C_j)|\ge\eta/16.
$$

对这些不交开闭集使用 117.2 的算子 $V$，从而 $\theta_j=V^*\varphi_{n_j}$ 是 $(\ell^\infty)^*$ 中的弱星零列。Phillips 引理给 $\sum_k|\theta_j(e_k)|\to0$，但

$$
|\theta_j(e_j)|=|\varphi_{n_j}(\mathbf1_{C_j})|
=|\mu_{n_j}(C_j)|\ge\eta/16,
$$

矛盾。因此 $\{\mu_n\}$ 相对弱紧。通过 Eberlein–Šmulian 定理，任何子序列都可进一步抽取弱收敛的子列，且极限必须为原弱星极限零。于是原序列弱零，此即 Grothendieck 性质。该证明完整地展示了拓扑性质如何用于算子拼接，也明确保留了经典测度弱紧判据的依赖。

## 117.4 两个拓扑边界例子

离散集合 $I$ 的 Stone–Čech 紧化 $\beta I$ 极端不连通。一个证明是使用稠密的离散子集 $I$：任意开集 $U\subset\beta I$ 的闭包等于 $\overline{U\cap I}$。因为 $I$ 稠密，每个 $U$ 内点任意邻域都与 $U\cap I$ 相交，故得等式。任意 $A\subset I$ 的闭包是开闭集（指标函数延拓），因此 $U$ 的闭包为开。于是 $\ell^\infty(I)=C(\beta I)$ 对任意指标集合都具有 Grothendieck 性质。

相反，零维紧空间（只要求有开闭集基）未必基本不连通。例如 $K=\{0\}\cup\{1/n:n\ge1\}$，可用孤立点与包含尾部的邻域形成开闭基。令 $U=\{1/(2n):n\ge1\}$；它是可数个开闭单点的并，因而是余零集，但其闭包还包含零而不包含奇数编号的趋零点，不是开集。该 $C(K)$ 与收敛序列空间 $c$ 等距同构，后者可分但非反身（包含闭子空间 $c_0$），故不具有 Grothendieck 性质。也可利用这一例子直观看出在零点处给不同孤立点赋任意有界值时，未必能够连续延拓。

## 117.5 习题

<div data-mb-exercise="ch117-ex01">

证明可数个余零集的并也是余零集。若 $K$ 基本不连通，证明这类并的闭包是开闭集。

</div>

<div data-mb-exercise="ch117-ex02">

设 $U,V$ 是不交开集且 $\overline U$ 开。证明 $\overline U\cap\overline V=\emptyset$。据此核对章中有限值序列拼接的开闭支撑互不相交。

</div>

<div data-mb-exercise="ch117-ex03">

证明拼接算子 $V$ 的线性性、范数界及对一般有界序列的一致延拓；若所有 $C_j$ 非空，构造一个范数一的左逆。

</div>

<div data-mb-exercise="ch117-ex04">

对 $K=\{0\}\cup\{1/n\}$，验证它有开闭基但不是基本不连通，并举例说明任意有界标量序列不能在这些孤立点上直接连续拼接。

</div>

<div data-mb-exercise="ch117-ex05">

证明对任意集合 $I$，$\beta I$ 极端不连通。若 $I$ 无限，证明 $\ell^\infty(I)$ 为非反身的 Grothendieck 空间。

</div>

[本章习题解答](SOLUTIONS.md#第一百一十七章)
