# 第六十九章　满角怎样保留代数的模结构

有限列模的算子就是矩阵，而矩阵中的一个投影可以切出一个较小的列模及它的算子代数。对矩阵取角一般会改变元素数目、单位和可见的矩阵大小，因此不一定产生原代数的同构。不过，如果这个投影生成了全部矩阵理想，那么切出的列模仍能通过两个方向的内积恢复两边的代数。我们将精确证明这种满角对应，并用联结代数说明为什么“保留同一种模关系”与“两个角星同构”是不同强度的主张。

## 69.1　投影切出的两份内积

设 $\mathcal A$ 是非零含幺 $C^*$ 代数，$p=p^*=p^2$ 是 $M_n(\mathcal A)$ 中的非零投影，$n\ge1$。令
$$
B=pM_n(\mathcal A)p,\qquad E=p\mathcal A^n.
$$
$B$ 是单位为 $p$ 的闭星子代数，因 $m\mapsto pmp$ 是有界幂等映射。按[第六十八章](68_hilbert_cstar_modules_and_adjointable_operators.md)，左乘 $p$ 是列模的可伴随正交投影，所以 $E$ 闭且完备。左乘 $B$ 和右乘 $\mathcal A$ 定义交换的两个作用。

在 $E$ 上定义右内积 $\langle x,y\rangle_{\mathcal A}=x^*y$ 和左内积 $\langle x,y\rangle_B=xy^*$，后者对第一个变量线性。因为 $x=px$、$y=py$，左内积确实属于 $B$，且正性成立。将列 $x$ 作为 $M_{n+1}(\mathcal A)$ 的右上矩阵块，施加 $C^*$ 恒等式及伴随保持范数，得到 $\|x^*x\|=\|xx^*\|$；故两份内积给出的模范数一致，并且左内积同样正定且完备。两个作用均对另一侧内积有伴随，例如
$$
\langle bx,y\rangle_{\mathcal A}=\langle x,b^*y\rangle_{\mathcal A},\qquad
\langle xa,y\rangle_B=\langle x,ya^*\rangle_B.
$$
两内积之间还有相容关系
$$
\langle x,y\rangle_B z=x\langle y,z\rangle_{\mathcal A}.
$$
它实际上就是矩阵的结合律。

## 69.2　满投影的内积刻画

称右 Hilbert $\mathcal A$ 模 $E$ 为满的，若其内积值的线性张成在范数下稠密于 $\mathcal A$；对左模类似。称 $p$ 为满投影，若包含 $p$ 的最小闭双边理想为整个 $M_n(\mathcal A)$。

**定理 69.1（满角的内积条件）。** 上述双模 $E$ 的左内积总是满的，其右内积满当且仅当 $p$ 是满投影。

**证明。** 对标准列 $e_i,e_j$，任取 $a\in\mathcal A$，有
$$
\langle pe_i a,pe_j\rangle_B=pE_{ij}(a)p,
$$
其中 $E_{ij}(a)$ 是只在第 $(i,j)$ 位放入 $a$ 的矩阵。它们线性张成 $B$，所以左满。

令
$$
I=\overline{\operatorname{span}}\{x^*y:x,y\in E\}.
$$
该闭线性子空间对乘法左右作用封闭，因为 $a(x^*y)b=(xa^*)^*(yb)$，还对伴随封闭。写 $x=pu,y=pv$，则 $x^*y=u^*pv=\sum_{i,j}u_i^*p_{ij}v_j$；反过来取 $u=e_i a^*,v=e_j b$ 可得到任意 $ap_{ij}b$。于是 $I$ 恰为由全部 $p_{ij}$ 生成的闭双边理想。

矩阵理想 $M_n(I)$ 包含 $p$，所以由 $p$ 生成的闭双边理想包含于 $M_n(I)$。另一方面，
$$
E_{ki}(a)pE_{j\ell}(b)=E_{k\ell}(ap_{ij}b).
$$
取有限线性组合及范数极限，便得到 $M_n(I)$ 的全部元素。因此 $p$ 生成的理想等于 $M_n(I)$，它是全矩阵代数当且仅当 $I=\mathcal A$。这即是右满条件。

称一个 $B$–$\mathcal A$ 双模为相抵双模（imprimitivity bimodule），若它有满的左、右 Hilbert 模结构，两份内积范数一致，左右作用交换，跨内积满足 69.1 节的两条伴随相容式与结合相容式。两代数之间存在这样的双模时称它们强 Morita 等价。本章直接由定理 69.1 得出：满角 $pM_n(\mathcal A)p$ 与 $\mathcal A$ 强 Morita 等价。这里不需要把代数的元素逐个建立双射；例如 $\mathcal A=\mathbb C$ 时 $M_2(\mathbb C)$ 与 $\mathbb C$ 已经是强 Morita 等价的，却因复向量空间维数不同而不可能星同构。

## 69.3　切出列模的全部算子

**命题 69.2（角代数恰是模算子代数）。** 即使 $p$ 未必满，仍有自然等距星同构
$$
\mathcal L(E)=\mathcal K(E)\cong pM_n(\mathcal A)p.
$$

**证明。** 任取 $T\in\mathcal L(E)$，对标准模定义 $\widetilde T(x)=T(px)$，并将结果包含回 $\mathcal A^n$。它有界，伴随为 $\widetilde{T^*}$：因为对 $y\in\mathcal A^n$ 和 $z\in E$，$\langle z,y\rangle=\langle z,py\rangle$，从而伴随等式可从 $E$ 延伸到全列模。并且 $\widetilde T=p\widetilde T p$。由命题 68.4 得到一个角内矩阵。反过来角内矩阵左乘于 $E$，伴随由其共轭转置给出，二者互逆并保持乘法和伴随，故是等距星同构。

模秩一算子 $\theta_{x,y}$ 对应矩阵 $xy^*$。由定理 69.1 的左满证明，这些矩阵已经线性张成整个角，故 $\mathcal K(E)=\mathcal L(E)$。

## 69.4　联结代数和两份满性

将两代数和模放在一块矩阵中：
$$
\mathfrak L(E)=
\begin{pmatrix}B&E\\ E^*&\mathcal A\end{pmatrix}
\subset M_{n+1}(\mathcal A).
$$
这里 $E^*=\{x^*:x\in E\}$，而右上块是 $n\times1$ 列。此集合恰等于 $dM_{n+1}(\mathcal A)d$，其中 $d=\operatorname{diag}(p,1)$，因而是 $C^*$ 代数。它有两个互相正交的投影 $P=\operatorname{diag}(p,0)$、$Q=\operatorname{diag}(0,1)$，和为单位 $d$，两个对角角分别为 $B,\mathcal A$。

**命题 69.3（联结代数中的满性）。** $Q$ 在 $\mathfrak L(E)$ 中总是满的；$P$ 满当且仅当 $E$ 右满。

**证明。** 由 $Q$ 生成的理想包含右下角的全部元素，以及左上角为零、仅右上或左下非零的矩阵，因这两类矩阵分别是某元素右乘 $Q$ 或左乘 $Q$ 的结果。右上块乘左下块给出左上块 $xy^*$，它们线性张成 $B$。故该理想是整个联结代数。

对于 $P$ 同理，其生成理想包含左上和两个非对角块。而任意 $mPn$ 的右下块恰是一项 $x^*y$，其中 $x,y\in E$；取闭线性张成得到的生成理想，其右下块必属于理想 $I$（取右下块是连续操作）。反过来，任意 $x^*y$ 都由乘积 $mPn$ 得到，而且可以让其余块为零，故该理想的右下角恰为 $I$。于是它等于整个联结代数当且仅当 $I=\mathcal A$。

因此满角对应不只是范数比较。它可以具体表示为同一个代数里用两个互补满投影得到的角，两个非对角块保留了双方的内积信息。如果投影不满，联结代数仍存在，但右内积可能只看见 $\mathcal A$ 的一个真理想。

## 习题

[查看本章题解](SOLUTIONS.md#第六十九章)

<div data-mb-exercise="ch69-ex01">

**练习 69.1（坐标满角）。** 对 $1\le k\le n$，取 $p=\operatorname{diag}(1,\ldots,1,0,\ldots,0)$，有 $k$ 个 $1$。识别 $E$、$B$，证明 $p$ 满。

</div>

<div data-mb-exercise="ch69-ex02">

**练习 69.2（中心分量遗漏）。** $\mathcal A=\mathbb C\oplus\mathbb C$，将 $M_2(\mathcal A)$ 识别为两个 $M_2(\mathbb C)$ 的直和。若 $p=(p_1,p_2)$ 非零，求满性条件、$B$ 和右内积理想 $I$，允许一个分量为零。

</div>

<div data-mb-exercise="ch69-ex03">

**练习 69.3（有限维联结代数）。** 设 $\mathcal A=\mathbb C$，$p$ 为 $M_n(\mathbb C)$ 中秩 $k>0$ 的投影。识别 $\mathfrak L(E)$ 及 $P,Q$ 的秩，从中读出两个角。

</div>

<div data-mb-exercise="ch69-ex04">

**练习 69.4（连接空间上的连续投影）。** 在 $\mathcal A=C([0,1])$ 中，证明 $M_n(\mathcal A)$ 的投影 $p$ 若非零则必满。提示：首先说明点值秩恒定，再考察对角元素之和。

</div>

<div data-mb-exercise="ch69-ex05">

**练习 69.5（矩形部分等距与模同构）。** 对投影 $p\in M_n(\mathcal A)$、$q\in M_m(\mathcal A)$，证明存在保持内积且满射的右模线性映射 $p\mathcal A^n\to q\mathcal A^m$ 当且仅当存在矩形矩阵 $v\in M_{m,n}(\mathcal A)$ 满足 $v^*v=p$、$vv^*=q$。允许零投影。

</div>
