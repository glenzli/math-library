# 第十九章　最佳低秩近似与等号条件

第八章给出了奇异值截断的算子范数误差。本章利用秩与核维数的关系证明任意低秩近似的逐奇异值误差下界，由此得到截断矩阵在 Schatten 范数及算子范数下的最优性，并进一步刻画 Frobenius 范数下的全部最佳近似。

## 19.1 奇异值的极大极小原理

设 $A:\mathbb F^n\to\mathbb F^m$，其中 $\mathbb F=\mathbb R$ 或 $\mathbb C$，记 $p=\min(m,n)$。将奇异值按非增次序排列为 $\sigma_1(A),\ldots,\sigma_p(A)$；为统一处理定义域中的子空间，将序列延拓至 $n$，补上的值均为零。$\|\cdot\|_2$ 为向量的欧氏范数，矩阵的相应算子范数写 $\|\cdot\|_{\mathrm{op}}$。

**定理 19.1（奇异值的极小极大）。** 对 $1\le j\le n$，
$$
\sigma_j(A)=\max_{\dim S=j}\ \min_{\substack{x\in S\\\|x\|_2=1}}\|Ax\|_2 .
\tag{19.1}
$$

**证明。** 取一组完整的标准正交右奇异向量 $v_1,\ldots,v_n$。在前 $j$ 个向量的张成空间内，每个单位输入的输出范数至少为 $\sigma_j(A)$，而 $v_j$ 达到这一下界。反过来，任一 $j$ 维空间 $S$ 与 $\operatorname{span}(v_j,\ldots,v_n)$ 的交空间维数至少为一，因为它们的维数之和为 $n+1$。在交空间中取单位向量，由第 $j$ 个及其后各右奇异向量的张成关系，输出范数至多 $\sigma_j(A)$。综合两侧不等式，得到式（19.1），包括 $\sigma_j=0$ 的情况。

## 19.2 Schatten 范数下的最佳低秩近似

**定理 19.2（逐奇异值的低秩近似下界）。** 若 $\operatorname{rank}B\le k$ 且 $0\le k<p$，则对 $1\le j\le p-k$，
$$
\sigma_j(A-B)\ge\sigma_{k+j}(A).
\tag{19.2}
$$
取截断 $A_k=\sum_{i=1}^k \sigma_i u_i v_i^*$，该下界同时取等；其余奇异值均为零。因此对任意 $1\le q<\infty$，在由 $\|M\|_{S_q}=(\sum_i\sigma_i(M)^q)^{1/q}$ 定义的 Schatten 范数下，最小误差为 $(\sum_{i>k}\sigma_i(A)^q)^{1/q}$；算子范数下则为 $\sigma_{k+1}(A)$。

**证明。** 记 $S$ 为 $A$ 的前 $k+j$ 个右奇异向量张成的空间。核的余维不超过 $k$，故 $S\cap\ker B$ 的维数至少为 $j$。取其中一个 $j$ 维子空间，在其全部单位向量上 $(A-B)x=Ax$，长度不小于 $\sigma_{k+j}(A)$。对这一子空间应用式（19.1）即得式（19.2）。而 $A-A_k$ 的非零奇异值为截断所舍去的非零奇异值，故每个下界都取等。对于 $q<\infty$，逐项取 $q$ 次幂再相加；算子范数对应 $j=1$。若 $k$ 至少为 $A$ 的秩，可取 $B=A$，误差为零。

$q=2$ 是 Frobenius 范数，即所有矩阵元的模平方之和开方。这是因为 $\sum_i \sigma_i^2=\operatorname{tr}(A^*A)$。对于它，还可以准确描述所有等号矩阵；算子范数则未必有同样的唯一性。

## 19.3 Frobenius 最佳近似的等号刻画

**定理 19.3（Frobenius 最佳近似的所有等号）。** 若 $0<k<\operatorname{rank}A$，记 $\beta=\sigma_k(A)^2$。所有秩不超过 $k$ 的 Frobenius 最佳近似恰是 $B=PA$：$P$ 为秩 $k$ 的正交投影，保留 $AA^*$ 中特征值严格大于 $\beta$ 的全部方向，舍弃严格小于 $\beta$ 的全部方向，并在特征值等于 $\beta$ 的空间中补足所需维数。特别地，最佳矩阵唯一当且仅当 $\sigma_k(A)>\sigma_{k+1}(A)$。

**证明。** 对任意候选 $B$，先取 $P$ 为其列空间上的正交投影。分解
$$
A-B=(I-P)A+(PA-B)
$$
的两项每一列都正交，故平方误差是两项的平方误差之和。取 $B=PA$ 才能在给定列空间中使第二项为零。剩余问题等价于最大化 $\|PA\|_{\mathrm F}^2$。取 $AA^*$ 的一组完整的标准正交特征基 $u_i$，将奇异值的平方 $w_i=\sigma_i(A)^2$ 补零至 $m$ 项，令 $t_i=\|Pu_i\|^2$。则 $0\le t_i\le1$、$\sum_i t_i=\operatorname{rank}P\le k$，并且 $\|PA\|_{\mathrm F}^2=\sum_i w_i t_i$。差值可直接改写成
$$
\sum_{i=1}^k w_i-\sum_{i=1}^m w_i t_i
=\sum_{w_i>\beta}(w_i-\beta)(1-t_i)
+\sum_{w_i<\beta}(\beta-w_i)t_i
+\beta(k-\operatorname{rank}P).
\tag{19.3}
$$
右边各项非负。因 $\beta>0$，等号恰要求 $\operatorname{rank}P=k$，对应严格大于阈值特征值的所有 $u_i$ 落在 $\operatorname{im}P$ 内，对应严格小于阈值特征值的基向量属于其正交补。对应阈值的特征空间不产生额外差值，可从其中任取所需维数的子空间。若第 $k$ 个与下一特征值相等，则满足条件的投影不唯一，而且不同的选择给不同 $PA$：该重特征空间包含于 $\operatorname{im}A$，所以改变其投影就改变 $PA$。存在严格谱间隔时，投影的像唯一确定为前 $k$ 维空间。

如 $A=\operatorname{diag}(3,1)$、$k=1$，Frobenius 最佳矩阵只有 $\operatorname{diag}(3,0)$；但在算子范数下，所有 $B=\operatorname{diag}(b,0)$、$2\le b\le4$ 都达到最佳误差一。不同范数的最优近似矩阵及其唯一性未必相同。

## 习题

[本章习题解答](SOLUTIONS.md#第十九章)

<div data-mb-exercise="ch19-ex01">

**练习 19.1。** 将 $A=\operatorname{diag}(7,4,2,1)$ 逼近为秩至多二的矩阵。分别求算子范数、Frobenius 范数及 $S_1$ 下的最小误差，并判断 Frobenius 最佳矩阵是否唯一。

</div>

<div data-mb-exercise="ch19-ex02">

**练习 19.2。** 取 $A=\operatorname{diag}(5,3,3,1)$、$k=2$，写出全部 Frobenius 最佳矩阵的参数表示，说明参数怎样重复计数，并给最小误差。

</div>

<div data-mb-exercise="ch19-ex03">

**练习 19.3。** 对 $A=\operatorname{diag}(4,2)$、$k=1$，找出全部形如 $\operatorname{diag}(b,0)$ 的算子范数最佳矩阵（$b$ 为实数）。其中哪些同时是 Frobenius 最佳矩阵？

</div>

<div data-mb-exercise="ch19-ex04">

**练习 19.4。** 设 $A:\mathbb F^4\to\mathbb F^3$ 的奇异值为 $6,4,2$。若 $\operatorname{rank}B\le1$，仅比较 $\|A-B\|_{\mathrm{op}}$ 知道的最佳下界是什么？再说明 $A-B$ 至少有两个不小于二的奇异值，并给一个同时达到两个逐奇异值下界的 $B$。

</div>

<div data-mb-exercise="ch19-ex05">

**练习 19.5。** 取 $A=\operatorname{diag}(5,4,3,2,1)$，允许误差不超过三。分别求算子范数、Frobenius 范数要求的最低近似秩，解释二者为何不同。

</div>
