# 第十八章　外幂怎样把子式与体积放进一张矩阵

外幂由交错多线性运算定义：交换两个自变量会改变符号，而重复自变量使其为零。线性映射诱导的外幂映射的矩阵由原矩阵的同阶子式组成。本章证明外幂的泛性质和 Cauchy–Binet 公式，并用奇异值刻画外幂映射的算子范数及最大平行体体积增益。

## 18.1 用交错性消掉重复方向

在 $n$ 维向量空间 $U$ 中固定一组有序基 $e_1,\ldots,e_n$。对 $1\le k\le n$，定义 $\bigwedge^k U$ 以 $e_{i_1}\wedge\cdots\wedge e_{i_k}$（$i_1<\cdots<i_k$）为基。给定 $k$ 个列向量 $u_1,\ldots,u_k$，以 $X$ 表示以这些向量坐标为列的矩阵。定义 $u_1\wedge\cdots\wedge u_k$ 在有序行子集 $I=(i_1<\cdots<i_k)$ 处的坐标为 $\det X_{I,:}$。上述楔积是交错多线性的：两列互换变号，有重复列时为零。零次外幂约定为标量域。

**命题 18.1（外幂的通用性质）。** 每个交错 $k$-线性映射 $b:U^k\to W$，都唯一写成 $(u_1,\ldots,u_k)\mapsto\widetilde b(u_1\wedge\cdots\wedge u_k)$，其中 $\widetilde b$ 线性。

**证明。** 在外幂的基上指定 $\widetilde b(e_{i_1}\wedge\cdots\wedge e_{i_k})=b(e_{i_1},\ldots,e_{i_k})$，再作线性延拓。另一方面，用多线性展开任意一组输入后，含重复指标的项为零；其余各项按指标集合分组，每组因交错性而带上排列的符号，其系数恰为相应的行列式。所以线性扩张给所求因式分解；基值已被条件规定，故该线性映射唯一。由唯一性，不同基的构造间有保持这项运算的唯一同构。

## 18.2 复合为什么给出 Cauchy–Binet 公式

线性映射 $A:U\to V$ 诱导 $\bigwedge^k A$，将某组向量的楔积送到它们各自像的楔积；若维数不足 $k$，相应外幂是零空间。外幂映射在输入索引 $I$ 与输出索引 $J$ 的矩阵元，就是 $\det A_{J,I}$。这是由输入外幂基向量的像按定义展开并读取相应坐标得到的。

**定理 18.2（Cauchy–Binet）。** 对 $B:U\to V$、$A:V\to W$，取定义域与值域的任意有序 $k$ 元索引 $I,J$，则
$$
\det(AB)_{J,I}=\sum_{K}\det A_{J,K}\det B_{K,I},
$$
其中 $K$ 遍历中间空间 $V$ 按基顺序递增的 $k$ 元索引；不足 $k$ 时和为空。

**证明。** $\bigwedge^k(AB)=(\bigwedge^k A)(\bigwedge^k B)$，因为两者在一组简单楔积上都先作用 $B$ 再作用 $A$，而这些向量张成外幂。计算右侧两个表示矩阵的乘积的 $(J,I)$ 元，便是所列子式和。求和项不一定同号，因此单个非零乘积项不能保证复合矩阵的相应子式非零。

## 18.3 奇异值给出最大的体积增益

设 $U,V$ 为有限维的实或复内积空间。规定任一标准正交基所诱导的有序基楔积构成标准正交基。若 $X$ 由 $k$ 个向量的坐标组成，由 Cauchy–Binet 得
$$
\|u_1\wedge\cdots\wedge u_k\|^2
=\sum_I|\det X_{I,:}|^2=\det(X^*X).
$$
更一般地，两个简单楔积的内积为对应的交叉 Gram 矩阵行列式，由同一公式证明；故内积不依赖所选正交基。在实空间中，上式的平方根就是这些向量张成的平行体的体积。

**定理 18.3（最大 $k$ 维体积增益）。** 若 $1\le k\le\min(\dim U,\dim V)$，将 $A$ 的奇异值降序记为 $\sigma_1,\sigma_2,\ldots$（包括零）：
$$
\bigl\|\textstyle\bigwedge^k A\bigr\|_{\rm op}
=\prod_{i=1}^k\sigma_i.
$$
这个界在正交归一的输入 $k$ 元组上可以达到，而不只在一般外幂向量上达到。

**证明。** 取一组右奇异向量的正交基。每个 $k$ 元组的基楔积经外幂映射得到左奇异向量的相应楔积乘以所取奇异值的乘积；若某个方向落在核里，像为零。所有非零像的归一化向量彼此正交，因此从这份对角式可直接读出算子范数，最大乘积由前 $k$ 个奇异值取得。达到该值的一个源向量为前 $k$ 个右奇异向量的简单楔积；若秩小于 $k$，所有像体积均为零。

## 习题

<div data-mb-exercise="ch18-ex01">

**练习 18.1。** 在 $\mathbb R^3$ 取 $v=(1,0,1)$、$w=(0,2,-1)$。算 $v\wedge w$ 的三个坐标与平行四边形面积，再用 Gram 行列式核对。

</div>

<div data-mb-exercise="ch18-ex02">

**练习 18.2。** 设 $A=\bigl(\begin{smallmatrix}1&0&1\\0&1&1\end{smallmatrix}\bigr)$、$B=\bigl(\begin{smallmatrix}1&0\\0&1\\1&-2\end{smallmatrix}\bigr)$。比较 $\det(AB)$ 与三个 Cauchy–Binet 求和项。

</div>

<div data-mb-exercise="ch18-ex03">

**练习 18.3。** 若 $A=\operatorname{diag}(5,3,2)$，求它对任意两条正交单位边所作的最大面积增益，并算输入边 $e_1,e_3$ 的实际增益。

</div>

<div data-mb-exercise="ch18-ex04">

**练习 18.4。** 若 $A$ 为 $n$ 阶方阵，证明 $\det(I+tA)$ 中 $t^k$ 的系数为 $\operatorname{tr}(\bigwedge^k A)$；同时说明 $\bigwedge^k A$ 的秩如何从 $\operatorname{rank}A$ 得到。

</div>

<div data-mb-exercise="ch18-ex05">

**练习 18.5。** 对两个可复合的方阵，用外幂证明 $\prod_{i=1}^k\sigma_i(AB)\le(\prod_{i=1}^k\sigma_i(A))(\prod_{i=1}^k\sigma_i(B))$。找出一个在 $k=1$ 严格、满维时取等的例子。

</div>

[本章习题解答](SOLUTIONS.md#第十八章)
