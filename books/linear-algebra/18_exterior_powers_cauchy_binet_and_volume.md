# 第十八章　外幂怎样把子式与体积放进一张矩阵

张量积记录一组向量的所有坐标配对。若关心平行四边形的面积或高维体积，还需要知道换两个边的顺序会变号，以及重复取同一条边不会增加体积。外幂正是把这两个要求写进多线性运算。在线性映射上取外幂，就能一次读出它的全部同阶子式，也能直接从奇异值看最大的面积或体积增益。

## 18.1 用交错性消掉重复方向

给 $n$ 维空间 $U$ 固定一组有序基 $e_1,\ldots,e_n$。对 $1\le k\le n$，定义 $\bigwedge^k U$ 以 $e_{i_1}\wedge\cdots\wedge e_{i_k}$（$i_1<\cdots<i_k$）为基。给 $k$ 列向量 $u_1,\ldots,u_k$，以 $X$ 记它们的坐标矩阵。定义 $u_1\wedge\cdots\wedge u_k$ 在有序行子集 $I=(i_1<\cdots<i_k)$ 处的坐标为 $\det X_{I,:}$。这样定义的楔积是交错多线性的：两列互换变号，有重复列时为零。零次外幂约定为标量域。

**命题 18.1（外幂的通用性质）。** 每个交错 $k$-线性映射 $b:U^k\to W$，都唯一写成 $(u_1,\ldots,u_k)\mapsto\widetilde b(u_1\wedge\cdots\wedge u_k)$，其中 $\widetilde b$ 线性。

**证明。** 在外幂的基上指定 $\widetilde b(e_{i_1}\wedge\cdots\wedge e_{i_k})=b(e_{i_1},\ldots,e_{i_k})$，然后线性扩张。另一方面，用多线性展开任意一组输入后，含重复指标的项为零；余项按其指标集合分组，每组因交错性而带上排列的符号，恰得到相应的行列式系数。所以线性扩张给所求因式分解；基值已被条件规定，故唯一。由唯一性，不同基的构造间有保持这项运算的唯一同构。

## 18.2 复合为什么给出 Cauchy–Binet 公式

线性映射 $A:U\to V$ 诱导 $\bigwedge^k A$，将某组向量的楔积送到它们各自像的楔积；若维数不足 $k$，相应外幂是零空间。外幂映射在输入索引 $I$ 与输出索引 $J$ 的矩阵元，就是 $\det A_{J,I}$。因为只需将输入外幂基向量映入目标，再用上面的定义读取一项系数。

**定理 18.2（Cauchy–Binet）。** 对 $B:U\to V$、$A:V\to W$，取定义域与值域的任意有序 $k$ 元索引 $I,J$，则
$$
\det(AB)_{J,I}=\sum_{K}\det A_{J,K}\det B_{K,I},
$$
其中 $K$ 遍历中间空间 $V$ 按基顺序递增的 $k$ 元索引；不足 $k$ 时和为空。

**证明。** $\bigwedge^k(AB)=(\bigwedge^k A)(\bigwedge^k B)$，因为两者在一组简单楔积上都先作用 $B$ 再作用 $A$，而这些向量张成外幂。比较右侧两个矩阵复合所得的 $(J,I)$ 元，便是所列子式和。一般项不必同号，不能用单独一对非零子式推出复合子式非零。

## 18.3 奇异值给出最大的体积增益

设 $U,V$ 为有限维的实或复内积空间。让由任一正交归一基组成的有序基楔积成为正交归一。若 $X$ 由 $k$ 个向量的坐标组成，由 Cauchy–Binet 得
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

**证明。** 取一组右奇异向量的正交基。由各 $k$ 元组的基楔积，经外幂映射得到左奇异向量的相应楔积乘以所取奇异值的乘积；若某个方向落在核里，像为零。所有非零像的目标方向彼此正交归一，因此从这份对角式可直接读出算子范数，最大乘积显然取前 $k$ 个奇异值。取得该值的源向量正是前 $k$ 个右奇异向量的简单楔积；若秩小于 $k$，所有像体积均为零。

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
