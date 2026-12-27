# #h-c84a5be3e82b1f8d 三角换基与标准旗

本页对应《线性代数》第 164 章命题 164.1。来源为修订 `60824fdc9169614e9c27d38686b90b4f7387a47f` 的 `books/linear-algebra/164_triangular_double_cosets_and_flag_coordinates.md` 第 7–21 行。

在 $\mathbb F^n$ 中，令 $F_i=\operatorname{span}(e_1,\ldots,e_i)$，其中 $0\le i\le n$。记 $B$ 为可逆上三角矩阵群，并对任意可逆矩阵 $A$ 令 $G_j(A)=AF_j$。

命题 #h-f578e8491128405a（完全旗的三角换基与交维数）：两可逆矩阵 $A,A'$ 所给的各层 $G_j(A),G_j(A')$ 分别相等，当且仅当存在 $R\in B$ 使 $A'=AR$。对每个 $L\in B$ 及所有 $0\le i,j\le n$，
$$
F_i\cap G_j(LA)=L\bigl(F_i\cap G_j(A)\bigr),
\qquad
\dim(F_i\cap G_j(LA))=\dim(F_i\cap G_j(A)).
$$

证明：可逆上三角矩阵把前 $i$ 个坐标张成的子空间映入自身，有限维和单射性使其像等于自身。反之，保持所有 $F_i$ 的线性自同构把 $e_j$ 映入 $F_j$，所以第 $j$ 列在第 $j$ 行以下为零。将此等价应用于 $R=A^{-1}A'$ 得到第一项。可逆线性映射把子空间的交映为其像的交，且保持维数。再用 $L F_i=F_i$，得到第二项。
