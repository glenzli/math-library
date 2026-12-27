# #h-4fee7ef12a59ddc4 经指定中间空间的最小秩分解

教材来源为 Git 修订 `60824fdc9169614e9c27d38686b90b4f7387a47f` 的 `books/invariant-theory/10_general_linear_matrix_pairs_and_closed_orbits.md`，第 13–15 行。本页对应命题 10.1，并给出定理 10.3 中最小秩代表的存在性。

命题 #h-683bb9a939479a05（复合映射的像）：设 $U,V,W$ 是有限维复向量空间。线性映射 $C:U\to W$ 可写成 $B\circ A$，其中 $A:U\to V$、$B:V\to W$，当且仅当 $\operatorname{rank}C\le\dim V$。当这个条件成立时，可以使 $\operatorname{rank}A=\operatorname{rank}B=\operatorname{rank}C$。

**证明。** 若 $C=B\circ A$，则 $\operatorname{rank}C\le\operatorname{rank}B\le\dim V$。反之，令 $R=\operatorname{im}C$。由维数不等式，存在单射 $e:R\to V$，并可在 $e(R)$ 的补空间取零，将 $e^{-1}$ 延拓成 $p:V\to R$。记 $C_R:U\to R$ 为将 $C$ 的陪域取为其像所得的映射，记 $i:R\to W$ 为包含映射。取 $A=e\circ C_R$、$B=i\circ p$，则 $B\circ A=i\circ C_R=C$。由于 $C_R$、$p$ 都满射，两个因子的像分别为 $e(R)$ 与 $R$，秩均为 $\dim R$。$\square$
