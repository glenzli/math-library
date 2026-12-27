# #h-086fc4ee323b782e 配对矩阵纤维中最小秩对的同轨性

教材来源为 Git 修订 `60824fdc9169614e9c27d38686b90b4f7387a47f` 的 `books/invariant-theory/10_general_linear_matrix_pairs_and_closed_orbits.md`，第 31–49 行。本页对应定理 10.3 的最小秩分解同轨分项。[最小秩分解](02-pairing-factorization.md)在复合秩不超过中间空间维数的条件下给出这种代表。闭轨道分类还需证明退化和 Zariski 闭性。

命题 #h-0cfe50f4f574e235（最小秩分解的同轨性）：设 $K$ 为域，$U,V,W$ 为 $K$ 上的向量空间，其中 $V,W$ 有限维。给定线性映射 $A_i:U\to V$、$B_i:V\to W$（$i=1,2$）及 $C:U\to W$，满足 $B_1A_1=B_2A_2=C$ 与 $\dim\operatorname{im} A_i=\dim\operatorname{im} B_i=\dim\operatorname{im} C$。则存在 $K$ 线性同构 $g:V\to V$，满足 $gA_1=A_2$ 与 $B_2g=B_1$。后一式等价于 $B_2=B_1g^{-1}$。

证明：记 $D_i:\operatorname{im}A_i\to\operatorname{im}C$ 为 $B_i$ 的限制。恒等式 $B_iA_i=C$ 保证 $D_i$ 良定义且满射，维数相同使它也是单射。因此 $\operatorname{im}A_i\cap\ker B_i=0$。由秩零化度公式及两像维数相同，$\dim\operatorname{im}A_i+\dim\ker B_i=\dim V$，故 $V=\operatorname{im}A_i\oplus\ker B_i$。

两核同维，选线性同构 $k:\ker B_1\to\ker B_2$。在上述直和上，令 $g$ 的两个分量分别为 $D_2^{-1}D_1$ 和 $k$。两分量均为同构，故 $g$ 为同构。对 $u\in U$，有 $D_2(g A_1u)=D_1(A_1u)=Cu=D_2(A_2u)$，由单射性得 $g A_1u=A_2u$。对任意 $v=a+b$，其中 $a\in\operatorname{im}A_1$、$b\in\ker B_1$，则 $B_2 g(v)=D_1a=B_1v$。这些论证亦适用于 $\operatorname{rank} C=0$。
