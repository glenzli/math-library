# #h-bcd3e2967d62f180 Hermitian 矩阵透视的联合凸性与联合凹性

定理 #h-3babb4a6641c4d05（矩阵透视的联合凸性与联合凹性）。设 $I\subseteq\mathbb R$ 为区间。对 Hermitian $A$ 和正定 $B$，令 $C=B^{-1/2}AB^{-1/2}$。当 $C$ 的谱包含于 $I$ 时，透视为 $\mathcal P_f(A,B)=B^{1/2} f(C) B^{1/2}$，其中 $f(C)$ 由连续函数演算给出。

对于任意两对合法输入和 $0\le t\le1$，原矩阵的凸组合仍是合法输入。若对任意有限维等距压缩，$f(V^*TV)\preceq V^*f(T)V$，则

$$
\mathcal P_f(tA_1+(1-t)A_2,\ tB_1+(1-t)B_2)
\preceq t\mathcal P_f(A_1,B_1)+(1-t)\mathcal P_f(A_2,B_2).
$$

若压缩 Jensen 不等式反向，则透视不等式也反向。原对象见 `books/linear-algebra/177_matrix_perspectives_and_joint_convexity.md` 定理177.1。
