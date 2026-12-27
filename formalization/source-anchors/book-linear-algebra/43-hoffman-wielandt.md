# #h-536e8f43e3e624be Hoffman–Wielandt 正规矩阵谱匹配

引理 #h-06ce44e0c8c5b589（正规矩阵的特征基重叠与距离）：设复正规矩阵 $A,B$ 同型，$u_i,v_j$ 分别为完整的酉特征基，特征值 $\alpha_i,\beta_j$ 按代数重数列出。重叠矩阵 $P_{ij}=|u_i^*v_j|^2$ 是双随机矩阵，且

$$
\|A-B\|_F^2=\sum_{i,j}P_{ij}|\alpha_i-\beta_j|^2.
$$

定理 #h-06c9597aa42975ab（Hoffman–Wielandt 谱匹配）：对任意同型复正规矩阵 $A,B$，将各自特征多项式的根按代数重数任意枚举为 $\alpha_i,\beta_i$，则存在排列 $\pi$ 使

$$
\sum_i|\alpha_i-\beta_{\pi(i)}|^2\leq\|A-B\|_F^2.
$$

原对象见 `books/linear-algebra/171_hoffman_wielandt_spectral_matching.md` 引理171.1 和定理171.2。
