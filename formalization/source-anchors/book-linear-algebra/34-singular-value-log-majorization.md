# #h-db8efd119e2ee19f 矩形奇异值前缀乘积与对数优序

定理 #h-4cba0d461da37975（矩形奇异值前缀乘积）：设 $A\in\mathbb C^{m\times n}$、$B\in\mathbb C^{n\times p}$，三个矩阵的奇异值均按非增序排列并在末尾补零。对 $1\leq k\leq \max\{m,n,p\}$ 有

$$
\prod_{i=1}^{k}\sigma_i(AB)\leq
   \left(\prod_{i=1}^{k}\sigma_i(A)\right)\left(\prod_{i=1}^{k}\sigma_i(B)\right).
$$

若 $k>\min(m,n,p)$，左侧的乘积为零。原对象为 `books/linear-algebra/169_singular_value_products_and_log_majorization.md` 定理 169.1。

命题 #h-858ab42547649196（可逆方阵的奇异值对数优序）：设 $A,B$ 为同型可逆方阵，且 $\sigma_i$ 表示非增排列的奇异值。三个奇异值列均严格正，对 $1\leq k\leq n$ 有

$$
\sum_{i=1}^{k}\log \sigma_i(AB)\leq
    \sum_{i=1}^{k}(\log \sigma_i(A)+\log \sigma_i(B)).
$$

在 $k=n$ 时取等，因此左列由右列优序。总乘积满足
$\prod_{i=1}^{n}\sigma_i(T)=\sqrt{\det(T^*T)}=|\det T|$。
原对象为 `books/linear-algebra/169_singular_value_products_and_log_majorization.md` 第 169.3 节。
