# #h-e66dada37818f5e2 最小奇异值乘积与可逆矩阵的逆谱

推论 #h-98e8d522502125d8（最小奇异值乘积的反向界）：设 $A,B\in\mathbb C^{n\times n}$ 可逆，$\sigma_i$ 表示非增排列的实际奇异值。则对每个 $1\leq k\leq n$ 有

$$
\prod_{i=n-k+1}^{n}\sigma_i(AB)\geq
\left(\prod_{i=n-k+1}^{n}\sigma_i(A)\right)
\left(\prod_{i=n-k+1}^{n}\sigma_i(B)\right),
$$

且 $k=n$ 时取等。证明可用实际逆矩阵的有序奇异值满足 $\sigma_i(T^{-1})=1/\sigma_{n+1-i}(T)$，再把最大端乘积界取倒数。特别地 $\sigma_n(AB)\geq\sigma_n(A)\sigma_n(B)$，二范数条件数 $\kappa_2(T)=\sigma_1(T)/\sigma_n(T)$ 满足 $\kappa_2(AB)\leq\kappa_2(A)\kappa_2(B)$。

原对象见 `books/linear-algebra/169_singular_value_products_and_log_majorization.md` 第 169.4 节。
