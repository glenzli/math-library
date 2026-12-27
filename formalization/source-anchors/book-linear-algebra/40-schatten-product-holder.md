# #h-a4646124179ff59c 矩形矩阵乘积的 Schatten Hölder 不等式

引理 #h-68728416cc994f67（弱优序的正部和与指数和）：设 $u,v$ 为同长度的非增实数列，且每个前缀和满足 $\sum_{i\leq k}u_i\leq\sum_{i\leq k}v_i$。则对任意 $t\in\mathbb R$ 及 $p>0$，

$$
\sum_i(u_i-t)_+\leq\sum_i(v_i-t)_+,\qquad \sum_i e^{p u_i}\leq\sum_i e^{p v_i}.
$$

命题 #h-6bf28328be8fa49a（含零值的前缀乘积与幂和）：设 $a,b$ 为同长度的非负非增数列，且每个前缀乘积满足 $\prod_{i\leq k}a_i\leq\prod_{i\leq k}b_i$。则对 $p>0$，$\sum_i a_i^p\leq\sum_i b_i^p$。应用于按维数补零的矩形矩阵奇异值，有

$$
\sum_i\sigma_i(AB)^p\leq\sum_i\sigma_i(A)^p\sigma_i(B)^p.
$$

定理 #h-32e827a79519b3a4（有限维 Schatten Hölder）：若 $A,B$ 为可复合矩形矩阵且 $p,q,s\in(0,\infty]$ 满足 $1/p=1/q+1/s$，则

$$
\|AB\|_{S_p}\leq\|A\|_{S_q}\|B\|_{S_s}.
$$

有限正指数取实际奇异值幂和的正根，允许小于 $1$；$S_\infty$ 为欧氏算子范数。一个因子指数为 $\infty$ 时结果指数等于另一因子指数，各为 $\infty$ 时由算子范数的次乘性得到。

原对象见 `books/linear-algebra/170_matrix_product_holder_inequalities.md` 引理170.1、命题170.2、定理170.3。
