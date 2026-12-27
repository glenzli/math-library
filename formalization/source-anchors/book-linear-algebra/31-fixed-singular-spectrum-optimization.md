# #h-81b92cf0c6c9a0fc 固定奇异谱的最优内积与 Frobenius 距离

命题 #h-8f09ffc8032bae0d（固定奇异谱的最优内积与 Frobenius 距离）：设 $A\in\mathbb C^{m\times n}$，$r=\min(m,n)$，$a_i$ 是 $A$ 的非增奇异值。给定非增列 $b_1\geq\cdots\geq b_r\geq0$，让 $B$ 遍历实际奇异值为该列的同型矩阵。则

$$
\max_B\operatorname{Re}\operatorname{tr}(A^*B)=\sum_i a_i b_i,\qquad
\min_B\|A-B\|_F^2=\sum_i(a_i-b_i)^2.
$$

取 $A=\sum_i a_i u_i v_i^*$ 的任一薄奇异值分解，则 $B=\sum_i b_i u_i v_i^*$ 实现两个极值，而且具有指定奇异谱。距离平方满足

$$
\|A-B\|_F^2=\sum_i a_i^2+\sum_i b_i^2-2\operatorname{Re}\operatorname{tr}(A^*B).
$$

若两列严格递减且全正，实部迹取最大值要求统一相位为 $1$。

原对象见 `books/linear-algebra/167_von_neumann_trace_inequality.md` 第 167.4 节。
