# #h-88571b0247fa3d2f 有限矩阵族的算子 Jensen 不等式

推论 #h-66a7d7a7c729ed58（不同维数矩阵的平方与逆 Jensen 不等式）。设 $J$ 为有限指标集，各 $A_j$ 是复 Hermitian 矩阵，且 $V_j:\mathbb C^k\to\mathbb C^{n_j}$ 满足 $\sum_{j\in J}V_j^*V_j=I_k$。则

$$
\left(\sum_j V_j^*A_j V_j\right)^2\preceq\sum_j V_j^*A_j^2 V_j.
$$

若各 $A_j$ 正定，则

$$
\left(\sum_j V_j^*A_j V_j\right)^{-1}\preceq\sum_j V_j^*A_j^{-1} V_j.
$$

定理 #h-95e56a10c982c2c8（正定矩阵逆的二点算子凸性）。设 $A,B$ 为同阶复正定矩阵，$0\le t\le1$。则

$$
(tA+(1-t)B)^{-1}\preceq tA^{-1}+(1-t)B^{-1}.
$$

若 $0<t<1$，取等恰当且仅当 $A=B$。

原对象见 `books/linear-algebra/175_operator_convexity_inverse_and_square.md` 推论175.4与其后式 (175.7) 的二点结论。
