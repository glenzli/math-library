# #h-51a240961287dab1 幂迹、根的代数重数与特征系数

命题 #h-99599c26fe22b201（幂迹与含重数的谱）：设 $A\in\mathbb C^{n\times n}$，$n\ge1$。将 $p_A(z)=\det(zI-A)$ 的全部根按代数重数枚举为 $\lambda_1,\ldots,\lambda_n$，并记 $c_k=[z^{n-k}]p_A(z)$。对每个整数 $k\ge1$，有
$$
\operatorname{tr}(A^k)=\sum_{i=1}^n \lambda_i^k.
$$
对 $1\le k\le n$，还有
$$
c_k=(-1)^k\sum_{1\le i_1<\cdots<i_k\le n}\lambda_{i_1}\cdots\lambda_{i_k}.
$$

证明：取 $A$ 的复 Schur 三角化 $A=QTQ^*$。因 $p_A(z)=\prod_i(z-t_{ii})$，三角阵的对角元素按代数重数给出全部根。上三角矩阵相乘时，在每个对角元素的和式中只有同指标项能非零，故 $(T^k)_{ii}=t_{ii}^k$。由迹的循环性，$\operatorname{tr}(A^k)=\operatorname{tr}(T^k)$，得到幂迹公式。展开 $\prod_i(z-\lambda_i)$ 得到系数公式。$\square$

教材来源为 `60824fdc9169614e9c27d38686b90b4f7387a47f` 中 `books/linear-algebra/199_trace_powers_and_newton_identities.md` 的第 14–24 行。第 7–12 行给出矩阵、系数和重数记法。
