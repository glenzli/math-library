# #h-7586e7ee3bb2ffc7 von Neumann 迹不等式的严格谱取等

命题 #h-97f0ff3475c1abdf（von Neumann 迹不等式的严格谱取等）：设 $A,B\in\mathbb C^{m\times n}$，$m,n\geq1$，$r=\min(m,n)$，两矩阵的有序奇异值分别满足 $a_1>\cdots>a_r>0$ 和 $b_1>\cdots>b_r>0$。固定实际奇异值分解 $A=\sum_i a_i u_i v_i^*$，其中左右向量族分别正交归一。则

$$
\left|\operatorname{tr}(A^*B)\right|=\sum_{i=1}^{r}a_i b_i
\quad\Longleftrightarrow\quad
\exists\zeta\in\mathbb C,\quad |\zeta|=1\;\text{且}\;B=\zeta\sum_{i=1}^{r}b_i u_i v_i^*.
$$

原对象见 `books/linear-algebra/167_von_neumann_trace_inequality.md` 命题 167.3。
