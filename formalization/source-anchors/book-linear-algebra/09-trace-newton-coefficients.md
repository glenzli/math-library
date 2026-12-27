# #h-78f81301d9cdc835 由幂迹逐级恢复特征系数

定理 #h-bac92a1f7c2fcb48（由幂迹逐级恢复特征系数）：设 $A\in\mathbb C^{n\times n}$，$n\ge1$，记 $c_k=[z^{n-k}]\det(zI-A)$ 和 $s_j=\operatorname{tr}(A^j)$。有 $c_0=1$，且对 $1\le k\le n$，
$$
k c_k+\sum_{j=1}^k c_{k-j}s_j=0.
$$
因此 $c_k=-\frac1k\sum_{j=1}^k c_{k-j}s_j$，幂迹 $s_1,\ldots,s_n$ 逐项唯一确定 $c_1,\ldots,c_n$。

证明：按代数重数记特征根为 $\lambda_1,\ldots,\lambda_n$，令 $e_a$ 为其 $a$ 阶基本对称和。首一性给出 $c_0=1$，Vieta 公式给出 $c_a=(-1)^a e_a$，幂迹公式给出 $s_j=\sum_i\lambda_i^j$。把一般 Newton 恒等式在这些根处取值，将反对角索引 $(a,j)$ 写成 $a=k-j$、$1\le j\le k$，并吸收 $(-1)^k$ 符号，得到上式。在复数域中 $k\ne0$，因此可以除以 $k$。若另一系数列满足相同初值与递推，则按 $k$ 归纳，右端所有系数下标均小于 $k$，所以两列在 $0,\ldots,n$ 一致。$\square$

教材来源为 `60824fdc9169614e9c27d38686b90b4f7387a47f` 中 `books/linear-algebra/199_trace_powers_and_newton_identities.md` 的第 32–53 行。第 7–12 行给出记法，第 14–24 行给出幂迹和系数的根式表示。
