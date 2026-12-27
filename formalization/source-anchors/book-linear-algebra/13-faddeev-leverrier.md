# #h-0410a7f688e2d562 Faddeev–LeVerrier 递推与终止

定理 #h-4ba3c52059394c91（Faddeev–LeVerrier 递推）：设 $A\in\mathbb C^{n\times n}$，$n\ge1$。以 $M_0=I$ 开始，按 $k=1,\ldots,n$ 递推计算
$$
d_k=-\frac{\operatorname{tr}(A M_{k-1})}{k},
\qquad M_k=A M_{k-1}+d_k I.
$$
则每个 $d_k$ 恰为 $p_A(z)=\det(zI-A)$ 的 $z^{n-k}$ 系数，且 $M_n=0$。

证明：记 $c_k=[z^{n-k}]p_A(z)$，$c_0=1$。初值 $M_0=I$ 满足 $M_0=c_0I$。若第 $k-1$ 步的矩阵为 $\sum_{j=0}^{k-1}c_{k-1-j}A^j$，则
$$
\operatorname{tr}(AM_{k-1})=\sum_{j=1}^k c_{k-j}\operatorname{tr}(A^j)=-k c_k,
$$
其中最后一步为 Newton 递推。于是本步实际算得 $d_k=c_k$，矩阵更新给出 $M_k=\sum_{j=0}^k c_{k-j}A^j$。归纳到 $k=n$ 得 $M_n=p_A(A)=0$，最后的等号由 Cayley–Hamilton 定理给出。$\square$

教材来源为 `60824fdc9169614e9c27d38686b90b4f7387a47f` 中 `books/linear-algebra/200_faddeev_leverrier_and_adjugate_projections.md` 的第 15–29 行。第 7–13 行给出初值和部分矩阵多项式。
