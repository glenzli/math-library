# #h-7e887f8101b6b403 Faddeev 递推的伴随矩阵展开

定理 #h-7dee655d184bd05d（余子式伴随矩阵的 Faddeev 展开）：设 $A\in\mathbb C^{n\times n}$，$n\ge1$，$M_k$ 是从 $M_0=I$ 按 Faddeev–LeVerrier 递推得到的矩阵。对所有 $z\in\mathbb C$，
$$
\operatorname{adj}(zI-A)=\sum_{k=0}^{n-1} z^{n-1-k} M_k.
$$
这里 $\operatorname{adj}$ 是余子式伴随矩阵。

证明：先在 $\mathbb C[X]$ 中把右端记为矩阵多项式 $R(X)$。由递推关系与 $M_n=0$，逐项消去得到 $(XI-A)R(X)=p_A(X)I$。标准余子式恒等式也给出 $(XI-A)\operatorname{adj}(XI-A)=p_A(X)I$。左乘 $\operatorname{adj}(XI-A)$ 后，两端各成 $p_A(X)$ 乘以一个矩阵多项式。$p_A$ 首一，且 $\mathbb C[X]$ 是整环，遂可逐元素消去 $p_A(X)$。在所得多项式恒等式中代入任意 $z$，并用取值与余子式伴随矩阵相容，即得原式，亦适用于 $p_A(z)=0$。$\square$

教材来源为 `60824fdc9169614e9c27d38686b90b4f7387a47f` 中 `books/linear-algebra/200_faddeev_leverrier_and_adjugate_projections.md` 的第 43–59 行。第 15–29 行给出递推和末步终止，第 39–41 行定义余子式伴随矩阵。
