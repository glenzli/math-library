# #h-19a95f189e8f0120 有限维伴随封闭代数的双交换子

教材来源为 Git 修订 `60824fdc9169614e9c27d38686b90b4f7387a47f` 的 `books/invariant-theory/11_tensor_commutants_and_gl_pairing_invariants.md` 第 9–15 行。

引理 #h-a1402abcb7b78a78（有限维双交换子）：设 $T$ 是有限维复内积空间，$\mathcal A\subseteq\operatorname{End}_{\mathbb C}(T)$ 是含幺、对取伴随封闭的复子代数。将 $\mathcal A'$ 定义为与 $\mathcal A$ 中每个算子交换的线性自同态所成集合，则 $\mathcal A''=\mathcal A$。

证明：由交换关系的对称性，$\mathcal A\subseteq\mathcal A''$。反过来，取 $R\in\mathcal A''$ 和 $T$ 的一组基 $(e_i)_{i=1}^m$。在带正交直和内积的 $T^{\oplus m}$ 中，令 $L$ 为线性映射 $\mathcal A\to T^{\oplus m}$、$a\mapsto (ae_i)_i$ 的像。

对 $a\in\mathcal A$，对角算子 $a^{\oplus m}$ 保持 $L$，因为 $\mathcal A$ 对乘法封闭。这个对角算子的伴随是 $(a^*)^{\oplus m}$，也保持 $L$，故 $a^{\oplus m}$ 保持 $L^\perp$。于是 $a^{\oplus m}$ 与到 $L$ 的正交投影 $Q$ 交换。取 $Q$ 的第 $i,j$ 个分块，得到 $aQ_{ij}=Q_{ij}a$，所以 $Q_{ij}\in\mathcal A'$。

因为 $R\in\mathcal A''$，$R$ 与所有 $Q_{ij}$ 交换，故 $R^{\oplus m}$ 与 $Q$ 交换并保持 $L$。单位元将基元组 $(e_i)_i$ 送入 $L$，因此 $(Re_i)_i$ 也是 $L$ 中的点。取其原像 $a\in\mathcal A$，便有 $Re_i=ae_i$ 对每个基向量成立，从而 $R=a\in\mathcal A$。
