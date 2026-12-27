# #h-fd4f31a13c91a513 构造层的外部基数

定理 #h-ab0e1584b44061fa（各层基数）：对每个无限序数 $\alpha$，实际的可构造层满足
$$
|L_\alpha|=|\alpha|.
$$

证明：固定无限基数 $\kappa$。若 $|M|\leq\kappa$，实际公式和有限参数代码到 $\operatorname{Def}(M)$ 有满射；每个参数长度的公式类型可数，长度 $n$ 的参数元组最多有 $\kappa^n$ 个。因此 $|\operatorname{Def}(M)|\leq\kappa$。按序数超限归纳：零层为空；后继取 Def；极限层是先前层的并，其指标集合的外部基数至多为 $\kappa$，并且各项外部基数同样至多为 $\kappa$。故若 $|\alpha|\leq\kappa$，则 $|L_\alpha|\leq\kappa$。令 $\kappa=|\alpha|$；第十七章的真实序数刻度给出 $\alpha\subseteq L_\alpha$，反向基数不等式随之成立。此处在 Lean/Mathlib 的外部经典基础中证明基数等式，不宣称已经机械证明 ZF 中不使用选择公理的原文证明，也不宣称双射属于 $L$。
