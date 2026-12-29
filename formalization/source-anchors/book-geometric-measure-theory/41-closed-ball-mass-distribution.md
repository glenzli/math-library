# #h-a58f3a944ca96d2e 闭球增长和 Hausdorff 测度

命题 #h-49e9f46179ba2e1a（球上的质量分布界）：设 $E$ 是 Borel 集，有限非零 Borel 测度 $\mu$ 集中在 $E$ 上。若有有限的 $A>0$ 使
$$
\mu(\overline B(x,r))\le Ar^s\qquad(x\in\mathbb R^d,\ r>0),
\tag{6.1}
$$
则 $\mathcal H_\infty^s(E)\ge\mu(E)/A$，从而 $\mathcal H^s(E)>0$ 且 $\dim_H E\ge s$。

**证明。** 令 $r\downarrow0$ 得每个单点质量为零。给定覆盖中的非空有界 $U$，在 $U$ 中任选 $x$，则 $U\subseteq\overline B(x,\operatorname{diam}U)$，包括单点的情形。把各盖片换成这样的闭球，只以球的**半径**代入式（6.1），便得到 $\mu(E)\le A\sum_i(\operatorname{diam}U_i)^s$。这也绕开了原盖片可能不可测的问题。有无界盖片时费用已经无限，结论不受影响。取下确界即得内容界。维数结论由第一章的尺度比较：若某个 $t<s$ 的 Hausdorff 测度为零，则 $s$ 次测度也为零。
