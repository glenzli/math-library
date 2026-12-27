# #h-a0ba7f2a56d5ff34 线性关系的商同构与对偶复合


本页登记《线性代数》中已审的两个线性关系对象。原章版本、行号与内容指纹见配套索引。

定理 #h-a0b490cb42d732e2（线性关系的商同构）：设 $R\subseteq X\oplus Y$ 为域上有限维向量空间的线性关系。记 $D_R,I_R$ 为两个坐标投影的像，并令 $K_R=\{x:(x,0)\in R\}$、$M_R=\{y:(0,y)\in R\}$。存在自然线性同构 $\phi_R:D_R/K_R\to I_R/M_R$，使得当 $(x,y)\in R$ 时 $\phi_R([x])=[y]$。原关系等于满足这一商类等式的全部 $(x,y)\in D_R\oplus I_R$。

证明：将 $R$ 看成 $D_R\oplus I_R$ 的子模，两坐标投影都是满射。它在两条坐标轴上的部分分别是 $K_R$ 和 $M_R$。子模的 Goursat 引理给出这两个商的线性同构。在商的直和中，原关系的像是同构的图像；原关系是该图像经商映射的原像，因为原关系已经包含两个坐标轴上的这两个子模。

定理 #h-438e60191ca307b6（代数对偶反序）：设 $R\subseteq X\oplus Y$、$S\subseteq Y\oplus Z$ 为同一域上的有限维线性关系。复合 $S\circ R$ 由存在 $y$ 使 $(x,y)\in R$ 且 $(y,z)\in S$ 的首尾对 $(x,z)$ 组成。用代数对偶定义 $R^\vee\subseteq Y^*\oplus X^*$，其中 $(\eta,\xi)\in R^\vee$ 当且仅当对每个 $(x,y)\in R$ 都有 $\xi(x)=\eta(y)$。则
$$
(S\circ R)^\vee=R^\vee\circ S^\vee.
$$

证明：右侧的中间泛函把 $\xi(x)$ 与 $\zeta(z)$ 联系起来，因此右侧包含于左侧。反过来，取 $(\zeta,\xi)\in(S\circ R)^\vee$。在 $R\oplus S$ 上设
$$
F((x,y),(y',z))=y-y',\qquad \ell((x,y),(y',z))=\xi(x)-\zeta(z).
$$
匹配的两对给出 $S\circ R$ 中的首尾对，所以 $\ell$ 在 $\ker F$ 上为零。对线性映射 $F$，对偶映射的像等于 $\ker F$ 的湮灭子，因此存在 $\eta\in Y^*$ 使 $\ell=\eta\circ F$。分别令 $S$ 和 $R$ 的分量为零，得到 $\xi(x)=\eta(y)$ 及 $\eta(y')=\zeta(z)$。这给出右侧的中间泛函。
