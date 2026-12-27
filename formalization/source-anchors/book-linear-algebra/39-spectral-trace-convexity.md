# #h-c1f9bf7b3a094dc6 Hermitian 矩阵的严格凸谱迹

教材来源为《线性代数》修订 `60824fdc9169614e9c27d38686b90b4f7387a47f` 第173章第67–100行。对于谱落在实区间 $I$ 中的 Hermitian 矩阵，令 $F_\varphi(A)=\sum_i\varphi(\lambda_i(A))$。

定理 #h-95fbfda0c7d694d7（谱迹的凸性与严格凸性）。若 $\varphi$ 在 $I$ 上凸，则上述 Hermitian 矩阵组成凸域且 $F_\varphi$ 在该域上凸。若 $\varphi$ 严格凸，则 $F_\varphi$ 严格凸。

证明设 $s,t\ge0$、$s+t=1$，并取 $C=sA+tB$。由 Hermitian 迹变分，在每个前缀长度上取达到 $C$ 最大值的同一标架，得到 $\lambda(C)\preceq_{\rm maj}s\lambda(A)+t\lambda(B)$，其中全和相等来自迹的线性性。右侧每项属于 $I$。优序的双随机矩阵表述把 $\lambda(C)$ 的每项写成右侧各项的凸组合，所以 $\lambda(C)$ 的各项也属于 $I$。依次应用 Karamata 不等式和逐项的标量 Jensen 不等式，得到谱迹凸性。

若 $s,t>0$ 且 $A\ne B$，当两个有序谱不同，标量 Jensen 至少有一项严格。当两个有序谱相同，二次谱和满足
$$
\operatorname{tr}(C^2)
=s\operatorname{tr}(A^2)+t\operatorname{tr}(B^2)-st\operatorname{tr}((A-B)^2).
$$
由于 $A-B$ 为非零 Hermitian 矩阵，末项中的 $\operatorname{tr}((A-B)^2)$ 是严格正的平方范数和。因此 $C$ 的谱与共同的原谱不是同一多重集。Karamata 的严格情形给出严格不等式。
