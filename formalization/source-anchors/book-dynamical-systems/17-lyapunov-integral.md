# #h-c47037cd0454ffab 谱衰减与 Lyapunov 积分

命题 #h-3444cbd6844f0e7e（引理5.5）：任意非零维实矩阵 A 的实际复化的所有特征值实部严格为负，则存在 M≥1 和 a>0，使得所有 t≥0 的实际欧氏算子范数满足 $\|\exp(tA)\|\le M\exp(-at)$，不要求对角化。

命题 #h-8cb069dfd68fd633（命题5.7）：在同一谱假设下，真矩阵积分 $P=\int_0^\infty \exp(tA)^{\mathsf T}\exp(tA)\,dt$ 绝对可积、实对称正定且 $A^{\mathsf T}P+PA=-I$；其真实 Euclidean 二次型等于未来轨道距离平方积分，并存在 $0<m\le L$ 使 $\|P\|\le L$ 及 $m\|x\|^2\le x^{\mathsf T}Px\le L\|x\|^2$。
