# #h-7bcd914a80da918b 归一化谱半径与显式正权重

习题 #h-cc2dcee04bd4219f：给定 $A=\begin{pmatrix}2&3\\1&2\end{pmatrix}$，求归一化非对角矩阵 $B$ 的谱半径，构造严格行占优的正权重，并验证 $A$ 可逆。

解答 #h-3440826b26b29e0e（对应 @h-cc2dcee04bd4219f）：$B=\begin{pmatrix}0&3/2\\1/2&0\end{pmatrix}$，特征方程为 $\lambda^2-3/4=0$，故 $\rho(B)=\sqrt3/2<1$，满足正权重存在条件。取 $w=(7/4,1)^{\mathsf T}$，有 $2(7/4)>3$、$2>7/4$，且 $Bw=(3/2,7/8)^{\mathsf T}<w$。严格加权行占优推出 $A$ 可逆，直接计算也有 $\det A=1$。
