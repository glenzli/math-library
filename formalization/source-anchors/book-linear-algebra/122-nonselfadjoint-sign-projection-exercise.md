# #h-3df43ed9a1623bf0 非自伴的正谱投影

习题 #h-b4240cf04d2ac995：设 $A=\begin{pmatrix}1&2\\0&-1\end{pmatrix}$。求矩阵符号函数和正谱投影，并判定该投影是否正交。

解答 #h-340322a097cdc76f（对应 @h-b4240cf04d2ac995）：$A$ 的两个特征值是 $1$ 与 $-1$，且 $A^2=I$。多项式 $f(z)=z$ 取所需的两个符号值，故 $\operatorname{sign}(A)=A$。正谱投影 $(I+A)/2=\begin{pmatrix}1&1\\0&0\end{pmatrix}$ 是幂等矩阵，像由 $(1,0)^{\mathsf T}$ 张成，核由 $(1,-1)^{\mathsf T}$ 张成。该投影不自伴，因此不正交；$A$ 是非正规矩阵。
