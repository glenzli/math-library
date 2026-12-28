# #h-3b1a2f23511a6d1c 有限 Neumann 级数构造正权重

习题 #h-acdf500cca264e99：对 $B=\begin{pmatrix}0&2&0\\0&0&3\\0&0&0\end{pmatrix}$，用有限几何级数构造 $w=(I-B)^{-1}\mathbf1$，验证 $w>0$ 与 $Bw<w$。

解答 #h-fea6d103cf740422（对应 @h-acdf500cca264e99）：$B^2$ 只有第一行第三列为 $6$，且 $B^3=0$。因此 $(I-B)^{-1}=I+B+B^2=\begin{pmatrix}1&2&6\\0&1&3\\0&0&1\end{pmatrix}$。其与全 $1$ 向量的乘积是 $w=(9,4,1)^{\mathsf T}$。直接乘得 $Bw=(8,3,0)^{\mathsf T}=w-\mathbf1$，每个坐标都严格小于 $w$ 的相应坐标。
