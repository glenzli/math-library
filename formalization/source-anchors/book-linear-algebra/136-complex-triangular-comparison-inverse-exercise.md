# #h-1cdc0dd7f1184485 复上三角矩阵的逆逐项比较

习题 #h-115242ae76d4bbc8：对 $A=\begin{pmatrix}2&1+i\\0&3\end{pmatrix}$，求实际比较矩阵 $C$ 及 $C^{-1}$，直接计算 $A^{-1}$，并判断逆矩阵的逐项比较在哪些位置取等。

解答 #h-a0bc076221e8df84（对应 @h-115242ae76d4bbc8）：$|1+i|=\sqrt2$，故 $C=\begin{pmatrix}2&-\sqrt2\\0&3\end{pmatrix}$。两个实际逆分别为 $C^{-1}=\begin{pmatrix}1/2&\sqrt2/6\\0&1/3\end{pmatrix}$ 与 $A^{-1}=\begin{pmatrix}1/2&-(1+i)/6\\0&1/3\end{pmatrix}$。归一化矩阵 $B$ 只有右上角可能非零，其平方为零，谱半径为零。对 $A^{-1}$ 逐项取模恰得 $C^{-1}$，所以四个位置均取等。
