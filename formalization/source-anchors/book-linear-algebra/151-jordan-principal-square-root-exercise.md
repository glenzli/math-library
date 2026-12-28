# #h-bc19ae405e112961 二阶 Jordan 块的主平方根

习题 #h-4c48fae0e2186afa：对 $A=\begin{pmatrix}4&1\\0&4\end{pmatrix}$，用 Jordan 块的二项式截断公式求主平方根，并直接平方核对。

解答 #h-9c1740ade3808d5a（对应 @h-4c48fae0e2186afa）：写成 $A=4I+N$，其中 $N=\begin{pmatrix}0&1\\0&0\end{pmatrix}$ 且 $N^2=0$。所需截断为 $q_2(z)=1+z/2$；标量主平方根为 $2$，所以 $S=2q_2(N/4)=2I+N/4$，即 $\begin{pmatrix}2&1/4\\0&2\end{pmatrix}$。直接乘得 $S^2=A$，右上元素为 $2(1/4)+(1/4)2=1$。$S$ 的两个特征值均为 $2$，故它满足主平方根的谱条件并且唯一。
