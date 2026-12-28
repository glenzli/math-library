# #h-88317d783f38a5ed 二阶 Jordan 块的矩阵幂和几何级数

教材来源为《线性代数》练习 44.4 与对应解答。

习题 #h-b0aa77c578faad9c（练习 44.4）。取 $A=\begin{pmatrix}1/2&1\\0&1/2\end{pmatrix}$。从 $A=(1/2)I+N$ 与 $N^2=0$ 求矩阵幂和级数 $\sum_{k\ge0} A^k$，再和 $(I-A)^{-1}$ 直接比较。

解答 #h-afc911cce244e809（对应 @h-b0aa77c578faad9c）。令 $N=\begin{pmatrix}0&1\\0&0\end{pmatrix}$，则 $N^2=0$，且 $N$ 与 $(1/2)I$ 交换。零次幂为 $I$，对 $k\ge1$ 有
$$
A^k=2^{-k}I+k\,2^{-(k-1)}N.
$$
标量系数的级数收敛，$\sum_{k\ge0}2^{-k}=2$，而令 $j=k-1$ 得 $\sum_{k\ge1} k2^{-(k-1)}=\sum_{j\ge0}(j+1)2^{-j}=4$。因此实际矩阵级数为
$$
\sum_{k\ge0} A^k=2I+4N=\begin{pmatrix}2&4\\0&2\end{pmatrix}.
$$
对 $I-A=(1/2)I-N$，将它与 $2I+4N$ 按任一顺序相乘，都得到 $I-4N^2=I$。故级数和就是实际逆矩阵 $(I-A)^{-1}$。
