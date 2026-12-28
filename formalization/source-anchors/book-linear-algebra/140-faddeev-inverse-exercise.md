# #h-785dea4c6834a9ae 由 Faddeev–LeVerrier 递推求二阶矩阵的逆

教材来源为《线性代数》第200章习题200.1及其配答。固定 Git 修订见同名来源索引，原题标记为 ch200-ex01，原答标记为 ch200-ex01-answer。

习题 #h-d4e2122158f644be（练习200.1）。对 $A=\begin{pmatrix}1&2\\3&1\end{pmatrix}$，用递推 (200.2) 计算 $c_1,c_2,M_1,M_2$，再从 $M_1,c_2$ 求出实际逆矩阵并验证。

解答 #h-4fab2ba2d0f136f3（对应 @h-d4e2122158f644be）。由递推 @h-4ba3c52059394c91，$M_0=I$，$c_1=-\operatorname{tr}A=-2$。于是
$$
M_1=A-2I=\begin{pmatrix}-1&2\\3&-1\end{pmatrix},
\qquad AM_1=5I.
$$
因为 $\operatorname{tr}(5I)=10$，二阶递推给出 $c_2=-10/2=-5$ 和 $M_2=5I-5I=0$。特征多项式的常数项是 $c_2=\det A$，所以 $A$ 可逆。由 $AM_1=5I$ 得
$$
A^{-1}=-\frac{M_1}{c_2}=\frac15\begin{pmatrix}-1&2\\3&-1\end{pmatrix}.
$$
矩阵 $M_1=A-2I$ 与 $A$ 交换，因此同一表达式的两个乘积都等于 $I$。
