# #h-6dd3ea9b0323d515 奇异基点的行列式一次系数

教材来源为《线性代数》第200章习题200.4及其配答。固定 Git 修订见同名来源索引，原题标记为 ch200-ex04，原答标记为 ch200-ex04-answer。

习题 #h-bc8ef44f46876130（练习200.4）。令
$$
Q=\begin{pmatrix}1&2\\2&4\end{pmatrix},\qquad H=\begin{pmatrix}2&1\\-1&3\end{pmatrix}.
$$
由式 (200.5) 用余子式伴随矩阵求 $\det(Q+tH)$ 的一次项系数，再直接展开核对。

解答 #h-882da4d5ad45888a（对应 @h-bc8ef44f46876130）。$\det Q=4-4=0$。用二阶余子式得到
$$
\operatorname{adj}(Q)=\begin{pmatrix}4&-2\\-2&1\end{pmatrix},\qquad
\operatorname{adj}(Q)H=\begin{pmatrix}10&-2\\-5&1\end{pmatrix}.
$$
行列式按行多线性展开时，一次项由恰选一行 $H$ 的两项给出。按该行的余子式展开，这两项的系数和正是 $\operatorname{tr}(\operatorname{adj}(Q)H)=10+1=11$，即式 (200.5) 在该二阶方向上的值。

另直接展开原复矩阵的行列式，得到整个多项式
$$
\det(Q+tH)=(1+2t)(4+3t)-(2+t)(2-t)=11t+7t^2.
$$
其常数项为零，一次项系数为 $11$，与余子式计算一致。
