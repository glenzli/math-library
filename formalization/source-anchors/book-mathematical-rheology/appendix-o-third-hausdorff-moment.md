# #h-d36a7f745855555c 三阶矩的精确可行区间

习题 #h-3ecec9db2794318f（奇数阶三矩的局部化）。 对 $D=3,m_0=1,m_1=m,m_2=s,m_3=t$，写出 (41.4)；当 $0<m<1$ 时，利用 Schur 补给出 $t$ 的两个界。

解答 #h-08947c5ff567cc24（对应 @h-3ecec9db2794318f）。奇数截断 $D=3$，两块为
$$
 H_1^x=\begin{pmatrix}m&s\\s&t\end{pmatrix},\qquad
 H_1^{1-x}=\begin{pmatrix}1-m&m-s\\m-s&s-t\end{pmatrix}.
$$
因左上角分别 $m>0$、$1-m>0$，Schur 补给 $t\ge s^2/m$ 及 $s-t\ge(m-s)^2/(1-m)$，即 $t\le s-(m-s)^2/(1-m)$。再结合定理41.2，这两个半正定约束是三阶矩可行性的精确证书，而不仅仅是必要条件。
