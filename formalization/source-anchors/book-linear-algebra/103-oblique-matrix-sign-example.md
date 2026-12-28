# #h-22c91451ba14a1b4 非正规矩阵的斜谱投影


例 #h-1d6da214acc7f68f（§193.4）。取 $A=\begin{pmatrix}2&1\\0&-1\end{pmatrix}$，则其谱为 $\{2,-1\}$，最小多项式为 $(z-2)(z+1)$。插值多项式 $f(z)=(2z-1)/3$ 在 $2$ 与 $-1$ 分别取 $1$ 与 $-1$，因此
$$
\operatorname{sign}(A)=\frac{2A-I}{3}=\begin{pmatrix}1&2/3\\0&-1\end{pmatrix},\qquad
P_+=\begin{pmatrix}1&1/3\\0&0\end{pmatrix}.
$$
$P_+$ 的像是 $E_+$，核是 $E_-$。它满足 $P_+^2=P_+$，且两处对称的非对角矩阵元分别为 $1/3$ 和 $0$，所以不满足 Hermitian 条件。
