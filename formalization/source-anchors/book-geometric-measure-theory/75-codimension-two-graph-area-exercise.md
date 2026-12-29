# #h-b2b0c6941e7a4899 余维二图的面积

习题 #h-060fe7ddb05b4329（余维二的图不能照抄标量公式）：取 $u(s,t)=(s+t,\,2s-t)$，参数为单位正方形。计算它在 $\mathbb R^4$ 中的图的 $\mathscr H^2$。与把 $1+\operatorname{tr}(Du^{\mathsf T}Du)$ 开方当成倍率所得的数比较，指出漏掉了哪一项。

解答 #h-30959f94e754638c（对应 @h-060fe7ddb05b4329）：导数及其 Gram 矩阵为
$$
Du=\begin{pmatrix}1&1\\2&-1\end{pmatrix},
\qquad
Du^{\mathsf T}Du=\begin{pmatrix}5&-1\\-1&2\end{pmatrix}.
$$
图参数的 Gram 矩阵还需加单位阵，所得 $\begin{pmatrix}6&-1\\-1&3\end{pmatrix}$ 的行列式为 $17$，故单位正方形上的图面积为 $\sqrt{17}$。只取 $1+\operatorname{tr}(Du^{\mathsf T}Du)$ 会得到 $\sqrt 8$；漏掉的是 $\det(Du^{\mathsf T}Du)=9$，因为二阶矩阵满足 $\det(I+M)=1+\operatorname{tr}M+\det M$。标量图时 $Du^{\mathsf T}Du$ 秩至多一，正好没有这一项；这里有两个独立斜率方向，不能照搬。
