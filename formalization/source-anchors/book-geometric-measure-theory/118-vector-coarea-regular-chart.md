# #h-89d2ca51289ce2e2 向量余面积的逆图与横向倍率

设 $U\subset\mathbb R^d$ 开，$f:U\to\mathbb R^k$ 为 $C^1$，且 $1\le k\le d$。令
$$
J_k f(x)=\sqrt{\det\bigl(Df(x)Df(x)^{\mathsf T}\bigr)}.
\tag{12.1}
$$
根号内是 $k$ 个行梯度的 Gram 行列式。这一定义给的是非负体积倍率，不是带方向的行列式。$k=1$ 时为 $|\nabla f|$；$k=d$ 时为 $|\det Df|$。由 Gram 矩阵的正定性判据，$J_k f>0$ 正好等价于 $Df$ 满秩。记满秩点集为 $R_f$，其余点集为 $C_f$。

引理 #h-8195bb5758fc7fd0（两个局部倍率的比值）：在 $R_f$ 上的一点附近，重排坐标，把 $x$ 写成 $(x',x'')$，其中 $x'\in\mathbb R^{d-k}$，使 $Df=[B,A]$ 的末 $k$ 列 $A$ 可逆。用 $(y,t)=(x',f(x))$ 作新坐标，逆映射为 $\Psi(y,t)=(y,\phi(y,t))$。在任一个这样的局部图里，$t$ 固定的纤维图面积倍率满足
$$
\sqrt{\det\bigl(I_{d-k}+(D_y\phi)^{\mathsf T}D_y\phi\bigr)}
=J_k f(\Psi(y,t))\,|\det D\Psi(y,t)|.
\tag{12.2}
$$

**证明。** 新坐标的微分是分块下三角矩阵，块对角线为恒等与 $A$，逆函数定理适用，且 $|\det D\Psi|=|\det A|^{-1}$。在 $f(y,\phi(y,t))=t$ 中固定 $t$ 求导，得 $D_y\phi=-A^{-1} B$。记 $C=A^{-1}B$。矩形矩阵的恒等式 $\det(I+C^{\mathsf T}C)=\det(I+CC^{\mathsf T})$ 可对
$$
\begin{pmatrix} I & -C^{\mathsf T}\\ C & I\end{pmatrix}
$$
分别按两个对角块消元得到，而
$$
Df\,Df^{\mathsf T}=BB^{\mathsf T}+AA^{\mathsf T}
=A(I+CC^{\mathsf T})A^{\mathsf T}.
$$
将它取行列式再开方，得到式 (12.2)。当 $d=k$，纤维图在这个坐标邻域内至多一个点，面积倍率按空行列式为 $1$ 理解。
