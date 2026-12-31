# #h-cebb6b92b59d0df6 给定交比恢复第四点

习题 #h-e59fda15a6b97edc（第三章练习 3.2）：**练习 3.2**　取 $A=0$、$B=2$、$C=4$。对于每个 $\lambda\in\mathbb R\setminus\{0,1\}$，求满足 $[A,B;C,D]=\lambda$ 的唯一点 $D$ 的齐次坐标，并说明何时 $D=\infty$。再写出一个可逆矩阵，把 $(0,2,4)$ 依次送到 $(1,\infty,0)$。

解答 #h-5e8874897e69ebd3（对应 @h-e59fda15a6b97edc）：**练习 3.2 题解**

用 $u=(0,1)^{\mathsf T}$、$v=(2,1)^{\mathsf T}$、$w=(4,1)^{\mathsf T}$ 代入命题 3.7 的式 (3.2)，并把两个坐标同时除以 $2$，得到
$$
N_{0,2,4}([x:y])=[2(x-2y):x].
$$
由命题 3.8，所求的 $D=[x:y]$ 恰好满足 $N_{0,2,4}(D)=[\lambda:1]$。所以 $x\ne0$，且 $2(x-2y)=\lambda x$，即 $4y=(2-\lambda)x$。这给出唯一的射影点
$$
D=[4:2-\lambda].
$$
它在 $\lambda=2$ 时是 $\infty$，其余时候的有限读数为 $4/(2-\lambda)$。由于 $\lambda$ 不为 $0,1$，归一化后的点不是 $\infty,0,1$ 中的任何一个，故 $D$ 与 $A,B,C$ 确实相异。

变换 $[s:t]\mapsto[s-t:s]$ 把 $(\infty,0,1)$ 依次送到 $(1,\infty,0)$。把它接在 $N_{0,2,4}$ 之后，得到
$$
[x:y]\longmapsto[x-4y:2x-4y],
\qquad
M=\begin{pmatrix}1&-4\\2&-4\end{pmatrix}.
$$
这个矩阵的行列式为 $4$，因而是所求的一个可逆矩阵。
