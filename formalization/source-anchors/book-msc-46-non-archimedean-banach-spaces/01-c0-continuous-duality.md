# #h-5de8f7fdf41fa68e 非阿基米德零序列空间的连续对偶

定理 #h-560cfb999754bc92（零序列空间的连续对偶）：**定理 2.2（$c_0$ 的对偶）。** 映射

$$
\ell^\infty(K)\longrightarrow c_0(K)^*,\qquad
a\longmapsto F_a,\qquad F_a(x)=\sum_{j=1}^\infty a_jx_j
$$

是线性等距同构。逆映射把 $F$ 送到 $(F(e_j))_{j\geq1}$。

**证明。** 对有界系数列 $a$ 和 $x\in c_0(K)$，有 $|a_jx_j|\leq\|a\|_\infty|x_j|\to0$。由定理 1.3 此级数在 $K$ 中收敛。部分和对 $x$ 线性，取极限保留线性，因为加法和固定标量乘法在绝对值度量下连续。对 $a$ 的线性同样由有限和及取极限得到。有限和估计给 $|F_a(x)|\leq\|a\|_\infty\|x\|_\infty$。另一方面 $F_a(e_j)=a_j$、$\|e_j\|_\infty=1$，故 $\|F_a\|\geq\sup_j|a_j|$，两边取等。

对任意连续线性泛函 $F$，命题 2.1 给 $\|F\|<\infty$，故 $a_j=F(e_j)$ 满足 $|a_j|\leq\|F\|$。由 $P_N x\to x$ 和连续性，

$$
F(x)=\lim_{N\to\infty}F(P_Nx)=\lim_{N\to\infty}\sum_{j=1}^N a_j x_j .
$$

所以 $F=F_a$，并且逐个读 $F(e_j)$ 保证系数列唯一。
