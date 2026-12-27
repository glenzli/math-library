# #h-10c8fce20b83e241 非阿基米德零序列空间的坐标截断

定理 #h-bc0e3f83e81da1cf（零序列空间的坐标截断）：**定理 1.5（完备性与坐标展开）。** $\ell^\infty(K)$ 和 $c_0(K)$ 是非阿基米德 Banach 空间，且 $c_{00}(K)$ 在 $c_0(K)$ 中稠密。对任意 $x\in c_0(K)$，坐标截断 $P_Nx=\sum_{n=1}^N x_ne_n$ 满足

$$
\|x-P_Nx\|_\infty=\sup_{n>N}|x_n|\longrightarrow0 .
$$

这里 $P_0=0$。

**证明。** 给 $\ell^\infty(K)$ 中的 Cauchy 列 $(x^{(m)})$，每个坐标是 $K$ 中的 Cauchy 列，记其极限为 $x_n$。取任意 $\varepsilon>0$，存在 $m_0$ 使得对 $m,q\geq m_0$，每个坐标差都小于 $\varepsilon/2$。固定 $m,n$ 并令 $q\to\infty$，有 $|x^{(m)}_n-x_n|\leq\varepsilon/2$，因此 $x$ 有界，且对 $m\geq m_0$ 有 $\|x^{(m)}-x\|_\infty\leq\varepsilon/2$。若各 $x^{(m)}$ 属于 $c_0(K)$，固定一个这样的 $m$，充分大的 $n$ 还满足 $|x^{(m)}_n|<\varepsilon/2$，于是 $|x_n|\leq\varepsilon/2$。所以 $x\in c_0(K)$，完备性成立。截断误差逐坐标计算恰为所给尾部上确界，趋于零便给出稠密性和展开。
