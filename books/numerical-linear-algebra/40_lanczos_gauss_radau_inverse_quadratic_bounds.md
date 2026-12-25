# 第四十章　没有解完整的线性系统，怎样把逆矩阵读数夹住

很多应用只关心一个载荷在求解后做了多少功，也就是 $b^\mathsf T A^{-1}b$，并不需要完整的 $A^{-1}b$。Lanczos 用少量矩阵向量乘能给出一个小矩阵的逆读数，它由 Galerkin 原理给下界。但如果没有上界，读数看起来不变也不能证明它已够准。本章在 Lanczos 三对角块末端加一个已知的谱下端点，用尾块的 Schur 补说明这一步为何构成真正的上界，而不只是一次近似。

## 40.1　把看不见的尾块保留成一个数

设 $A$ 实对称正定，$b\ne0$。以 $v_1=b/\|b\|$ 开始精确算术的 Lanczos，得到三对角前块 $T_k$ 与尚未终止的下一次系数 $\beta_k>0$。若在第 $r$ 步自然终止，$T_r$ 就是 $A$ 在 $b$ 生成的不变子空间上的表示，这个子空间包含 $A^{-1}b$。因此
$$
                   b^\mathsf T A^{-1}b=\|b\|^2 e_1^\mathsf T T_r^{-1}e_1 .
$$
若当前 $k<r$，写 $T_r$ 的可见前块和未知尾块为
$$
 T_r=\begin{pmatrix}T_k&\beta_k e_k f_1^\mathsf T\\
                    \beta_k f_1 e_k^\mathsf T &D\end{pmatrix}.
$$
这里 $e_k$ 是前块末坐标，$f_1$ 是尾块首坐标。消去尾坐标后，前块的有效矩阵为
$$
       T_k-\beta_k^2(f_1^\mathsf T D^{-1}f_1)e_ke_k^\mathsf T .
\tag{40.1}
$$
尾块的影响恰是一笔非负的标量修正。若直接忽略它，前块作为正定矩阵只会变大，而它的逆会变小。

## 40.2　用一个已验证的谱下限控制尾块

取严格的谱下界 $0<a<\lambda_{\min}(A)$，定义
$$
 d_a=a+\beta_k^2 e_k^\mathsf T(T_k-aI)^{-1}e_k,\qquad
 J_k^{(a)}=\begin{pmatrix}T_k&\beta_k e_k\\
                           \beta_k e_k^\mathsf T &d_a\end{pmatrix}.
\tag{40.2}
$$
这补出一个 $(k+1)$ 阶三对角矩阵，而不需要继续求未知的尾块。$J_k^{(a)}-aI$ 的前块正定、标量 Schur 补为零，所以它半正定并恰有一个零特征值。换言之，$J_k^{(a)}$ 的一个节点固定为 $a$。

**定理 40.1（逆二次型的双边包围）。** 在上述假设下，
$$
 \|b\|^2 e_1^\mathsf T T_k^{-1}e_1
 \le b^\mathsf T A^{-1}b
 \le \|b\|^2 e_1^\mathsf T(J_k^{(a)})^{-1}e_1 .
\tag{40.3}
$$
若 Lanczos 已在第 $k$ 步终止，则左式就是精确值，无需补末坐标。

**证明。** 对 $T_r-aI$ 的前块做 Schur 补，得到 $D-aI-\beta_k^2 u f_1f_1^\mathsf T\ge0$，其中 $u=e_k^\mathsf T(T_k-aI)^{-1}e_k$。所以 $D\ge aI+\beta_k^2u f_1f_1^\mathsf T$，按照正定矩阵的逆序关系，
$$
                f_1^\mathsf T D^{-1}f_1\le d_a^{-1}.
$$
另一方面该标量为正。故 (40.1) 的前块有效矩阵夹在 $T_k-\beta_k^2 d_a^{-1}e_ke_k^\mathsf T$ 与 $T_k$ 之间。两端都正定：左端是 $J_k^{(a)}$ 的 Schur 补，右端为压缩 $A$。再次按逆序关系，比较三个逆的首坐标读数即得结论。若已经终止，$A^{-1}b$ 在已生成的子空间上，第一式直接精确。$\square$

左侧常称为 Gauss 读数，右侧为固定左节点的 Gauss–Radau 读数。命名也可从矩精确度看出：三对角矩阵的 $m$ 阶首坐标矩由长 $m$ 的闭合近邻路径组成。从第一个坐标访问新增的最后坐标并返回，至少需要 $2k$ 步；要利用改变了的最后对角元则还需一步，要访问原矩阵更远的坐标则至少 $2k+2$ 步。因此补末块的读数在次数至多 $2k$ 的多项式上与原谱矩吻合，比只用 $T_k$ 多读出一阶。

## 习题

<div data-mb-exercise="ch40-ex01">

**40.1　两阶例子手算三份读数。** 取 $A=\begin{pmatrix}2&1\\1&2\end{pmatrix}$、$b=(1,0)^\mathsf T$、$k=1$、$a=1/2$。算出 $T_1,J_1^{(a)}$，以及 (40.3) 的三项。

</div>

<div data-mb-exercise="ch40-ex02">

**40.2　谱下限很保守时，上界会怎样？** 在上一例令 $a\downarrow0$，用 $d_a$ 和二阶逆公式证明上界趋向无穷大，说明严格正的下界有什么实际作用。

</div>

<div data-mb-exercise="ch40-ex03">

**40.3　从 Galerkin 残差再做一份上界。** 若 $x_k$ 是在第 $k$ 个 Krylov 空间上求 $Ax=b$ 的 Galerkin 解，令 $r_k=b-Ax_k$。证明
$$
 b^\mathsf T A^{-1}b-b^\mathsf T x_k=r_k^\mathsf T A^{-1}r_k
                  \le \|r_k\|^2/a.
$$

</div>

<div data-mb-exercise="ch40-ex04">

**40.4　没看见的谱不一定需要计算。** 若 $b$ 本身是 $A$ 的特征向量，说明哪一步终止，写出真实读数，并解释为什么其它特征值不出现在这个问题的答案里。

</div>

<div data-mb-exercise="ch40-ex05">

**40.5　给更紧的谱下限会坏事吗？** 对同一个 $k$ 和同一个 $T_k,\beta_k$，若把严格下界 $a$ 换成较大的严格下界 $\tilde a$，比较补末对角元与 (40.3) 上界的大小。

</div>

[查看本章题解](SOLUTIONS.md#第四十章)
