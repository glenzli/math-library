# 第二十七章　两组子空间的夹角，要分几条方向来量

两条直线之间只有一个锐角，两个平面却可以共享一条方向，同时在另一个方向上明显分开。把两组正交基的两两内积排成矩阵，奇异值会逐个给出这些角度。接着把两个正交投影放进同一组坐标，每个真正不同的角度只需要一个二维块；算距离和分析两步投影都不再需要对整张矩阵反复消元。

## 27.1 主角由哪些投影最不伤长度决定

设 $U,V$ 是有限维实内积空间 $H$ 的子空间，$1\le k=\dim U\le\ell=\dim V$，正交投影记作 $P_U,P_V$。选取正交基框 $Q_U,Q_V$，即以各自正交基作列的矩阵。记 $Q_U^{\mathsf T}Q_V$ 的 $k$ 个奇异值为 $1\ge c_1\ge\cdots\ge c_k\ge0$，令
$$
\theta_i=\arccos c_i .
$$
这叫主角，随 $i$ 非降。换基只在交叉矩阵两侧乘正交矩阵，所以主角与基的选法无关。上界一来自两个正交投影都不放大向量的范数。

**命题 27.1（主方向和变分公式）。** 可选正交基 $u_1,\ldots,u_k$ 与 $v_1,\ldots,v_\ell$，使 $\langle u_i,v_j\rangle=c_i\delta_{ij}$（$\delta_{ij}$ 为 Kronecker 符号）。而且
$$
 c_i^2=\max_{\substack{E\subseteq U\\\dim E=i}}
           \min_{\substack{u\in E\\\|u\|=1}}\|P_Vu\|^2 .
\tag{27.1}
$$

**证明。** 采用交叉矩阵奇异值分解的两组基，便得所述的内积式。由此 $P_Vu_i=c_i v_i$，且 $P_Uv_i=c_i u_i$；当 $j>k$ 时 $P_Uv_j=0$。因此 $P_U P_V P_U$ 在 $U$ 上以 $u_i$ 为特征基，特征值 $c_i^2$。对 $u\in U$，它的二次型就是 $\|P_Vu\|^2$。选择前 $i$ 个 $u_j$ 的张成空间给一个最小值为 $c_i^2$ 的候选；任意 $i$ 维空间又必须与 $\operatorname{span}(u_i,\ldots,u_k)$ 有非零交，于是其最小值不能再大。$\square$

这里的第 $i$ 个角不是任挑两条方向所得的第 $i$ 小锐角；(27.1) 比较的是某个 $i$ 维方向组中最差的投影保长比例。

## 27.2 同一组坐标里的两个投影

**定理 27.2（双投影的二维块）。** 对每个 $c_i=1$，$u_i=v_i$ 给公共直线；对每个 $c_i<1$，令 $s_i=\sin\theta_i$，取
$$
w_i=(v_i-c_i u_i)/s_i.
$$
所有这些 $\operatorname{span}(u_i,w_i)$ 的二维块、公共直线、剩余的 $\mathbb R v_j$（$j>k$）及 $(U+V)^\perp$ 正交分解 $H$。在每个二维块的基 $(u_i,w_i)$ 下，
$$
P_U=\begin{pmatrix}1&0\\0&0\end{pmatrix},\qquad
P_V=\begin{pmatrix}c_i^2&c_i s_i\\c_i s_i&s_i^2\end{pmatrix}.
\tag{27.2}
$$
在公共直线上两个投影都是一；在剩余的 $V$ 直线上分别为零、一；在最后的公共正交补上都为零。

**证明。** 当 $c_i=1$，两个单位向量内积一而相等。若 $c_i<1$，上面的内积式给 $w_i\perp U$，不同 $w_i$ 两两正交，各自平方范数 $(1-c_i^2)/s_i^2=1$；$j>k$ 的向量也与所有这些块正交。二维块中的 $V$ 方向恰为 $v_i=c_i u_i+s_iw_i$，所以对应的投影矩阵为该单位坐标列的外积。所有 $u_i,v_j$ 都已在列出的块中，故只需最后加共同的正交补。$\square$

$c_i=0$ 时这里仍是一个合法的二维块：两个投影分别取两条互相垂直的轴，而不是共同的线。相反，$c_i=1$ 时分母 $s_i$ 为零，此时必须保留为共同的一维块。

## 27.3 两个投影相差多远

**推论 27.3（投影间隙）。** 在算子范数和 Frobenius 范数下分别有
$$
\|P_U-P_V\|=
\begin{cases}\max_i\sin\theta_i,&k=\ell,\\1,&k<\ell,\end{cases}
\qquad
\|P_U-P_V\|_{\mathrm F}^2=(\ell-k)+2\sum_i\sin^2\theta_i .
\tag{27.3}
$$

**证明。** 在 (27.2) 的块中，投影差为 $\begin{pmatrix}s_i^2&-c_i s_i\\-c_i s_i&-s_i^2\end{pmatrix}$。平方为 $s_i^2 I$，迹为零，故特征值是 $s_i,-s_i$。每个未配对的 $V$ 直线再添一个 $-1$，其余块为零。取绝对值最大者得算子范数；取所有特征值的平方和得 Frobenius 范数。$\square$

因此即使较小的子空间完全包含于较大的子空间，两者的投影在一个额外方向上也能相差一。角度表和额外维数必须分开报告。

## 习题

<div data-mb-exercise="ch27-ex01">

**练习 27.1。** 在 $\mathbb R^4$ 取 $U=\operatorname{span}(e_1,e_2)$，$V$ 由 $(3e_1+4e_3)/5,(5e_2+12e_4)/13$ 张成。求主角的余弦以及两种投影差范数。

</div>

<div data-mb-exercise="ch27-ex02">

**练习 27.2。** 取 $U=\mathbb R e_1$，$V=\operatorname{span}((\sqrt3e_1+e_2)/2,e_3)$。求主角，从不同角度解释投影差的算子范数为何不是该主角的正弦。

</div>

<div data-mb-exercise="ch27-ex03">

**练习 27.3。** 用余弦为一、余弦为零的重数及 $\ell-k$，分别表示 $\dim(U\cap V)$、$\dim(U\cap V^\perp)$、$\dim(V\cap U^\perp)$。

</div>

<div data-mb-exercise="ch27-ex04">

**练习 27.4。** 若 $U=\operatorname{span}(e_1,e_2)$，$V=\operatorname{span}(e_1,(3e_2+4e_3)/5)$，在 $\mathbb R^4$ 求 $P_U-P_V$ 的谱，并辨认 $P_UP_V$ 的非零特征值与非零奇异值是否相同。

</div>

<div data-mb-exercise="ch27-ex05">

**练习 27.5。** 设 $H=E\oplus F$，$U=E\oplus0$，$V$ 为线性映射 $T:E\to F$ 的图。证明这些主角的正切组成 $T$ 的奇异值集合（在 $\dim E$ 个方向中补足零），再求 $\|P_U-P_V\|$。

</div>

[查看本章题解](SOLUTIONS.md#第二十七章)
