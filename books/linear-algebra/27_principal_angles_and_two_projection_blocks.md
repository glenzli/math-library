# 第二十七章　两组子空间的夹角，要分几条方向来量

子空间主角由其标准正交基矩阵的交叉乘积的奇异值定义。本章建立主角的变分刻画，证明两个正交投影的同时正交分块表示，并导出投影差的算子范数及 Frobenius 范数公式。

## 27.1 主角由哪些投影最不伤长度决定

设 $U,V$ 是有限维实内积空间 $H$ 的子空间，$1\le k=\dim U\le\ell=\dim V$，正交投影记作 $P_U,P_V$。选取标准正交基矩阵 $Q_U,Q_V$，即以各自标准正交基向量为列的矩阵。记 $Q_U^{\mathsf T}Q_V$ 的 $k$ 个奇异值为 $1\ge c_1\ge\cdots\ge c_k\ge0$，令
$$
\theta_i=\arccos c_i .
$$
称为主角，随 $i$ 非降。改变标准正交基只使交叉矩阵左、右乘正交矩阵，所以主角与基的选择无关。上界一由正交投影的非扩张性得到。

**命题 27.1（主方向和变分公式）。** 可选正交基 $u_1,\ldots,u_k$ 与 $v_1,\ldots,v_\ell$，使 $\langle u_i,v_j\rangle=c_i\delta_{ij}$（$\delta_{ij}$ 为 Kronecker 符号）。而且
$$
 c_i^2=\max_{\substack{E\subseteq U\\\dim E=i}}
           \min_{\substack{u\in E\\\|u\|=1}}\|P_Vu\|^2 .
\tag{27.1}
$$

**证明。** 取交叉矩阵奇异值分解所确定的两组标准正交基，即得所述内积关系。由此 $P_Vu_i=c_i v_i$，且 $P_Uv_i=c_i u_i$；当 $j>k$ 时 $P_Uv_j=0$。因此 $P_U P_V P_U$ 在 $U$ 上以 $u_i$ 为特征基，特征值 $c_i^2$。对 $u\in U$，它的二次型就是 $\|P_Vu\|^2$。选择前 $i$ 个 $u_j$ 的张成空间得到最小值为 $c_i^2$ 的候选子空间；任意 $i$ 维空间又必须与 $\operatorname{span}(u_i,\ldots,u_k)$ 具有非零交空间，于是其最小值不可能超过该值。$\square$

第 $i$ 个主角并非任意两条方向所得夹角中的第 $i$ 小值；(27.1) 对每个 $i$ 维子空间考察单位向量投影的最小范数平方，再取其最大值。

## 27.2 同一组坐标里的两个投影

**定理 27.2（双投影的二维块）。** 对每个 $c_i=1$，$u_i=v_i$ 张成公共直线；对每个 $c_i<1$，令 $s_i=\sin\theta_i$，取
$$
w_i=(v_i-c_i u_i)/s_i.
$$
所有这些 $\operatorname{span}(u_i,w_i)$ 的二维块、公共直线、剩余的 $\mathbb R v_j$（$j>k$）及 $(U+V)^\perp$ 正交分解 $H$。在每个二维块的基 $(u_i,w_i)$ 下，
$$
P_U=\begin{pmatrix}1&0\\0&0\end{pmatrix},\qquad
P_V=\begin{pmatrix}c_i^2&c_i s_i\\c_i s_i&s_i^2\end{pmatrix}.
\tag{27.2}
$$
在公共直线上两个投影都是一；在未配对的 $V$ 直线上分别为零、一；在两子空间之和的正交补上都为零。

**证明。** 当 $c_i=1$，两个单位向量因内积为一而相等。若 $c_i<1$，由上述内积关系得 $w_i\perp U$，不同 $w_i$ 两两正交，各自平方范数 $(1-c_i^2)/s_i^2=1$；$j>k$ 的向量也与此前各块正交。二维块中的 $V$ 方向恰为 $v_i=c_i u_i+s_iw_i$，所以对应的投影矩阵为该单位坐标列的外积。所有 $u_i,v_j$ 均属于所列各块的直和，故补入两子空间之和的正交补即得整个空间。$\square$

$c_i=0$ 时仍有上述二维块：两个投影分别投影到两条互相垂直的直线，而非公共直线。相反，$c_i=1$ 时分母 $s_i$ 为零，应将其表示为公共的一维块。

## 27.3 两个投影相差多远

**推论 27.3（投影间隙）。** 在算子范数和 Frobenius 范数下分别有
$$
\|P_U-P_V\|=
\begin{cases}\max_i\sin\theta_i,&k=\ell,\\1,&k<\ell,\end{cases}
\qquad
\|P_U-P_V\|_{\mathrm F}^2=(\ell-k)+2\sum_i\sin^2\theta_i .
\tag{27.3}
$$

**证明。** 在 (27.2) 的块中，投影差为 $\begin{pmatrix}s_i^2&-c_i s_i\\-c_i s_i&-s_i^2\end{pmatrix}$。平方为 $s_i^2 I$，迹为零，故特征值是 $s_i,-s_i$。每个未配对的 $V$ 直线再添一个 $-1$，其余块为零。最大特征值绝对值即为算子范数；特征值的平方和即为 Frobenius 范数的平方。$\square$

因此即使较小的子空间完全包含于较大的子空间，两者的投影在一个额外方向上也能相差一。主角与子空间维数差均是确定投影差范数所需的数据。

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

**练习 27.5。** 设 $H=E\oplus F$ 为有限维实内积空间的正交直和，$U=E\oplus0$，$V$ 为线性映射 $T:E\to F$ 的图。证明这些主角的正切组成 $T$ 的奇异值集合（在 $\dim E$ 个方向中补足零），再求 $\|P_U-P_V\|$。

</div>

[查看本章题解](SOLUTIONS.md#第二十七章)
