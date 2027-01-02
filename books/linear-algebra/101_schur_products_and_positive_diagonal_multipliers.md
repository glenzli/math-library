# 第一百零一章　Schur 逐项积与正线性乘子

两个半正定矩阵的普通矩阵乘积未必为 Hermitian 矩阵。Schur 积则保持半正定性，其 Gram 表示由原 Gram 向量的张量积给出。本章证明 Schur 乘积定理、秩上界及严格正定条件，并研究由此定义的逐项乘子线性映射的保序性和范数性质。

## 101.1 Schur 积的定义

对两个同尺寸的复矩阵 $A,B\in\mathbb C^{n\times n}$，定义它们的 Schur 积（也称 Hadamard 积、逐项积）为
$$
(A\odot B)_{ij}=A_{ij}B_{ij},\qquad1\le i,j\le n.
$$
逐项积不同于通常的矩阵乘积 $AB$，后者第 $(i,j)$ 项是 $\sum_k A_{ik}B_{kj}$。逐项积关于两个矩阵分别线性，交换且结合；其单位元是全一矩阵 $\mathbf1\mathbf1^\top$，而非单位矩阵 $I_n$。若 $A,B$ 均为 Hermitian，则
$$
(A\odot B)_{ji}=\overline{A_{ij}}\ \overline{B_{ij}}
=\overline{(A\odot B)_{ij}},
$$
所以逐项积仍为 Hermitian。

采用标准 Hermitian 内积，以 $A\succeq0$、$A\succ0$ 分别表示正半定和正定。若 $A\succeq0$，由 Gram 表示（第六十一章），存在有限维向量 $u_1,\ldots,u_n$ 使 $A_{ij}=\langle u_i,u_j\rangle$，且可取其张成空间的维数为 $\operatorname{rank}A$。

## 101.2 Schur 乘积定理

**定理 101.1（Schur 乘积定理）。** 若 $A\succeq0$、$B\succeq0$，则
$$
A\odot B\succeq0,\qquad
\operatorname{rank}(A\odot B)
\le\min(n,\operatorname{rank}A\operatorname{rank}B).
\tag{101.1}
$$

**证明。** 设 $A_{ij}=\langle u_i,u_j\rangle$，$B_{ij}=\langle v_i,v_j\rangle$，其中 $u_i\in\mathbb C^r$、$v_i\in\mathbb C^s$，$r=\operatorname{rank} A$、$s=\operatorname{rank}B$。若 $r=0$ 或 $s=0$，逐项积是零矩阵，结论成立。否则考虑张量积空间 $\mathbb C^r\otimes\mathbb C^s$，其中简单张量内积满足
$$
\langle u_i\otimes v_i,u_j\otimes v_j\rangle
=\langle u_i,u_j\rangle\langle v_i,v_j\rangle
=A_{ij}B_{ij}.
$$
所以 $A\odot B$ 为这组简单张量的 Gram 矩阵，因而正半定。它的秩等于这些向量张成空间的维数，不超过向量个数 $n$，且不超过张量积空间维数 $rs$，从而得到 (101.1)。$\square$

该秩上界可以达到。例如取 $n=rs$，按 $(i,j)$（$1\le i\le r,1\le j\le s$）索引各向量，令 $u_{ij}=e_i,v_{ij}=f_j$，其中两组都是相应空间的标准正交归一基。向量 $u_{ij}\otimes v_{ij}$ 构成张量积的一组正交归一基，所以逐项积是 $I_{rs}$，秩达到 $rs$，原 Gram 矩阵的秩分别为 $r,s$。

## 101.3 Schur 积的严格正定判据

**命题 101.2（Schur 积的严格正定判据）。** 若 $A\succ0$、$B\succeq0$，则 $A\odot B\succ0$ 当且仅当 $B_{ii}>0$ 对每个 $i$ 成立。

**证明。** 若 $A\odot B$ 正定，则其每个对角元 $A_{ii}B_{ii}$ 严格为正。又 $A_{ii}>0$，故 $B_{ii}>0$。反之，若每个 $B_{ii}>0$，则使用定理 101.1 的 Gram 表示，所有 $v_i$ 非零；且 $A$ 正定，故 $u_1,\ldots,u_n$ 线性无关。若有张量关系
$$
\sum_{i=1}^n c_i u_i\otimes v_i=0,
$$
任取固定索引 $j$，由于 $u_i$ 线性无关，对其张成的子空间用基坐标定义线性泛函 $\ell_j$，满足 $\ell_j(u_i)=\delta_{ji}$；若该子空间不是整个向量空间，可补全基并在新增基向量上取零以延拓。对等式作用 $\ell_j\otimes I$，得到 $c_jv_j=0$，由于 $v_j\ne0$，得 $c_j=0$。对每个 $j$ 应用上述论证可知这些简单张量线性无关，故其 Gram 矩阵 $A\odot B$ 正定。$\square$

特别地，两个正定矩阵的逐项积正定，但条件不需要两者都正定。例如
$$
A=\begin{pmatrix}2&1\\1&2\end{pmatrix},\qquad
B=\begin{pmatrix}1&-1\\-1&1\end{pmatrix}
$$
中 $B$ 的秩为一，但两个对角元均严格为正；其逐项积是 $\begin{pmatrix}2&-1\\-1&2\end{pmatrix}$，特征值为 $1,3$，故为正定矩阵。

## 101.4 逐项乘子映射的保序性与范数估计

固定 Hermitian 正半定矩阵 $C$，定义线性算子
$$
\Phi_C:\mathbb C^{n\times n}\to\mathbb C^{n\times n},
\qquad \Phi_C(X)=C\odot X.
$$
由 Schur 乘积定理，该映射保持正半定性。反之，若一个固定矩阵 $C$ 定义的逐项乘子保持正半定性，取正半定的全一矩阵 $X=\mathbf1\mathbf1^\top$，则 $\Phi_C(X)=C$ 必为 Hermitian 正半定矩阵，因此此条件也是必要条件。若 $X,Y$ 为 Hermitian 且 $X\succeq Y$，则
$$
\Phi_C(X)-\Phi_C(Y)=\Phi_C(X-Y)\succeq0.
$$
因此它保持 Loewner 序。

若 $C$ 是相关矩阵（即 $C\succeq0$ 且所有对角元为 $1$），则 $\Phi_C(I)=I$，且对任意 $X$ 都有 $\operatorname{tr}\Phi_C(X)=\operatorname{tr}X$。对于 Hermitian $X$，记 $\|X\|_2$ 为其欧氏诱导算子范数。谱定理说明
$$
-\|X\|_2 I\preceq X\preceq\|X\|_2 I.
$$
由 Loewner 保序性及 $\Phi_C(I)=I$，有
$$
-\|X\|_2 I\preceq\Phi_C(X)\preceq\|X\|_2 I.
$$
由于 $\Phi_C(X)$ 仍为 Hermitian，其所有特征值绝对值不超过 $\|X\|_2$，故
$$
\|\Phi_C(X)\|_2\le\|X\|_2.
\tag{101.2}
$$
上述收缩估计针对 Hermitian 输入的欧氏诱导算子范数，不涉及其他矩阵范数。

## 习题

<div data-mb-exercise="ch101-ex01">

**101.1** 取 $A=\begin{pmatrix}2&1\\1&2\end{pmatrix}$ 和 $B=\begin{pmatrix}1&-1\\-1&1\end{pmatrix}$，计算三者 $A,B,A\odot B$ 的特征值和秩，核对严格正定的 Schur 积判据。

</div>

<div data-mb-exercise="ch101-ex02">

**101.2** 令 $u=(1,2,3)^\top$、$A=uu^\top$，并取 $B$ 为向量 $e_1,e_2,e_1+e_2$ 的 Gram 矩阵。求 $A\odot B$，通过可逆对角变换确定其秩。

</div>

<div data-mb-exercise="ch101-ex03">

**101.3** 用向量组 $(e_1,e_1,e_2,e_2)$ 和 $(e_1,e_2,e_1,e_2)$ 分别构造两个实 Gram 矩阵，计算它们的秩和 Schur 积，说明秩乘积上界为什么可以达到。

</div>

<div data-mb-exercise="ch101-ex04">

**101.4** 对任意 $n$ 阶正定矩阵 $A$，取半正定矩阵 $B$ 的某个对角元为零。证明 $A\odot B$ 不可能正定，再用二阶矩阵举例核验。

</div>

<div data-mb-exercise="ch101-ex05">

**101.5** 取相关矩阵 $C=\begin{pmatrix}1&1/2\\1/2&1\end{pmatrix}$ 和 Hermitian 矩阵 $X=\begin{pmatrix}2&3\\3&-1\end{pmatrix}$。计算 $\Phi_C(X)$、两者的迹及欧氏诱导算子范数，验证迹保持和收缩性质。

</div>
