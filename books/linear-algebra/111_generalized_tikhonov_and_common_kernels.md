# 第一百一十一章　广义 Tikhonov 正则化与共同核

岭正则化对参数的每个欧氏坐标都施加相同的长度惩罚。实际建模中可能更希望控制参数的某些线性组合，例如相邻坐标之差，而对整体常数方向不作惩罚。这样普通的平方长度可以推广为另一个线性映射的残差平方，惩罚矩阵可能本身奇异。本章说明，这种推广仍然是一个有限维最小二乘问题；解是否唯一不取决于两矩阵各自的秩，而准确取决于它们的共同核。

## 111.1 增广最小二乘形式

固定实矩阵 $A\in\mathbb R^{m\times n},L\in\mathbb R^{p\times n}$，其中 $m,p,n\ge1$，给定向量 $b\in\mathbb R^m,c\in\mathbb R^p$ 和正参数 $\alpha>0$。考虑目标
$$
J_\alpha(x)=\|Ax-b\|^2+\alpha\|Lx-c\|^2,
\qquad x\in\mathbb R^n.
\tag{111.1}
$$
称之为广义 Tikhonov 最小二乘问题。第一项为数据残差，第二项为所选线性惩罚的偏离；若 $L=I_n,c=0$，则恢复上一章的岭正则化。

定义增广矩阵和右端
$$
M_\alpha=\binom A{\sqrt\alpha L},\qquad
d_\alpha=\binom b{\sqrt\alpha c}.
$$
则 $J_\alpha(x)=\|M_\alpha x-d_\alpha\|^2$。特别地
$$
\ker M_\alpha=\ker A\cap\ker L
\tag{111.2}
$$
成立，因为 $\alpha>0$，两个分量同时为零恰等价于分别落在两个核中。

## 111.2 解的存在、唯一性与全部自由度

**定理 111.1。** 广义 Tikhonov 问题总有最小点。其所有解恰满足正规方程
$$
(A^\top A+\alpha L^\top L)x
=A^\top b+\alpha L^\top c.
\tag{111.3}
$$
解唯一当且仅当 $\ker A\cap\ker L=\{0\}$。一般地，若 $x_0$ 是一个解，则所有解为
$$
x=x_0+h,\qquad h\in\ker A\cap\ker L.
\tag{111.4}
$$

**证明。** 增广最小二乘的存在性来自有限维列空间 $\operatorname{im}M_\alpha$ 的正交投影：将 $d_\alpha$ 投到该空间所得向量存在且唯一，并且可以选一个原像参数。对任意最小点，残差 $d_\alpha-M_\alpha x$ 必与整个列空间正交，等价于 $M_\alpha^\top M_\alpha x=M_\alpha^\top d_\alpha$，展开即 (111.3)。反之满足该式的参数产生同样的正交投影，故为最小点。

任取两个解，它们的增广拟合向量均等于同一个投影向量，因此其差属于 $\ker M_\alpha$；在任一解上加该核中的向量亦不改变拟合值。用 (111.2) 即得到 (111.4)，以及唯一性的充要条件。$\square$

特别地，正规方程的系数矩阵
$$
G_\alpha=A^\top A+\alpha L^\top L
$$
始终对称半正定，且对任意 $v$，
$$
v^\top G_\alpha v=\|Av\|^2+\alpha\|Lv\|^2.
$$
右端为零当且仅当 $v\in\ker A\cap\ker L$，所以该矩阵正定、可逆的充要条件就是定理中的共同核条件。此时可把最优参数明确写为
$$
x_\alpha=G_\alpha^{-1}(A^\top b+\alpha L^\top c).
$$

即使共同核非零，也不意味着问题无解。此时所有最优解的 $Ax$ 与 $Lx$ 分别是固定的；不唯一的自由度只来自 (111.4)。可在这组仿射解空间中再选择最小欧氏范数解，即 $x_0$ 向共同核正交补的投影。

## 111.3 正交残差的精确平方分解

设 $x_\alpha$ 是任一最小点。对于任意 $h\in\mathbb R^n$，直接展开目标：
$$
\begin{aligned}
J_\alpha(x_\alpha+h)
&=J_\alpha(x_\alpha)
+2h^\top\!\bigl(A^\top(Ax_\alpha-b)
+\alpha L^\top(Lx_\alpha-c)\bigr)\\
&\quad+\|Ah\|^2+\alpha\|Lh\|^2.
\end{aligned}
$$
括号由正规方程恰为零。因此
$$
J_\alpha(x_\alpha+h)=J_\alpha(x_\alpha)+\|Ah\|^2+\alpha\|Lh\|^2.
\tag{111.5}
$$
这一等式说明最小点的自由度为何正好来自共同核：后两项同时为零才不会增加代价。若共同核为零，可定义
$$
\kappa_\alpha
=\min_{\|h\|=1}(\|Ah\|^2+\alpha\|Lh\|^2)>0.
$$
严格正性来自正定矩阵 $G_\alpha$ 的最小特征值（也可由单位球紧致性与持续严格正证明）。于是
$$
J_\alpha(x)-J_\alpha(x_\alpha)\ge
\kappa_\alpha\|x-x_\alpha\|^2,
$$
给出目标差控制参数误差的一个直接全局界。这并不要求 $A$ 或 $L$ 各自为单射。

## 111.4 当惩罚矩阵列满秩时的坐标变换

现在考虑 $c=0$ 的情形，且 $L$ 列满秩。令
$$
T=(L^\top L)^{1/2}.
$$
因为 $L^\top L$ 正定，其正平方根 $T$ 正定可逆，并且 $\|Lx\|^2=x^\top L^\top Lx=\|Tx\|^2$。用新坐标 $y=Tx$，则 (111.1) 变为
$$
\|(AT^{-1})y-b\|^2+\alpha\|y\|^2.
$$
这就是变换后坐标中的普通岭正则化。令 $\widetilde A=AT^{-1}$，上一章的谱滤波公式可直接用于求 $y$，最后按 $x=T^{-1}y$ 恢复原参数。例如若 $L=\operatorname{diag}(2,1)$，则 $T=L$；它将第一个参数方向的长度加倍，原目标中该方向的惩罚平方系数为四。

若 $L$ 不列满秩，则 $T$ 奇异，这种可逆改坐标无法直接采用。但是增广最小二乘、共同核判据与 (111.5) 的结论仍然成立。这也是上一节不要求 $L$ 可逆的一项重要优势。

## 习题

<div data-mb-exercise="ch111-ex01">

**111.1** 取 $A=(1\ \ 0),L=(0\ \ 1),b=2,c=3,\alpha>0$。求唯一解并用共同核判据解释为何两个矩阵各自不满列秩，却能共同保证唯一性。

</div>

<div data-mb-exercise="ch111-ex02">

**111.2** 取 $A=(1\ \ 0),L=(2\ \ 0),b=3,c=0,\alpha=1$。求全部最优参数和最小欧氏范数解，并指出它们之间的共同核自由度。

</div>

<div data-mb-exercise="ch111-ex03">

**111.3** 取 $A=I_2,L=\operatorname{diag}(1,2),b=(2,5)^\top,c=0,\alpha=1$。计算正规方程的系数矩阵及最优解，核对两个坐标上的惩罚强度。

</div>

<div data-mb-exercise="ch111-ex04">

**111.4** 取 $A=(1\ \ 1),L=\operatorname{diag}(1,2),b=3,c=0,\alpha=1$。求最优解，并验证任意改变量 $h$ 对目标的增量满足 (111.5)。

</div>

<div data-mb-exercise="ch111-ex05">

**111.5** 取 $A=\operatorname{diag}(1,3),L=\operatorname{diag}(2,1),b=(5,10)^\top,c=0,\alpha=1$。分别使用原正规方程和 $y=Tx$ 的坐标变换求解，并核对结果一致。

</div>
