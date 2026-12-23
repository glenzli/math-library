# 第十六章　长方阵不组成正规矩阵，也能逐步解最小二乘吗

若观测矩阵 $A$ 既大又稀疏，直接组成 $A^\mathsf TA$ 可能让原本不接触的列变得互相耦合，也把非零奇异值比的平方搬到条件数里。最小二乘真正要缩短的是 $b-Ax$，不必先把问题做成稠密的方阵。本章在数据空间与参数空间轮流走一步，把一个长方阵的最小二乘压成逐渐长高的小双对角问题。

## 16.1　两个空间各保存一列正交方向

设 $A\in\mathbb R^{m\times n}$、$b\in\mathbb R^m$，从 $x_0=0$ 出发。若 $b=0$，零向量已是最小范数解。否则令 $\beta_1=\|b\|_2$、$u_1=b/\beta_1$、$\alpha_1=\|A^\mathsf Tu_1\|_2$。若 $\alpha_1=0$，则 $b$ 与 $\operatorname{range}A$ 正交，$x_0$ 已使 $\|b-Ax\|_2$ 最小，并且范数最小。一般情形令 $v_1=A^\mathsf Tu_1/\alpha_1$，之后交替计算
$$
\begin{aligned}
p_j&=Av_j-\alpha_j u_j,& \beta_{j+1}&=\|p_j\|_2,& u_{j+1}&=p_j/\beta_{j+1},\\
s_j&=A^\mathsf T u_{j+1}-\beta_{j+1}v_j,&
\alpha_{j+1}&=\|s_j\|_2,& v_{j+1}&=s_j/\alpha_{j+1}.
\end{aligned}
\tag{16.1}
$$
分母为零就停止该步后续计算。上排在 $\mathbb R^m$，下排在 $\mathbb R^n$；矩阵本身仅通过 $A$ 与 $A^\mathsf T$ 乘向量来访问。这是 Golub–Kahan 双对角化的一种起始方式。

**命题 16.1（正交性与两份投影关系）。** 在精确运算下，两列已生成向量分别正交归一，且每个 $v_j$ 属于 $\operatorname{range}(A^\mathsf T)$。若已建立 $u_{k+1}$，以 $U_{k+1},V_k$ 表示相应列矩阵，$\bar B_k$ 为 $(k+1)\times k$ 双对角阵，对角元 $\alpha_j$、下对角元 $\beta_{j+1}$，则
$$
AV_k=U_{k+1}\bar B_k,\qquad
A^\mathsf T U_{k+1}=V_k\bar B_k^\mathsf T+
\alpha_{k+1}v_{k+1}e_{k+1}^\mathsf T .
\tag{16.2}
$$
若 $\alpha_{k+1}=0$，第二式省去末项。若 $\beta_{k+1}=0$（未建立 $u_{k+1}$），第一式删掉最后一行及 $u_{k+1}$，写成 $AV_k=U_kB_k$。

**证明。** 对 $i\le j$，$\langle u_i,Av_j\rangle=\langle A^\mathsf Tu_i,v_j\rangle$。已建立的关系 $A^\mathsf Tu_i=\alpha_i v_i+\beta_i v_{i-1}$（$v_0=0$）用归纳正交性给这个内积为 $\alpha_j$ 当 $i=j$，其余为零，故 $p_j$ 与所有旧 $u_i$ 正交。若 $\beta_{j+1}>0$，再对 $i\le j$ 比较 $\langle v_i,A^\mathsf T u_{j+1}\rangle=\langle Av_i,u_{j+1}\rangle$，由 $Av_i=\alpha_i u_i+\beta_{i+1}u_{i+1}$，其值为 $\beta_{j+1}$ 当 $i=j$，其余为零。故 $s_j$ 与全部旧 $v_i$ 正交。这证完归纳。$v_j$ 属于 $\operatorname{range}(A^\mathsf T)$ 也由初始化与 (16.1) 归纳可见；把每列递推写成矩阵式即得 (16.2)。

## 16.2　最小二乘残差和正规残差是两份不同的读数

**定理 16.2（LSQR 的小最小二乘）。** 若已生成 $V_k$，且 $\beta_{k+1}>0$，令
$$
y_k=\arg\min_y\|\beta_1 e_1-\bar B_k y\|_2,\qquad
x_k=V_k y_k,\qquad z_k=\beta_1e_1-\bar B_k y_k.
\tag{16.3}
$$
则 $x_k$ 正是 $\operatorname{span}(V_k)$ 内的数据残差极小者；若 $\alpha_{k+1}>0$，
$$
\|b-Ax_k\|_2=\|z_k\|_2,\qquad
\|A^\mathsf T(b-Ax_k)\|_2=\alpha_{k+1}|(z_k)_{k+1}|.
\tag{16.4}
$$
若 $\alpha_{k+1}=0$，第二个范数为零。若 $\beta_{k+1}=0$，以 $B_k$ 为小矩阵求得零数据残差。当任一种零系数停止时，所得 $x_k$ 是全空间中唯一的最小范数最小二乘解。

**证明。** 因 $b=\beta_1 u_1$，(16.2) 给 $b-AV_ky=U_{k+1}(\beta_1e_1-\bar B_k y)$；$U_{k+1}$ 的列正交，所以范数保持。$\bar B_k$ 的前 $k$ 行是对角全正的方双对角阵，故它满列秩，极小者唯一且满足 $\bar B_k^\mathsf T z_k=0$。再用 (16.2) 的第二式得到 $A^\mathsf T(b-Ax_k)=\alpha_{k+1} v_{k+1}(z_k)_{k+1}$（零项省去）。若 $\beta_{k+1}=0$，$B_k$ 可逆，取 $y=B_k^{-1}\beta_1 e_1$ 得数据残差零。若 $\alpha_{k+1}=0$，即使数据残差仍非零，正规残差也为零，这正是全空间最小二乘的驻点条件。所有最小二乘解相差一个 $\ker A$ 向量；$x_k$ 在它的正交补 $\operatorname{range}(A^\mathsf T)$，故范数最小且唯一。

小问题可用[第四章的 Givens 旋转](04_givens_incremental_least_squares.md)逐列消掉 $\beta_{j+1}$，同时旋转右端。到第 $k$ 步，变换后的右端最后一个坐标的绝对值就是 $\|z_k\|$：上方的 $k$ 个坐标由可逆三角方程正好拟合，末行对应零行。它不等于未旋转的 $(z_k)_{k+1}$；后者才出现在第二个 (16.4) 中。一个检查拟合了数据多少，另一个检查是否还有能改善残差的参数方向。

## 16.3　与正规方程中的 Krylov 但不等于显式组成正规矩阵

**推论 16.3（精确算术中的 Krylov 等价）。** 在正常生成到 $v_k$ 的每一步，记 $C=A^\mathsf TA$，则
$$
\operatorname{span}(V_k)=\mathcal K_k(C,A^\mathsf Tb)
:=\operatorname{span}\{A^\mathsf Tb,C A^\mathsf Tb,\ldots,C^{k-1}A^\mathsf Tb\}.
$$
因此 (16.3) 恰是从零开始在正规方程 $Cx=A^\mathsf Tb$ 上的 CG 迭代点；若 $A$ 秩亏，CG 在 $C$ 为正定的 $\operatorname{range}(A^\mathsf T)$ 中理解。

**证明。** 从两条递推算出
$$
Cv_j=\alpha_j\beta_j v_{j-1}+(\alpha_j^2+\beta_{j+1}^2)v_j+
\beta_{j+1}\alpha_{j+1}v_{j+1},
$$
终止项按零系数省去。$v_1$ 是 $A^\mathsf Tb$ 归一化；在生成下一列前，系数 $\beta_{j+1}\alpha_{j+1}>0$，逐次解出 $v_{j+1}$，即得双向的 Krylov 张成。对 $\operatorname{range}(A^\mathsf T)$ 中非零 $x$，$x\notin\ker A$，故 $x^\mathsf TCx>0$。对最小二乘目标展开平方，极小化 $\tfrac12\|b-Ax\|_2^2$ 与极小化 $\tfrac12 x^\mathsf TCx-x^\mathsf TA^\mathsf Tb$ 仅差常数；[第六章](06_conjugate_gradients_and_krylov_spaces.md)的 Krylov 极小性质给 CG 等价。

等价是关于精确迭代点的，不意味着有限精度下先组成 $A^\mathsf TA$ 也是同一件事。双对角形式不显式形成它，但小非零奇异值造成的原问题敏感性不会消失；递推正交性与残差估计仍应对最终候选重新核对。算法的原始数值动机可读 [Paige 与 Saunders 的 LSQR 论文](https://web.stanford.edu/group/SOL/software/lsqr/lsqr-toms82a.pdf)。[下一章](17_lsqr_filter_polynomials_and_hybrid_regularization.md)将说明在有噪数据上，数据残差单调下降却可能逐渐损坏所求解。

## 习题

<div data-mb-exercise="ch16-ex01">

**习题 16.1。** 对 $A=\operatorname{diag}(2,1)$、$b=(1,1)^\mathsf T$，计算前两列 Golub–Kahan 向量与非零系数直到 $\alpha_2$。求 $x_1$，直接核对两个残差范数。

</div>

<div data-mb-exercise="ch16-ex02">

**习题 16.2。** 取 $A=\left(\begin{smallmatrix}2&0\\0&0\\0&0\end{smallmatrix}\right)$、$b=(1,1,0)^\mathsf T$。判断第一步因哪个系数为零停止，求该步解、数据残差和正规残差，并写出全体最小二乘解。

</div>

<div data-mb-exercise="ch16-ex03">

**习题 16.3。** 若 $b\ne0$ 是 $AA^\mathsf T$ 的一条正特征值 $\sigma^2$ 的特征向量，证明 $\beta_2=0$，并给出最小范数解。若特征值改成零，在哪一步停止？

</div>

<div data-mb-exercise="ch16-ex04">

**习题 16.4。** 给小矩阵 $\bar B_2=\left(\begin{smallmatrix}2&0\\1&3\\0&2\end{smallmatrix}\right)$ 及右端 $4e_1$，求 $y_2$ 与残差范数。再用一个与两列都正交的方向验证旋转后最后一个坐标的绝对值。

</div>

<div data-mb-exercise="ch16-ex05">

**习题 16.5。** 若从 $x_0$ 而不是零开始，对修正量用初始残差 $b-Ax_0$ 运行同一算法，当正规残差首次变零时，解的 $\ker A$ 分量是什么？证明何时会得到原问题的最小范数解。

</div>

[本章习题解答](SOLUTIONS.md#第十六章)
