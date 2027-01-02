# 第一百一十一章　广义 Tikhonov 正则化与解的共同核判据

广义 Tikhonov 正则化将岭正则化中的参数范数平方推广为给定线性映射的残差范数平方，例如相邻坐标的差分惩罚。此问题可改写为增广最小二乘；解的唯一性由数据矩阵和惩罚矩阵的共同核决定，而无需两矩阵各自列满秩。

## 111.1 增广最小二乘形式

固定实矩阵 $A\in\mathbb R^{m\times n},L\in\mathbb R^{p\times n}$，其中 $m,p,n\ge1$，给定向量 $b\in\mathbb R^m,c\in\mathbb R^p$ 和正参数 $\alpha>0$。考虑目标
$$
J_\alpha(x)=\|Ax-b\|^2+\alpha\|Lx-c\|^2,
\qquad x\in\mathbb R^n.
\tag{111.1}
$$
称为广义 Tikhonov 最小二乘问题。第一项为数据残差范数平方，第二项为所选线性映射相对于给定目标的残差平方；若 $L=I_n,c=0$，即为上一章的岭正则化。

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
因为 $\alpha>0$，增广映射为零当且仅当向量同时属于两个核。

## 111.2 最小点的存在唯一性与解集

**定理 111.1（广义 Tikhonov 问题的共同核判据）。** 广义 Tikhonov 问题存在最小点。其全部最小点恰为下列正规方程的解：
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

**证明。** 增广最小二乘解的存在性由有限维列空间 $\operatorname{im}M_\alpha$ 上的正交投影保证：将 $d_\alpha$ 投到该空间所得向量存在且唯一，可选取其任一个原像作为最小点。对任意最小点，残差 $d_\alpha-M_\alpha x$ 必与列空间正交，等价于 $M_\alpha^\top M_\alpha x=M_\alpha^\top d_\alpha$，展开得 (111.3)。反之，满足该式的参数具有同一正交投影作为拟合向量，故为最小点。

任取两个解，它们的增广拟合向量均为同一投影向量，因此其差属于 $\ker M_\alpha$；在任一解上加共同核中的向量亦不改变拟合值。用 (111.2) 即得 (111.4)，以及唯一性的充要条件。$\square$

特别地，正规方程的系数矩阵
$$
G_\alpha=A^\top A+\alpha L^\top L
$$
始终对称半正定，且对任意 $v$，
$$
v^\top G_\alpha v=\|Av\|^2+\alpha\|Lv\|^2.
$$
右端为零的充要条件是 $v\in\ker A\cap\ker L$，故该矩阵正定及可逆，均等价于共同核为零。此时最优参数为
$$
x_\alpha=G_\alpha^{-1}(A^\top b+\alpha L^\top c).
$$

共同核非零时，最小点仍然存在。此时所有最优解的 $Ax$ 与 $Lx$ 分别是固定的；非唯一的自由度由 (111.4) 刻画。设 $K=\ker A\cap\ker L$，将任一解正交分解为 $x_0=x_\perp+x_K$，其中 $x_\perp\in K^\perp$、$x_K\in K$。由 (111.4)，$x_\perp=x_0-x_K$ 仍为解，且全部解可写为 $x_\perp+h$（$h\in K$）。由勾股恒等式 $\|x_\perp+h\|^2=\|x_\perp\|^2+\|h\|^2$，唯一最小欧氏范数解正是 $x_\perp$，即 $x_0$ 到共同核的正交补上的正交投影。

## 111.3 目标差的平方分解

设 $x_\alpha$ 是任一最小点。对于任意 $h\in\mathbb R^n$，展开目标函数：
$$
\begin{aligned}
J_\alpha(x_\alpha+h)
&=J_\alpha(x_\alpha)
+2h^\top\!\bigl(A^\top(Ax_\alpha-b)
+\alpha L^\top(Lx_\alpha-c)\bigr)\\
&\quad+\|Ah\|^2+\alpha\|Lh\|^2.
\end{aligned}
$$
由正规方程，括号中的向量为零。因此
$$
J_\alpha(x_\alpha+h)=J_\alpha(x_\alpha)+\|Ah\|^2+\alpha\|Lh\|^2.
\tag{111.5}
$$
该恒等式给出相对于最小点的目标函数增量：目标值不增加当且仅当后两项均为零。若共同核为零，可定义
$$
\kappa_\alpha
=\min_{\|h\|=1}(\|Ah\|^2+\alpha\|Lh\|^2)>0.
$$
严格正性由正定矩阵 $G_\alpha$ 的最小特征值保证（亦可由单位球的紧致性及连续函数的严格正性导出）。于是
$$
J_\alpha(x)-J_\alpha(x_\alpha)\ge
\kappa_\alpha\|x-x_\alpha\|^2,
$$
得到由目标函数值差估计参数误差的全局不等式。取误差向量为 $G_\alpha$ 的最小特征值 $\kappa_\alpha$ 对应的任一单位特征向量，由 (111.5) 即可得到等号，故 $\kappa_\alpha$ 是该不等式的最佳常数。该估计无需 $A$ 或 $L$ 各自为单射。

## 111.4 列满秩惩罚矩阵的坐标变换

考虑 $c=0$ 的情形，且 $L$ 列满秩。令
$$
T=(L^\top L)^{1/2}.
$$
因为 $L^\top L$ 正定，其正定平方根 $T$ 正定可逆，并且 $\|Lx\|^2=x^\top L^\top Lx=\|Tx\|^2$。作坐标变换 $y=Tx$，则 (111.1) 变为
$$
\|(AT^{-1})y-b\|^2+\alpha\|y\|^2.
$$
所得问题为新坐标中的普通岭正则化。令 $\widetilde A=AT^{-1}$，可由上一章谱滤波公式求 $y$，再由 $x=T^{-1}y$ 求得原参数。例如若 $L=\operatorname{diag}(2,1)$，则 $T=L$；第一个坐标经该变换乘以二，故其在原目标中的平方惩罚系数为四。

若 $L$ 不列满秩，则 $T$ 奇异，上述可逆坐标变换不能采用。而增广最小二乘、共同核判据与 (111.5) 仍然成立；无需 $L$ 列满秩。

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
