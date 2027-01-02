# 第一百一十章　岭正则化、奇异值滤波与稳定性

岭正则化在线性最小二乘的残差范数平方之外加入参数范数平方惩罚，以限制伪逆在小正奇异值方向上的放大。本章证明正参数下解的存在唯一性，用奇异值分解给出响应系数及数据扰动界，并研究固定矩阵时参数趋于零的最小范数伪逆极限。

## 110.1 正则化目标与正规方程

给定 $A\in\mathbb R^{m\times n}$、$b\in\mathbb R^m$，$m,n\ge1$。对固定正则化参数 $\alpha>0$，考虑
$$
J_\alpha(x)=\|Ax-b\|_2^2+\alpha\|x\|_2^2.
\tag{110.1}
$$
该问题等价于增广最小二乘问题：
$$
\left\|
\begin{pmatrix}A\\\sqrt\alpha I_n\end{pmatrix}x
-\binom b0
\right\|_2^2.
$$
无论 $A$ 本身是否列满秩，增广矩阵均列满秩。

**定理 110.1（岭正则解的存在唯一性）。** (110.1) 有唯一最优解
$$
x_\alpha=(A^\top A+\alpha I)^{-1}A^\top b.
\tag{110.2}
$$
它满足正规方程
$$
(A^\top A+\alpha I)x_\alpha=A^\top b.
$$

**证明。** 对任意非零 $v$，
$$
v^\top(A^\top A+\alpha I)v=\|Av\|^2+\alpha\|v\|^2>0.
$$
故正规方程的系数矩阵正定可逆，方程有唯一解。任取 $x=x_\alpha+h$ 展开目标平方，交叉项为
$$
2h^\top\bigl(A^\top(Ax_\alpha-b)+\alpha x_\alpha\bigr)=0,
$$
故
$$
J_\alpha(x)=J_\alpha(x_\alpha)+\|Ah\|^2+\alpha\|h\|^2.
$$
后两项之和为零当且仅当 $h=0$，故方程的解为唯一最优解。$\square$

正则项惩罚参数范数平方，并使正规方程的系数矩阵正定。即使 $A$ 为零矩阵，最优解仍唯一且为 $0$。

## 110.2 奇异方向上的响应与残差

设 $A$ 的秩为 $r$，正奇异值按非增次序排列为 $\sigma_1\ge\cdots\ge\sigma_r>0$。取相应的左右正交归一奇异向量 $u_i,v_i$，使 $Av_i=\sigma_i u_i,A^\top u_i=\sigma_i v_i$。则
$$
A^\top b=\sum_{i=1}^r \sigma_i(u_i^\top b)v_i,
\qquad (A^\top A+\alpha I)v_i=(\sigma_i^2+\alpha)v_i.
$$
在 $\ker A$ 上，$A^\top b$ 的分量为零。因此由 (110.2)，
$$
x_\alpha=
\sum_{i=1}^r\frac{\sigma_i}{\sigma_i^2+\alpha}(u_i^\top b)v_i.
\tag{110.3}
$$
若 $r=0$，空和为零。未正则化时，最小范数普通最小二乘解为
$$
A^+b=\sum_{i=1}^r\frac1{\sigma_i}(u_i^\top b)v_i.
$$
岭正则化在任一正奇异方向上的响应系数为 $\sigma_i/(\sigma_i^2+\alpha)$，即普通伪逆系数 $1/\sigma_i$ 与缩减系数 $\sigma_i^2/(\sigma_i^2+\alpha)$ 的乘积。当 $\sigma_i$ 趋于零而 $\alpha$ 固定时，岭响应系数趋于零，伪逆响应系数无界增大。

数据残差亦可写为
$$
b-Ax_\alpha=b_\perp+
\sum_{i=1}^r\frac{\alpha}{\sigma_i^2+\alpha}(u_i^\top b)u_i,
$$
其中 $b_\perp=b-\sum_{i=1}^r(u_i^\top b)u_i$ 为与 $\operatorname{im}A$ 正交的分量。该分量对任意 $Ax$ 均不可消除；对像空间内的分量，正则化产生由 $\alpha$ 控制的附加残差项，同时缩减相应参数分量。

## 110.3 数据扰动界与正则参数极限

对 $\alpha>0,\sigma\ge0$，由 $(\sigma-\sqrt\alpha)^2\ge0$，
$$
0\le\frac{\sigma}{\sigma^2+\alpha}\le\frac1{2\sqrt\alpha}.
$$
因此记 $T_\alpha=(A^\top A+\alpha I)^{-1}A^\top$，由 (110.3) 及正交归一基下的范数恒等式，
$$
\|T_\alpha\|_2\le\frac1{2\sqrt\alpha},
\qquad
\|x_\alpha(b+\eta)-x_\alpha(b)\|_2
\le\frac{\|\eta\|_2}{2\sqrt\alpha}.
\tag{110.4}
$$
该估计适用于固定 $A$ 和 $\alpha$ 时右端扰动引起的解变化，不包含系数矩阵扰动的估计。若 $r>0$，由 (110.3) 中两组奇异向量的正交归一性，实际算子范数恰为 $\max_{1\le i\le r}\sigma_i/(\sigma_i^2+\alpha)$：上界由平方范数求和，取对应最大系数的单位左奇异向量作为右端即达到。若 $r=0$，算子为零。因标量响应在 $\sigma=\sqrt\alpha$ 时达到 $1/(2\sqrt\alpha)$，对于固定的非零矩阵，(110.4) 中算子范数上界取等号当且仅当某个正奇异值等于 $\sqrt\alpha$；仅依赖 $\alpha$ 的统一上界不能改进。

**命题 110.2（正则参数极限及误差估计）。** 固定 $A,b$，当 $\alpha\downarrow0$ 时，
$$
x_\alpha\longrightarrow A^+b;
$$
当 $\alpha\to+\infty$ 时，$x_\alpha\to0$。若 $r>0$ 并记 $\sigma_*=\min_{1\le i\le r}\sigma_i$，则
$$
\|x_\alpha-A^+b\|
\le\frac{\alpha}{\sigma_*(\sigma_*^2+\alpha)}\|b\|.
\tag{110.5}
$$

**证明。** 由于 (110.3) 是固定的有限项和，$\alpha\downarrow0$ 时每个系数 $\sigma_i/(\sigma_i^2+\alpha)$ 趋于 $1/\sigma_i$，故向量趋于最小范数伪逆解；$\alpha\to\infty$ 时各系数都趋于零，故解趋于零。计算两解之差，得第 $i$ 个方向上的系数差
$$
\frac{\sigma_i}{\sigma_i^2+\alpha}-\frac1{\sigma_i}
=-\frac{\alpha}{\sigma_i(\sigma_i^2+\alpha)}.
$$
由于 $\sigma_i\ge\sigma_*>0$，分母至少为 $\sigma_*(\sigma_*^2+\alpha)$。利用 $v_i$ 正交归一以及 $\sum_i|u_i^\top b|^2\le\|b\|^2$，即得 (110.5)。若 $r=0$，正则解与伪逆解均恒为零，无需使用最小正奇异值。$\square$

上述收敛结论以固定矩阵 $A$ 为前提。若矩阵也随参数变化且最小正奇异值可能趋于零，不能将依赖 $\sigma_*$ 的误差界直接解释为一致收敛结论。

## 110.4 二维对角问题的滤波效应

取
$$
A=\operatorname{diag}(1,1/100),\qquad b=(1,1/100)^\top.
$$
未正则化时 $A^{-1}b=(1,1)^\top$。取 $\alpha=1/100$，(110.3) 给出
$$
x_\alpha=(100/101,1/101)^\top.
$$
第一方向的参数分量缩减较少，第二方向的参数分量缩减较多。差异源于相同正则参数与两个奇异值平方的相对大小，而非对观测可信度的直接判断。正则参数的选择需结合误差模型与拟合精度要求。

## 习题

<div data-mb-exercise="ch110-ex01">

**110.1** 取 $A=\operatorname{diag}(2,1), b=(4,1)^\top,\alpha=1$，求岭正则解与残差，并和普通最小二乘解比较。

</div>

<div data-mb-exercise="ch110-ex02">

**110.2** 取 $A=\operatorname{diag}(1,0),b=(2,3)^\top,\alpha=2$，求唯一岭正则解、数据残差和最小范数普通最小二乘解，说明零奇异方向如何处理。

</div>

<div data-mb-exercise="ch110-ex03">

**110.3** 对标量矩阵 $A=(2)$，取 $b=3,\alpha=4$。计算正则解，并证明响应系数恰达到 (110.4) 的统一上界。

</div>

<div data-mb-exercise="ch110-ex04">

**110.4** 对 $A=\operatorname{diag}(3,1,0)$ 及 $b=(3,2,5)^\top$，写出依赖 $\alpha>0$ 的正则解，分别计算 $\alpha\downarrow0$ 和 $\alpha\to\infty$ 的极限，并核对最小范数伪逆极限。

</div>

<div data-mb-exercise="ch110-ex05">

**110.5** 对 $A=\operatorname{diag}(1,1/100)$、$b=(1,1/100)^\top$，计算 $\alpha=1/100$ 的正则解，并求两个正奇异方向相对于普通伪逆的缩减系数，解释小奇异方向受影响为何更大。

</div>
