# 第一百一十章　岭正则化与奇异值滤波

当线性最小二乘问题具有很小的非零奇异值时，普通伪逆会把相应的观测分量放大，这可能让求得的参数对数据扰动十分敏感。岭正则化采取不同策略：在通常的残差平方外，额外惩罚参数本身的平方长度，从而控制那些高放大方向。本章将证明正则化问题始终有唯一解，利用 SVD 精确计算每个奇异方向的响应，并给出参数趋于零时恢复普通最小范数解的条件和误差界。

## 110.1 正则化目标与正规方程

给定 $A\in\mathbb R^{m\times n}$、$b\in\mathbb R^m$，$m,n\ge1$。对固定正则化参数 $\alpha>0$，考虑
$$
J_\alpha(x)=\|Ax-b\|_2^2+\alpha\|x\|_2^2.
\tag{110.1}
$$
这也可写成一个普通增广最小二乘问题：
$$
\left\|
\begin{pmatrix}A\\\sqrt\alpha I_n\end{pmatrix}x
-\binom b0
\right\|_2^2.
$$
所增广的矩阵具有满列秩，不论 $A$ 本身是否列满秩。

**定理 110.1。** (110.1) 有唯一最优解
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
所以括号中的矩阵正定可逆，方程有唯一解。对其他任意 $x=x_\alpha+h$ 展开目标平方，交叉项为
$$
2h^\top\bigl(A^\top(Ax_\alpha-b)+\alpha x_\alpha\bigr)=0,
$$
故
$$
J_\alpha(x)=J_\alpha(x_\alpha)+\|Ah\|^2+\alpha\|h\|^2.
$$
后两项仅当 $h=0$ 时同时为零，因此方程解是唯一最优解。$\square$

正参数在这里的作用一方面是对参数长度加惩罚，另一方面是消除正规方程的零谱方向。即使 $A$ 完全为零，最优解仍唯一且为 $0$。

## 110.2 每个奇异方向的精确滤波系数

设 $A$ 的秩为 $r$，正奇异值按次序写为 $\sigma_1\ge\cdots\ge\sigma_r>0$。取相应的左右正交归一奇异向量 $u_i,v_i$，使 $Av_i=\sigma_i u_i,A^\top u_i=\sigma_i v_i$。则
$$
A^\top b=\sum_{i=1}^r \sigma_i(u_i^\top b)v_i,
\qquad (A^\top A+\alpha I)v_i=(\sigma_i^2+\alpha)v_i.
$$
在 $\ker A$ 内，$A^\top b$ 的分量为零。因此由 (110.2)，
$$
x_\alpha=
\sum_{i=1}^r\frac{\sigma_i}{\sigma_i^2+\alpha}(u_i^\top b)v_i.
\tag{110.3}
$$
若 $r=0$，空和为零。相比之下，最小范数普通最小二乘解为
$$
A^+b=\sum_{i=1}^r\frac1{\sigma_i}(u_i^\top b)v_i.
$$
岭正则在每个正奇异方向上给出的响应系数为 $\sigma_i/(\sigma_i^2+\alpha)$，也就是普通伪逆系数 $1/\sigma_i$ 乘以缩减系数 $\sigma_i^2/(\sigma_i^2+\alpha)$。当 $\sigma_i$ 很小而 $\alpha$ 固定时，岭响应会趋近零，而不是像普通倒数一样无界增大。

对原数据的残差，也有精确表达：
$$
b-Ax_\alpha=b_\perp+
\sum_{i=1}^r\frac{\alpha}{\sigma_i^2+\alpha}(u_i^\top b)u_i,
$$
其中 $b_\perp=b-\sum_{i=1}^r(u_i^\top b)u_i$ 为和 $\operatorname{im}A$ 正交的分量。这一部分任何 $Ax$ 都无法消除；正则化还会在原本可解释的方向上留下由 $\alpha$ 控制的残差，用来换取参数长度的缩减。

## 110.3 稳定界与趋零极限

对 $\alpha>0,\sigma\ge0$，由 $(\sigma-\sqrt\alpha)^2\ge0$，
$$
0\le\frac{\sigma}{\sigma^2+\alpha}\le\frac1{2\sqrt\alpha}.
$$
因此记 $T_\alpha=(A^\top A+\alpha I)^{-1}A^\top$，由 (110.3) 和标准正交归一基下的范数计算，
$$
\|T_\alpha\|_2\le\frac1{2\sqrt\alpha},
\qquad
\|x_\alpha(b+\eta)-x_\alpha(b)\|_2
\le\frac{\|\eta\|_2}{2\sqrt\alpha}.
\tag{110.4}
$$
它控制的是固定 $A$ 和 $\alpha$ 时右端扰动的传播，并非针对系数矩阵扰动的一般界。对 $\sigma=\sqrt\alpha$，标量响应的上界恰达到，故不能仅从 $\alpha$ 出发将这条统一上界降得更小。

**命题 110.2。** 固定 $A,b$，当 $\alpha\downarrow0$ 时，
$$
x_\alpha\longrightarrow A^+b;
$$
当 $\alpha\to+\infty$ 时，$x_\alpha\to0$。若 $r>0$ 并记 $\sigma_*=\min_{1\le i\le r}\sigma_i$，则
$$
\|x_\alpha-A^+b\|
\le\frac{\alpha}{\sigma_*(\sigma_*^2+\alpha)}\|b\|.
\tag{110.5}
$$

**证明。** 由于 (110.3) 是固定有限次求和，$\alpha\downarrow0$ 时每个系数 $\sigma_i/(\sigma_i^2+\alpha)$ 滑向 $1/\sigma_i$，所以整个向量趋于最小范数伪逆解；$\alpha\to\infty$ 时各系数都趋于零，所以解趋于零。为证误差界，直接相减得到第 $i$ 个方向上的系数差
$$
\frac{\sigma_i}{\sigma_i^2+\alpha}-\frac1{\sigma_i}
=-\frac{\alpha}{\sigma_i(\sigma_i^2+\alpha)}.
$$
由于 $\sigma_i\ge\sigma_*>0$，分母至少为 $\sigma_*(\sigma_*^2+\alpha)$。利用 $v_i$ 正交归一以及 $\sum_i|u_i^\top b|^2\le\|b\|^2$，即可给出 (110.5)。若 $r=0$，正则解和伪逆解始终同为零，无需使用最小正奇异值。$\square$

注意这一收敛叙述是固定矩阵 $A$ 的极限。若矩阵同时随参数变化而变得近于秩亏，就不能把固定 $\sigma_*$ 的误差界未经检查地当作一致收敛结论。

## 110.4 一个两方向的小例子

取
$$
A=\operatorname{diag}(1,1/100),\qquad b=(1,1/100)^\top.
$$
不正则化时 $A^{-1}b=(1,1)^\top$。取 $\alpha=1/100$，(110.3) 直接给出
$$
x_\alpha=(100/101,1/101)^\top.
$$
第一方向只被轻微缩减，第二方向则被显著抑制。这并不意味着原第二坐标“必不可信”，而是所选参数相对于第二奇异值平方较大，正则化在这项上强调稳定而不是数据拟合。选择参数大小应结合误差来源和所需拟合精度；单凭线性代数结构并不能对任意问题确定一个最佳的固定参数。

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
