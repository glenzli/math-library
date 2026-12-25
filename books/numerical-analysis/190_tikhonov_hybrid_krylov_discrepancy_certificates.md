# 第一百九十章 Tikhonov 滤波与混合 Krylov 的正则化残差证书

在病态最小二乘中，追求精确拟合可能把输入的小噪声放大到解的极小奇异值方向。Tikhonov 正则化用一个明确的二次惩罚将求解条件性控制起来；与第189章的双对角子空间结合后，可以在小矩阵中改变正则化参数，并认证当前结果与完整正则化解的距离。本章区分由数据噪声、模型正则化和迭代未完成带来的三种误差。

## 190.1 正则化滤波的偏差与噪声放大

给定 $A\in\mathbb R^{m\times n}$、$b\in\mathbb R^m$ 与 $\lambda>0$，定义

$$
J_\lambda(x)=\tfrac12\|Ax-b\|_2^2+\tfrac{\lambda^2}2\|x\|_2^2.
$$

因为 Hessian $A^TA+\lambda^2I$ 正定，其唯一极小解 $x_\lambda(b)$ 由正规方程

$$
(A^TA+\lambda^2 I)x_\lambda=A^Tb
$$

确定。在正奇异值及对应单位奇异向量 $(\sigma_i,u_i,v_i)$ 的坐标里，

$$
x_\lambda(b)=\sum_{i=1}^r \frac{\sigma_i}{\sigma_i^2+\lambda^2}(u_i^Tb)v_i .
$$

其余右零空间分量为0。因此与不正则化的最小范数解系数 $1/\sigma_i$ 相比，正则化滤波在小奇异值处不是发散，而是趋向于0。

设数据扰动向量为 $h$，$\|h\|_2\le\delta$。对任意 $\sigma\ge0$，$\sigma^2+\lambda^2\ge2\lambda\sigma$，故

$$
\|x_\lambda(b+h)-x_\lambda(b)\|_2
\le \max_i\frac{\sigma_i}{\sigma_i^2+\lambda^2}\delta
\le\frac{\delta}{2\lambda}.
$$

若 $A=0$，差恰为0，也满足最后这个统一界。它说明正则化参数不能只凭拟合误差选择；过小 $\lambda$ 会使噪声放大界变差。

另一方面，设精确待恢复的最小范数解 $x^\dagger$ 已知具有一个源条件 $x^\dagger=A^TAw$、$\|w\|_2\le M$，$b=Ax^\dagger$。这是一个额外的平滑性假设（并不由病态矩阵自动推出）。则

$$
x_\lambda(b)-x^\dagger
=-\lambda^2(A^TA+\lambda^2I)^{-1}A^TAw .
$$

由于 $(A^TA+\lambda^2I)^{-1}A^TA$ 的特征值均在 $[0,1)$，得到偏差 $\|x_\lambda(b)-x^\dagger\|_2\le M\lambda^2$。因此对有噪数据 $b+h$，

$$
\|x_\lambda(b+h)-x^\dagger\|_2
\le M\lambda^2+\frac{\delta}{2\lambda}.
$$

这是在源条件与噪声界成立时对正则化偏差和数据误差的统一保证，不表示实际误差必达到上界；尤其 $M$ 未知时不能把该式的形式最优参数作为已知数值。

## 190.2 在小双对角问题中直接做正则化

沿用[第189章](189_lsqr_krylov_least_squares_residuals.md)数据左启动的精确关系 $AV_k=U_{k+1}\overline B_k$、$b=\beta_1U_{k+1}e_1$，且 $U_{k+1},V_k$ 各自标准正交。限制 $x=V_k y$，精确得到

$$
J_\lambda(V_k y)=
\tfrac12\|\overline B_k y-\beta_1e_1\|_2^2+\tfrac{\lambda^2}{2}\|y\|_2^2 .
$$

因此可在小矩阵上选取任意 $\lambda>0$，令 $y_{k,\lambda}$ 为该小正则化问题的唯一解，$x_{k,\lambda}=V_k y_{k,\lambda}$。对固定 $\lambda$，目标函数值 $J_\lambda(x_{k,\lambda})$ 随 Krylov 子空间扩大而单调不升；如果每步改变正则化参数，则在比较不同的目标函数，不再有这条直接单调性结论。这个在子空间中决定正则化参数的过程称为混合 Krylov 正则化。

**命题（混合迭代的完整正则化误差证书）。** 假设小正则化问题精确求解，令 $d=\beta_1e_1-\overline B_k y_{k,\lambda}$。当第189章的额外左到右关系也成立时，

$$
\|x_{k,\lambda}-x_\lambda(b)\|_2
\le\frac{\alpha_{k+1}|d_{k+1}|}{\lambda^2}.
$$

**证明。** 小问题的一阶条件是 $\overline B_k^Td=\lambda^2 y_{k,\lambda}$。原正规化梯度残差为

$$
\begin{aligned}
g_k&=A^T(Ax_{k,\lambda}-b)+\lambda^2x_{k,\lambda}\\
&=-A^TU_{k+1}d+\lambda^2V_ky_{k,\lambda}\\
&=-\alpha_{k+1}v_{k+1}d_{k+1},
\end{aligned}
$$

其中 $\alpha_{k+1}=0$ 时末项为零，不定义 $v_{k+1}$。另一方面，

$$
g_k=(A^TA+\lambda^2 I)(x_{k,\lambda}-x_\lambda(b)).
$$

其算子最小特征值至少 $\lambda^2$，由谱下界取范数即得距离证书。证毕。

若小正则化方程未精确求解，还应将 $\|\overline B_k^Td-\lambda^2 y_{k,\lambda}\|_2$ 加入原正规残差代理；若原递推关系也有缺陷，优先直接重算 $g_k$ 并给范数上界。不论采用何种子空间方法，只要原正则化梯度残差实际受控，最后的 Hessian 误差证书都成立。进一步，若已认证最小正奇异值下界 $s_*>0$，由于两个向量均在 $\operatorname{ran}A^T$ 内，可把距离证书分母改为 $s_*^2+\lambda^2$（$A=0$ 时无需这一改进，完整解就是0）。

合并第190.1节的偏差与噪声界，在对带噪数据 $b+h$ 运行混合 Krylov 的情形，原解总误差可用

$$
\|x_{k,\lambda}(b+h)-x^\dagger\|_2
\le M\lambda^2+\frac{\delta}{2\lambda}+\frac{\|g_k\|_2}{\lambda^2}
$$

界定。这三项分别由源条件、数据扰动、迭代求解残差负责，降小其中一项可能增大其它项。

## 190.3 用拟合残差选择正则化参数的前提

若真实噪声水平已知，可以考虑选择参数使拟合残差达到指定水平，称为差异原则的一种形式。对于完整正则化解，将 $b$ 分解为左正奇异方向上的分量 $b_i=u_i^Tb$ 与 $b_\perp\in\ker A^T$。由滤波公式直接得

$$
\|Ax_\lambda(b)-b\|_2^2
=\|b_\perp\|_2^2+
\sum_{i=1}^r\left(\frac{\lambda^2}{\sigma_i^2+\lambda^2}\right)^2 |b_i|^2 .
$$

每个滤波比值在 $\lambda>0$ 时严格增，故当至少一个 $b_i\ne0$ 时，完整拟合残差范数是严格递增的连续函数。极限 $\lambda\downarrow0$ 为不可消除残差 $\|b_\perp\|_2$，$\lambda\to\infty$ 为 $\|b\|_2$。这样，只有目标水平 $\tau$ 严格介于两者之间时，才存在唯一有限正参数使 $\|Ax_\lambda-b\|_2=\tau$。如果所有 $b_i$ 为0，拟合残差是常数，不能通过这一等式唯一选择参数。阈值太小或太大时，单纯无限缩小或增大参数不会得到有限正参数解。

在混合 Krylov 空间中也可用小矩阵的奇异分解分析随 $\lambda$ 变化的拟合残差；但这条曲线对应限制子空间中的极小向量，而不是完整正则化解。若已证它们的距离至多 $E_k$，则真实两条拟合残差的差可按

$$
\left|\|Ax_{k,\lambda}-b\|_2-\|Ax_\lambda-b\|_2\right|
\le\|A\|_2E_k
$$

认证。因而选择参数时，应同时关注小问题拟合阈值和完整正则化求解误差，特别是在 Krylov 空间尚不足以表示有效谱分量的早期阶段。

## 习题

<div data-mb-exercise="ch190-ex01">

取 $A=\operatorname{diag}(3,1/10)$、$b=(3,1/10)^T$、$\lambda=1/2$，计算完整正则化解与最小范数无正则解，比较两个坐标的偏差，并计算数据噪声放大界 $1/(2\lambda)$。

</div>

<div data-mb-exercise="ch190-ex02">

当 $M,\delta>0$ 时，求最小化先验误差界 $M\lambda^2+\delta/(2\lambda)$ 的正参数及其最小值。指出该最小值在源条件未知时为何不能被当成实际误差。

</div>

<div data-mb-exercise="ch190-ex03">

沿用第189章第一题数据，取第一步右子空间并加正则化参数 $\lambda=1$。求小正则化极小向量、恢复的 $x_{1,\lambda}$，直接计算原正则化梯度残差并据此给完整正则化误差上界。

</div>

<div data-mb-exercise="ch190-ex04">

取 $A=\begin{pmatrix}2&0\\0&0\end{pmatrix}$、$b=(3,4)^T$，写出完整正则化拟合残差平方随 $\lambda$ 的公式，求其两个极限。分别判断拟合目标水平 $3,4,\sqrt{20},5,6$ 是否具有唯一有限正参数解，并在可以时求该参数。

</div>

<div data-mb-exercise="ch190-ex05">

在经过认证的混合迭代中，设 $\lambda=0.2$，噪声水平上界为 $0.01$，源条件常数 $M=2$，原正则化梯度残差范数上界 $10^{-5}$。计算三项总误差上界；若另知最小正奇异值至少0.5且候选在 $\operatorname{ran}A^T$ 中，求第三项改进值。

</div>

[本章习题解答](SOLUTIONS.md#第一百九十章)
