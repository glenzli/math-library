# 第七十一章　稀疏布尔集的层能量与小集合噪声界

超收缩不仅限制整个函数的范数。对一个小集合的指示函数，它还能约束低次数 Fourier 能量，以及两个小集合之间由噪声产生的联合事件。本章用第七十章的完整超收缩曲线定量化这两种现象。 两者共享同一个机制：小集合指示函数的低指数范数远小于通常的平方平均范数，而噪声可以利用这一差异。

## 71.1 低层能量

在均匀立方体 $\Omega_n$ 上，设 $f=\mathbf1_A$，$\alpha=\mathbb E f=\mathbb P(A)$，定义

$$
W_k=\sum_{|S|=k}|\widehat f(S)|^2,\qquad 0\le k\le n.
$$

由 Parseval，$\sum_{k=0}^n W_k=\alpha$，且 $W_0=\alpha^2$。对 $0<\rho\le1$，取超收缩指数 $p=1+\rho^2,q=2$。因 $\|f\|_p=\alpha^{1/p}$，可得

$$
\sum_{j=0}^n \rho^{2j}W_j
=\|T_\rho f\|_2^2
\le \alpha^{2/(1+\rho^2)}.
$$

所有层能量非负，且 $j\le k$ 时 $\rho^{2j}\ge\rho^{2k}$。于是

$$
W_k\le\sum_{j=0}^k W_j
\le \rho^{-2k}\alpha^{2/(1+\rho^2)}.
$$

单凭 Parseval 只能把每层限制在 $\alpha$ 以内；当 $\alpha$ 很小时，适当选择 $\rho$ 可以给出接近 $\alpha^2$ 的低层界。

## 71.2 优化噪声参数

设 $0<\alpha<1$，记 $L=\log(1/\alpha)$（自然对数）。令 $s=\rho^2\in(0,1]$，则

$$
\alpha^{2/(1+s)}
=\alpha^2\exp\left(\frac{2Ls}{1+s}\right)
\le\alpha^2 e^{2Ls}.
$$

对整数 $1\le k\le\min(n,2L)$，函数 $s^{-k}e^{2Ls}$ 在 $s=k/(2L)$ 达到最小值：对其取对数，导数为 $-k/s+2L$，先负后正。此参数确在 $(0,1]$ 内，故有

$$
\sum_{j=0}^k W_j\le
\alpha^2\left(\frac{2eL}{k}\right)^k.
$$

这同时给出单层不等式。它不是声称原表达式的全局最优值，而是优化了便于计算的指数上界。当 $k>2L$ 时，该参数超过允许范围，应改用基本界 $\sum_{j=0}^k W_j\le\alpha$。对 $\alpha=0$ 所有层消失；对 $\alpha=1$，只有零层为一。区分这些边界，避免对零测度取对数。

例如 $k=1$ 且 $\alpha\le e^{-1/2}$ 时，

$$
\sum_{i=1}^n|\mathbb E[\mathbf1_A(X)X_i]|^2
\le 2e\alpha^2\log(1/\alpha).
$$

左边把所有单坐标相关性聚合起来；即使坐标数非常大，小集合也不能任意增加这种低次相关能量。

## 71.3 两个小集合的噪声联合事件

令 $X$ 均匀，条件于 $X$ 生成相关参数 $0\le\rho\le1$ 的独立坐标噪声 $Y$，其边缘仍均匀。对 $A,B\subset\Omega_n$，令 $\alpha=\mathbb P(A)$、$\beta=\mathbb P(B)$。利用自伴性与半群性质，

$$
\mathbb P(X\in A,Y\in B)
=\langle\mathbf1_A,T_\rho\mathbf1_B\rangle
=\langle T_{\sqrt\rho}\mathbf1_A,T_{\sqrt\rho}\mathbf1_B\rangle .
$$

当 $0<\rho\le1$ 时，由 Cauchy–Schwarz 和 $1+\rho$ 到 $2$ 的最优超收缩得到

$$
\boxed{\mathbb P(X\in A,Y\in B)\le(\alpha\beta)^{1/(1+\rho)}.}
$$

若 $\rho=0$，$Y$ 与 $X$ 独立，式子恰为 $\alpha\beta$；若 $\rho=1$，则 $X=Y$，上界为 $\sqrt{\alpha\beta}$，也是普通 Cauchy–Schwarz 界。只要任意一个集合为空，联合概率为零。

令 $B=A$，且 $\alpha>0$，得小集合的噪声保持概率上界

$$
\mathbb P(Y\in A\mid X\in A)
\le\alpha^{(1-\rho)/(1+\rho)}.
$$

例如 $\rho=1/2$、$\alpha=2^{-12}$ 时，条件保持概率不超过 $2^{-4}=1/16$；即噪声后离开该集合的概率至少 $15/16$。这不是独立性假设，而是由相关噪声的超收缩保证。

## 71.4 子立方体例子

令 $A$ 固定了坐标集合 $R$（$|R|=r$）：$X_i=\sigma_i\in\{-1,1\}$ 对所有 $i\in R$ 成立，其他坐标自由。则

$$
\alpha=2^{-r},\qquad
\mathbf1_A(x)=2^{-r}\prod_{i\in R}(1+\sigma_i x_i).
$$

所以 $\widehat f(S)=\alpha\prod_{i\in S}\sigma_i$ 若 $S\subseteq R$，否则为零。对于 $0\le k\le n$，

$$
W_k=\alpha^2\binom rk
$$

（约定 $k>r$ 时组合数为零）。这展示了低层能量含有 $\alpha^2$ 和 $\log(1/\alpha)$ 的幂次，且维数 $n$ 不是本质限制。

条件于 $X\in A$ 后，要使 $Y\in A$，只需要固定的 $r$ 个坐标均不被翻转，故精确概率为

$$
\mathbb P(Y\in A\mid X\in A)=\left(\frac{1+\rho}{2}\right)^r.
$$

它不超过前节的普遍上界 $2^{-r(1-\rho)/(1+\rho)}$。例如 $\rho=1/2,r=12$ 时，精确值 $(3/4)^{12}\approx0.0317$，低于上界 $1/16$。普遍不等式是对任意集合的保证，而非对特定形状的精确计算。

## 71.5 习题

<div data-mb-exercise="ch71-ex01">

对任意集合 $A$ 导出噪声加权的层能量总和，并证明从零层直到第 $k$ 层的合计界。

</div>

<div data-mb-exercise="ch71-ex02">

设 $0<\alpha<1$，优化 71.2 的上界并说明 $k>2\log(1/\alpha)$ 时为何不可用同一参数。处理 $\alpha=0,1$。

</div>

<div data-mb-exercise="ch71-ex03">

对两个集合证明噪声联合概率界，包含 $\rho=0,1$ 与空集合的情形。

</div>

<div data-mb-exercise="ch71-ex04">

若 $\alpha=2^{-15}$，$\rho=2/3$，求从 $A$ 出发噪声后离开 $A$ 的条件概率下界。若要求利用普遍的保持概率上界来证明该保持概率不超过 $1/4$，给出 $\rho$ 的充分且对该上界自身最宽的取值范围。

</div>

<div data-mb-exercise="ch71-ex05">

直接展开固定 $r$ 个符号坐标的子立方体的 Fourier 系数，计算层能量和条件保持概率，并比较与普遍上界在 $\rho=0,1$ 的等号情况。

</div>

[本章习题解答](SOLUTIONS.md#第七十一章)
