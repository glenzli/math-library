# 第一百三十章 非线性 Anderson 加速的残差模型、正则化与可靠验收

上一章说明在线性固定点问题中，Anderson 加速的残差仿射模型精确，但其 Krylov 等价可能在停滞时失效。对非线性映射，残差仿射模型本身也有误差，而且仿射外推可能把迭代点送到并不适合的区域。本章研究收缩固定点问题，给出模型误差的可核查二阶界、系数正则化以及一个使用实际残差的全局验收策略。该策略保留基础迭代的线性可靠性，同时在模型准确时允许更大的改善。

## 130.1 非线性残差和差分形式

设 $F:\mathbb R^d\to\mathbb R^d$ 连续，$r(x)=F(x)-x$。给定最近 $m+1$ 个状态 $x^{k-m},\ldots,x^k$，选择仿射系数 $\alpha_i$ 满足 $\sum_i\alpha_i=1$，最小化仿射残差模型

$$
\tilde r=\sum_i\alpha_i r(x^i),\qquad
\bar x=\sum_i\alpha_i x^i.
$$

不受约束地最小化 $\|\tilde r\|$ 是普通 Anderson 模型，但 $\tilde r$ 一般并非 $r(\bar x)$。通常的 Anderson 候选实际为

$$
y_A=\sum_i\alpha_i F(x^i)=\bar x+\tilde r.
$$

它也一般不等于 $F(\bar x)$；两者之差正是 $\tilde r-r(\bar x)$。因此非线性中若仅由仿射模型的残差小，就断言真正固定点残差小，是将两个不同量混淆。

用第129章的差分矩阵 $D_k,Y_k$，依然可表示

$$
\bar x=x^k-D_k\gamma,\qquad
\tilde r=r(x^k)-Y_k\gamma,\qquad
y_A=x^k+r(x^k)-(D_k+Y_k)\gamma.
$$

只是 $Y_k$ 现在由实际残差的历史差构成，不再等于某个固定矩阵乘 $D_k$。这些差分表示来自仿射组合的代数恒等式，因此即使残差非线性也成立。

## 130.2 模型误差的二阶估计及大系数风险

设 $r$ 可微且其 Jacobian 在包含所有 $x^i$ 和 $\bar x$ 的凸邻域上为 $L$-Lipschitz（用欧氏诱导算子范数）。对每个状态，积分型 Taylor 公式给

$$
r(x^i)=r(\bar x)+Dr(\bar x)(x^i-\bar x)+e_i,\qquad
\|e_i\|\le\frac L2\|x^i-\bar x\|^2.
$$

例如余项为 $\int_0^1[Dr(\bar x+t(x^i-\bar x))-Dr(\bar x)](x^i-\bar x)dt$，其范数由积分 $Lt\|x^i-\bar x\|^2$ 控制。对这些等式按 $\alpha_i$ 求和，常数项因 $\sum\alpha_i=1$ 保留，线性项因 $\sum_i\alpha_i(x^i-\bar x)=0$ 消失，故

$$
\boxed{\|\tilde r-r(\bar x)\|
\le\frac L2\sum_i|\alpha_i|\|x^i-\bar x\|^2.}
$$

因此有二阶误差结构，但不能忽略系数绝对值或仿射外推的距离。近线性相关的历史差可能导致很大的正负系数相消，使 $\tilde r$ 很小却令右端很大。特别若 Jacobian 仅局部 Lipschitz，必须确保所有用于 Taylor 的线段在该邻域内；仿射包中的外推点不一定自动落在已有点的凸包里。

为了更直接地看出系数作用，设历史点都在某一中心 $z$ 的半径 $\rho$ 球内，且 $\sum_i|\alpha_i|\le M$。则 $\|\bar x-z\|\le \sum_i|\alpha_i|\|x^i-z\|\le M\rho$，所以各 $\|x^i-\bar x\|\le(1+M)\rho$，从而

$$
\|\tilde r-r(\bar x)\|\le\frac L2 M(1+M)^2\rho^2
$$

只要半径 $M\rho$ 的凸邻域内有同样的 Jacobian 界（$M\ge1$）。这展示了在有界系数假设下历史尺度越小，残差模型越精确。

## 130.3 正则化系数与约束最小二乘

一种常用的抑制大系数方法，是求岭正则化最小二乘

$$
\gamma_\lambda=\operatorname*{arg\,min}_{\gamma}
\{\|r(x^k)-Y_k\gamma\|^2+\lambda\|\gamma\|^2\},
\qquad \lambda>0.
$$

目标 Hessian $2(Y_k^\mathsf TY_k+\lambda I)$ 正定，故存在唯一最小点，并有

$$
\gamma_\lambda=(Y_k^\mathsf TY_k+\lambda I)^{-1}Y_k^\mathsf T r(x^k).
$$

由与 $\gamma=0$ 的目标值比较，得到两个直接界：

$$
\|r(x^k)-Y_k\gamma_\lambda\|\le\|r(x^k)\|,\qquad
\|\gamma_\lambda\|\le\|r(x^k)\|/\sqrt{\lambda}.
$$

每个历史差向量 $x^{i+1}-x^i$ 对仿射系数的绝对和最多贡献 $2|\gamma_i|$，另外当前状态原有系数一，所以

$$
\sum_i|\alpha_i|\le1+2\sum_{j=1}^m|\gamma_{\lambda,j}|
\le1+2\sqrt m\,\|r(x^k)\|/\sqrt{\lambda}.
$$

例如当 $r(x^k)\ne0$，选 $\lambda=\lambda_0\|r(x^k)\|^2$、固定 $\lambda_0>0$，即可让这个上界独立于残差大小（有限记忆 $m$ 固定时）。若残差已为零，可以直接停止，无需形成零岭系数。也可用显式约束最小二乘 $\min\|\tilde r\|$，约束 $\sum\alpha_i=1$、$\sum|\alpha_i|\le M$，其中 $M\ge1$。因可行集紧且包含只取当前状态的系数向量，存在最小点，其模型残差不超过当前真实残差。无论采用岭正则还是显式约束，这些操作改善的是预测模型的稳定性，不自动保证真实候选残差下降。

## 130.4 收缩映射下的实际残差验收

现假设 $F$ 是欧氏空间上的全局 $q$-收缩，其中 $0\le q<1$：

$$
\|F(x)-F(y)\|\le q\|x-y\|.
$$

由 Banach 不动点定理，有唯一固定点 $x^\star$。普通 Picard 候选 $y_P=F(x^k)$ 的真实残差满足

$$
\|r(y_P)\|=\|F(F(x^k))-F(x^k)\|
\le q\|F(x^k)-x^k\|=q\|r(x^k)\|.
$$

据此定义策略：先计算 Anderson 候选 $y_A$ 和基准 Picard 候选 $y_P$，评价两个真实残差；若 $\|r(y_A)\|\le\|r(y_P)\|$ 就接受 $y_A$，否则接受 $y_P$。若两个点相等可复用评价。残差为零时直接结束。该策略不需要知道 $q$ 的数值来作选择；但为了证明收敛必须有收缩假设。计算上测试 $r(y)$ 会涉及一次新 $F(y)$ 的评价，所以不是免费加速；接受点的 $F(y)$ 可在后续迭代缓存使用。

无论候选的历史系数及 Jacobian 模型误差如何，都由验收得到

$$
\|r(x^{k+1})\|\le\|r(y_P)\|\le q\|r(x^k)\|.
$$

因此 $\|r(x^k)\|\le q^k\|r(x^0)\|$。又由于 $F(x^\star)=x^\star$，

$$
(1-q)\|x-x^\star\|\le
\|x-F(x)\|=\|r(x)\|
\le(1+q)\|x-x^\star\|.
$$

左边由 $\|x-x^\star\|\le\|x-F(x)\|+\|F(x)-x^\star\|$ 得到，右边由相反的三角不等式方向直接得。于是

$$
\boxed{\|x^k-x^\star\|\le\frac{q^k}{1-q}\|r(x^0)\|.}
$$

且只要有已知的收缩常数 $q$，当前实际残差立即给后验误差证书 $\|r(x^k)\|/(1-q)$。此处保证的是残差和实际误差的全局线性界，不表示每一步的实际点误差单调下降，也不声称加速候选一定优于 Picard。

对于仿射收缩映射，$r(\bar x)=\tilde r$，且 $r(F(\bar x))=G r(\bar x)$；因历史模型最小化可使 $\|\tilde r\|\le\|r(x^k)\|$，所以 $\|r(y_A)\|\le q\|r(x^k)\|$。但这不必优于实际 Picard 候选 $\|G r(x^k)\|$，因为后者取决于残差方向。因此即使在线性收缩情形，严格比较实际残差的验收仍有意义。

## 130.5 何时加速步有更好局部速度

仍假设 $F$ 是 $q$-收缩。它使 $r=F-I$ 为 $(1+q)$-Lipschitz。令 $e=\tilde r-r(\bar x)$，则 $y_A=F(\bar x)+e$，故

$$
\begin{aligned}
\|r(y_A)\|
&\le \|r(F(\bar x))\|+(1+q)\|e\|\\
&\le q\|r(\bar x)\|+(1+q)\|e\|\\
&\le q\|\tilde r\|+(1+2q)\|e\|.
\end{aligned}
$$

结合第2节，得到含真正残差的候选上界

$$
\|r(y_A)\|\le
q\|\tilde r\|+\frac{(1+2q)L}{2}
\sum_i|\alpha_i|\|x^i-\bar x\|^2 .
$$

于是若在某个非零残差趋零的迭代序列中，选出的系数同时满足

$$
\|\tilde r\|=o(\|r(x^k)\|),\qquad
\sum_i|\alpha_i|\|x^i-\bar x\|^2=o(\|r(x^k)\|),
$$

则候选的真实残差是 $o(\|r(x^k)\|)$。上述可靠验收选择真实残差较小者，因此不论候选最终是否被接受，下一步实际残差也满足这一小量性质。由残差与真实误差的双侧比较，

$$
\frac{\|x^{k+1}-x^\star\|}{\|x^k-x^\star\|}
\le\frac{1+q}{1-q}
\frac{\|r(x^{k+1})\|}{\|r(x^k)\|}\longrightarrow0,
$$

即可在这些额外的、明确说明的条件下得到逐步超线性收敛。若某时刻残差为零，已有限终止，不需再取商。

这些条件不是普通有限记忆 Anderson 在任意收缩映射下必然满足的性质。正则化能控制第二式中的系数大小却未必使第一式为小量，历史尺度也可能不平衡。因此这个论证说明“加速什么时候可以成立”，而不是把经验加速提升为没有条件的全局超线性定理。

## 习题

<div data-mb-exercise="ch130-ex01">

对非线性 $F$ 导出历史差分模型及两个不同的候选 $\bar x+\tilde r$、$F(\bar x)$，推导 Jacobian Lipschitz 下的二阶模型误差。

</div>

<div data-mb-exercise="ch130-ex02">

分析岭正则化最小二乘的唯一解和系数界，证明系数绝对和的上界，并说明如何保证它在固定记忆下有界。

</div>

<div data-mb-exercise="ch130-ex03">

对全局收缩 $F$，证明实际残差验收的全局线性收敛与后验误差证书；说明为什么仅选择仿射模型残差更小的点并不足够。

</div>

<div data-mb-exercise="ch130-ex04">

推导候选真实残差的误差上界，证明当预测残差和 Taylor 模型误差均为当前真实残差的小量时，带验收迭代获得超线性收敛。

</div>

<div data-mb-exercise="ch130-ex05">

在仿射收缩情形证明模型无近似误差，比较 Anderson 与 Picard 的真实残差；给出一个模型残差虽精确最小化、但有限记忆下并不自动产生更好速度的例子。

</div>

[本章习题解答](SOLUTIONS.md#第一百三十章)
