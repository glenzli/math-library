# 第九十五章 随机 Kaczmarz 法、秩亏解选择与行抽样设计

高维线性方程组在每次完整矩阵乘法或分解的成本较高时，可以只读取一条方程并沿其法向修正当前近似解。随机 Kaczmarz 法将这种逐行投影组织成概率迭代，其误差不仅可以得到明确的均方几何率，还能在矩阵不满秩时准确说明所得的是哪一个解。本章从一次投影的平方距离恒等式开始，证明按行范数平方抽样的收敛率，再研究一般行抽样概率为何可能改善这一界。

## 95.1 行投影与解的选择

设实矩阵 $A\in\mathbb R^{m\times n}$，秩 $r>0$，第 $i$ 行写作 $a_i^T$（$a_i\in\mathbb R^n$）。考虑相容线性方程组

$$
Ax=b,\qquad b\in\operatorname{ran}A.
$$

令 $I=\{i:a_i\ne0\}$，零行必有相应 $b_i=0$，可省略。给定非零行 $i$，到超平面 $\{x:a_i^Tx=b_i\}$ 的 Euclidean 投影为

$$
P_i^b(x)=x+\frac{b_i-a_i^Tx}{\|a_i\|^2}a_i.
$$

因为所加方向与超平面垂直且新点满足方程，故确为最近点。引入松弛参数 $0<\omega<2$，迭代为

$$
x_{k+1}=x_k+\omega\frac{b_{i_k}-a_{i_k}^Tx_k}{\|a_{i_k}\|^2}a_{i_k}.
$$

$\omega=1$ 即正交投影；其他值为欠松弛或过松弛。每次增量属于行空间 $\mathcal R=\operatorname{ran}A^T=(\ker A)^\perp$，故 $x_k$ 在 $\ker A$ 上的投影始终与 $x_0$ 的投影相同。

令 $x^\dagger$ 为相容方程的唯一最小范数解，即 $x^\dagger=A^\dagger b\in\mathcal R$，通过奇异值分解定义 Moore–Penrose 逆 $A^\dagger$。所有解为 $x^\dagger+\ker A$。因此应把迭代比较目标选为

$$
x_*=x^\dagger+P_{\ker A}x_0.
$$

它是解集中离 $x_0$ 最近的点，并且所有误差 $e_k=x_k-x_*$ 都处于 $\mathcal R$。如果希望算法返回最小范数解，只需选取 $x_0\in\mathcal R$，例如 $x_0=0$。

## 95.2 精确一步误差恒等式

因为 $a_i^Tx_*=b_i$，取一次迭代的误差 $e=x_k-x_*$、$e^+=x_{k+1}-x_*$，有

$$
e^+=e-\omega Q_i e,\qquad
Q_i=\frac{a_i a_i^T}{\|a_i\|^2}.
$$

$Q_i$ 是到 $\operatorname{span}\{a_i\}$ 的正交投影，因此 $Q_i e$ 与 $(I-Q_i)e$ 正交。利用 $(I-\omega Q_i)e=(I-Q_i)e+(1-\omega)Q_i e$，

$$
\boxed{
\|e^+\|^2=\|e\|^2-\omega(2-\omega)\frac{|a_i^Te|^2}{\|a_i\|^2}.}
$$

每一步都不会增加到 $x_*$ 的距离，而且恰消去所选行上的残差能量的一部分。若 $\omega\notin[0,2]$，这一能量系数变负；对 $\omega=2$ 步骤相当于沿超平面反射，距离不减。因此 $0<\omega<2$ 的条件具有明确的几何意义。

令 $\mathcal F_k$ 为迭代开始时的全部查询历史，按给定非负概率 $(p_i)_{i\in I}$ 选择 $i_k$，即 $\mathbb P(i_k=i\mid\mathcal F_k)=p_i$，$\sum p_i=1$。一步恒等式给

$$
\mathbb E[\|e_{k+1}\|^2\mid\mathcal F_k]
=\|e_k\|^2-\omega(2-\omega)\langle S_p e_k,e_k\rangle,
\qquad S_p=\sum_{i\in I}p_i Q_i.
$$

$S_p$ 是半正定矩阵，保持 $\mathcal R$，在 $\mathcal R$ 的迹为1，因为每个 $Q_i$ 是秩一投影。若所有被正概率选到的行张成 $\mathcal R$，则 $S_p$ 在 $\mathcal R$ 上正定：非零向量不可能与这些行同时正交。

## 95.3 按行范数平方的概率与几何率

取

$$
p_i=\frac{\|a_i\|^2}{\|A\|_F^2},\qquad i\in I,
$$

其中 $\|A\|_F^2=\sum_i\|a_i\|^2$。这时

$$
S_p=\frac{A^TA}{\|A\|_F^2}.
$$

令 $\sigma_r>0$ 为 $A$ 最小非零奇异值。对 $e\in\mathcal R$，奇异值分解给 $\|Ae\|^2\ge\sigma_r^2\|e\|^2$。于是一阶条件递推为

$$
\mathbb E[\|e_{k+1}\|^2\mid\mathcal F_k]
\le\left(1-\omega(2-\omega)\frac{\sigma_r^2}{\|A\|_F^2}\right)\|e_k\|^2.
$$

**定理（随机 Kaczmarz 的均方收敛）。** 采用上述行范数平方概率，$0<\omega<2$ 时，

$$
\mathbb E\|x_k-x_*\|^2\le\theta^k\|x_0-x_*\|^2,\qquad
\theta=1-\omega(2-\omega)\frac{\sigma_r^2}{\|A\|_F^2}\in[0,1).
$$

同时 $x_k\to x_*$ 几乎处处。

**证明。** 均方估计由条件递推取期望并归纳。对任意 $\epsilon>0$，Markov 不等式使 $\sum_k\mathbb P(\|e_k\|>\epsilon)$ 被有限几何级数控制。由 Borel–Cantelli，几乎必然只有有限多次超出 $\epsilon$；再对 $\epsilon=1/n$ 取可数交即得收敛。若 $\theta=0$，则首次迭代后的误差均方为零，后续仍为零。证毕。

因为 $\omega(2-\omega)\le1$ 且等号在 $\omega=1$，在这个逐步均方下界的意义下正交投影的参数最优。此结论不等价于声称所有其他加速机制都不可能改善多步表现。

当实际能计算全残差时，由 $e_k\in\mathcal R$ 还得到确定性的后验距离证书

$$
\|x_k-x_*\|\le\|Ax_k-b\|/\sigma_r.
$$

它与均方先验率不同：后验关系逐路径成立，但需要一次全残差查询及最小非零奇异值的下界。均方率本身则只依赖实际逐行迭代预算。

## 95.4 一般行概率的最坏一步率优化

对一般固定行抽样分布 $p$，定义 $\lambda_p$ 为 $S_p$ 限制到行空间 $\mathcal R$ 时的最小特征值。由第95.2节，如果 $\lambda_p>0$，则

$$
\mathbb E\|e_k\|^2\le
[1-\omega(2-\omega)\lambda_p]^k\|e_0\|^2.
$$

并且此处的一步因子恰是行空间上单位向量最坏情形的精确值，因为 $S_p$ 的最小特征向量达到 Rayleigh 商最小值。若 $\lambda_p=0$，某些行空间方向完全未经所选行观测，一步不能保证严格收缩。

选择行概率的目标可以写成有限半正定优化：

$$
\max_{p,\tau}\ \tau,\qquad
p_i\ge0,\quad \sum_i p_i=1,\quad
S_p\succeq \tau I_{\mathcal R}.
$$

矩阵不等式在 $\mathcal R$ 上理解；选择任意正交基可将其写成 普通 $r\times r$ 半正定约束。可行概率族紧， $\lambda_p$ 是其连续函数（Rayleigh 商统一连续），所以最优值达到。由于 $S_p$ 在行空间上的迹为1，

$$
0\le\lambda_p\le1/r,
$$

等号在且仅在 $S_p$ 在 $\mathcal R$ 上为 $(1/r)I_{\mathcal R}$ 时成立。故寻找各向均匀的秩一投影混合正是追求最坏一步最优率的目标。

按行范数平方抽样不必最优。举例 $A=\operatorname{diag}(1,\kappa)$，$\kappa>1$。它的两行方向恰为两坐标轴，投影 $Q_1,Q_2$ 与 $\kappa$ 无关。范数平方概率为 $(1/(1+\kappa^2),\kappa^2/(1+\kappa^2))$，于是 $\lambda_p=1/(1+\kappa^2)$。但等概率抽样使 $S_p=I/2$，$\lambda_p=1/2$，明显更优。实际上相容方程将一条行整体乘非零常数不会改变其超平面、单行投影，却会改变范数平方概率。故行方向的几何和行缩放必须区分。

## 95.5 一个可精确求均方率的坐标模型

继续考虑对角矩阵 $A=\operatorname{diag}(d_1,\ldots,d_n)$，各 $d_i\ne0$。每次选择第 $i$ 行只会令该误差坐标乘以 $1-\omega$，其他坐标不变。因此固定概率抽样下

$$
\mathbb E e_{k+1,i}^2=
(1-\omega(2-\omega)p_i)\mathbb E e_{k,i}^2,
$$

从而得到精确表达

$$
\mathbb E\|e_k\|^2=\sum_{i=1}^n
(1-\omega(2-\omega)p_i)^k e_{0,i}^2.
$$

最坏单位初值的衰减因子由最小抽样概率决定，等概率选择最大化这个最小值。在一般行方向不正交的矩阵中各误差坐标不具有这种独立标量递推，但上一节的半正定描述仍给出精确的一步最坏因子。不能简单地把对角例子中的独立消去性质推广到任意行系统。

## 习题

<div data-mb-exercise="ch95-ex01">

证明随机行投影保持初值在核空间中的分量，并且 $x_*=A^\dagger b+P_{\ker A}x_0$ 是相容解集中与初值最近的点。

</div>
<div data-mb-exercise="ch95-ex02">

推导松弛 Kaczmarz 的精确一步平方误差恒等式及范数平方抽样均方率；说明怎样由均方率推出几乎处处收敛。

</div>
<div data-mb-exercise="ch95-ex03">

设 $A=\operatorname{diag}(1,2)$，初始误差 $(1,1)$，使用 $\omega=1$。分别计算范数平方抽样和等概率抽样下每次迭代的精确均方误差。

</div>
<div data-mb-exercise="ch95-ex04">

证明 $\lambda_p\le1/r$ 及等号条件，说明为什么优化行概率可以写成半正定规划，且最优概率存在。

</div>
<div data-mb-exercise="ch95-ex05">

设 $A$ 的两行依次为 $(1,0),(1,1)$。对第一行概率 $p$、第二行概率 $1-p$，计算 $S_p$ 的最小特征值并求使它最大的 $p$。将结果与范数平方抽样比较。

</div>

[本章习题解答](SOLUTIONS.md#第九十五章)
