# 第一百二十八章　Hermitian Lanczos 与矩匹配

任意矩阵的 Arnoldi 正交化通常需要将新向量与以前所有基向量逐一比较。如果矩阵是 Hermitian，压缩矩阵必须同时满足自伴性和 Hessenberg 结构，从而只能在主对角线与相邻两条对角线上出现非零项。这使逐次构造的递推式变成三项递推，即 Lanczos 过程。本章证明这种特殊的正交化结构及其 Ritz 残差公式，并进一步说明一个 $k$ 阶压缩矩阵可以精确恢复原矩阵相对于初值的前 $2k$ 个标量矩。

## 128.1 三项式为何足够

令 $A=A^*\in\mathbb C^{n\times n}$，$b\ne0$。沿用上一章的正交基 $Q_k=(q_1,\ldots,q_k)$，取 $q_1=b/\|b\|$。记
$$
\alpha_j=q_j^*Aq_j\in\mathbb R,\qquad
\beta_j=h_{j+1,j}\ge0
$$
（终止步的 $\beta_s=0$），并令 $\beta_0=0$、$q_0=0$。

**定理 128.1。** Hermitian 情形的 Arnoldi 过程在精确算术下简化为
$$
\begin{aligned}
w_j&=Aq_j-\beta_{j-1}q_{j-1}-\alpha_j q_j,\\
\beta_j&=\|w_j\|,\qquad q_{j+1}=w_j/\beta_j\quad(\beta_j>0).
\end{aligned}
\tag{128.1}
$$
当 $\beta_j=0$ 时停止。对所有 $1\le k\le s$，压缩矩阵为实对称三对角矩阵
$$
T_k=Q_k^*AQ_k=
\begin{pmatrix}
\alpha_1&\beta_1&&\\
\beta_1&\alpha_2&\ddots&\\
&\ddots&\ddots&\beta_{k-1}\\
&&\beta_{k-1}&\alpha_k
\end{pmatrix}.
\tag{128.2}
$$

**证明。** 由上一章的构造，$H_k=Q_k^*AQ_k$ 是上 Hessenberg 矩阵。$A$ 自伴使 $H_k$ 也自伴，因此已知主对角线下第二条及以下均为零，再取伴随便知主对角线上第二条及以上也全为零。故仅可能保留三条对角线。其主对角元为实数 $\alpha_j$，次对角元素是 Arnoldi 中取范数后的非负实数 $\beta_j$，相应上对角元素是这些数的共轭，仍为 $\beta_j$。

因此正交化时对 $i<j-1$ 的系数 $q_i^*Aq_j$ 均为零，而 $i=j-1$ 的系数为 $\beta_{j-1}$，$i=j$ 的系数为 $\alpha_j$。把这些项代入 Arnoldi 的正交化公式，即得 (128.1)，并得到 (128.2) 的三对角矩阵。$\square$

该定理是在精确算术下的结论。在有限精度计算中，递推过程中舍入误差可能导致较早的基向量不再完全正交；不能仅从三项递推的精确数学式推断实际计算中正交性始终精确保持。必要时须额外检查基矩阵的正交性。

## 128.2 Ritz 值的残差与谱邻近证书

若 $k<s$，从上一章的 Arnoldi 分解得到
$$
AQ_k=Q_kT_k+\beta_k q_{k+1}e_k^*.
\tag{128.3}
$$
若 $T_ky=\theta y$、$\|y\|=1$，则 $\theta$ 为实数，且 $x=Q_ky$ 是原空间中的单位向量。相应残差恰为
$$
\|Ax-\theta x\|=\beta_k|e_k^*y|.
\tag{128.4}
$$
当 $k=s$ 时，$AQ_s=Q_sT_s$，故压缩矩阵的特征对对应原矩阵在这个不变空间内的精确特征对。

由于 $A$ 是 Hermitian，这里还可得到真实谱邻近证书。取正交归一特征基 $u_i$，对应特征值 $\lambda_i$，并展开单位向量 $x$，则
$$
\beta_k^2|e_k^*y|^2
=\sum_{i=1}^n|\lambda_i-\theta|^2|u_i^*x|^2
\ge\min_i|\lambda_i-\theta|^2.
$$
因此存在至少一个真实特征值处于区间
$$
[\theta-\beta_k|e_k^*y|,\ \theta+\beta_k|e_k^*y|].
$$
这和一般 Arnoldi 压缩不同，本处进一步从方程残差得到谱的距离界，原因在于原矩阵具有正交归一特征基。

## 128.3 前若干矩的精确匹配

对每个非负整数 $p$ 定义相对于初始单位向量的标量矩
$$
m_p=q_1^*A^p q_1.
$$
这是一个实数；例如 $m_0=1$，$m_1$ 是初始 Rayleigh 商，$m_2=\|Aq_1\|^2$。若 $A$ 的特征分解为 $A=\sum_i\lambda_i u_iu_i^*$，则 $m_p=\sum_i |u_i^*q_1|^2\lambda_i^p$。这些矩是带有非负权重的谱点幂和。

**定理 128.2（Lanczos 矩匹配）。** 对任意 $1\le k\le s$，有
$$
q_1^*A^p q_1=e_1^*T_k^p e_1
\qquad(0\le p\le 2k-1),
\tag{128.5}
$$
其中 $e_1$ 为 $\mathbb C^k$ 的第一标准向量。当 $k=s$ 时等式对所有非负整数 $p$ 成立。

**证明。** 由上一章的多项式精确表示，对每个 $0\le j\le k-1$，
$$
A^jq_1=Q_kT_k^je_1.
\tag{128.6}
$$
若 $p=2j$ 为偶数且 $p\le2k-1$，则 $j\le k-1$。由 $A,T_k$ 自伴及 $Q_k$ 等距，
$$
q_1^*A^{2j}q_1
=\|A^jq_1\|^2
=\|T_k^je_1\|^2=e_1^*T_k^{2j}e_1.
$$
若 $p=2j+1$ 为奇数且 $p\le2k-1$，仍有 $j\le k-1$，故
$$
\begin{aligned}
q_1^*A^{2j+1}q_1
&=(A^jq_1)^*A(A^jq_1)\\
&=(T_k^je_1)^*Q_k^*AQ_k(T_k^je_1)
=e_1^*T_k^{2j+1}e_1.
\end{aligned}
$$
这样覆盖了给定范围中的所有整数 $p$。在 $k=s$ 时子空间不变，(128.6) 可以延伸到任意次数，故矩等式也不限次数。$\square$

这说明对任意次数不超过 $2k-1$ 的多项式 $f$，有精确的标量恒等式
$$
q_1^*f(A)q_1=e_1^*f(T_k)e_1.
\tag{128.7}
$$
它比一般 Arnoldi 的向量多项式公式覆盖更多次数；另一方面，它只给出相对于 $q_1$ 的标量二次型，而不是说明整个高次矩阵多项式向量都可被精确恢复。

## 128.4 小型三对角矩阵的求积解释

设 $T_k=Y\operatorname{diag}(\theta_1,\ldots,\theta_k)Y^*$，其中 $Y$ 酉，其列为 $y_i$。则对所有多项式 $f$，
$$
e_1^*f(T_k)e_1
=\sum_{i=1}^k\omega_i f(\theta_i),\qquad
\omega_i=|y_i^*e_1|^2\ge0,\quad \sum_i\omega_i=1.
$$
结合 (128.7)，这给出对次数至多 $2k-1$ 的多项式精确的谱点加权公式。若 $k>1$ 且 $k\le s$，内部次对角元 $\beta_1,\ldots,\beta_{k-1}$ 均严格为正，则每个特征向量 $y$ 的首项不可能为零：若首项为零，第一行特征方程迫使第二项为零，再逐行归纳使全部项为零。因此每个 $\omega_i$ 实际严格为正。对于 $k=1$，唯一权重自然为一。

这种矩匹配解释了 Lanczos 压缩和高斯求积之间的联系：数学上用一个较小的三对角矩阵去匹配一个原有谱分布的低阶矩，无需显式求出原矩阵的全部谱点。精确范围一般不能随意扩展到 $2k$ 次，因为超出此次数后可能出现从已生成空间继续增长的方向。

## 习题

<div data-mb-exercise="ch128-ex01">

**128.1** 对 $A=\begin{pmatrix}2&1\\1&2\end{pmatrix}$、$q_1=e_1$，写出两步 Lanczos 递推中的 $\alpha_j,\beta_j,q_j$ 和 $T_2$，并验证终止时的精确压缩关系。

</div>

<div data-mb-exercise="ch128-ex02">

**128.2** 设 $A=\operatorname{diag}(1,3)$ 且 $q_1=(1,1)^{\mathsf T}/\sqrt2$。计算 $T_1$、$\beta_1$、对应 Ritz 残差及由它得到的谱邻近区间。

</div>

<div data-mb-exercise="ch128-ex03">

**128.3** 沿用习题 128.2 的矩阵和初值，计算矩 $m_0,m_1,m_2$，比较一阶压缩 $T_1$ 所生成的矩，说明矩匹配次数为何一般不能从 $2k-1$ 扩大到 $2k$。

</div>

<div data-mb-exercise="ch128-ex04">

**128.4** 取 $A=\operatorname{diag}(1,2,3)$、$q_1=(1,1,1)^{\mathsf T}/\sqrt3$。计算前两个 Lanczos 向量、$T_2$ 与 $\beta_2$，直接比较 $m_2,m_3$ 和压缩矩。

</div>

<div data-mb-exercise="ch128-ex05">

**128.5** 假设一个 $k$ 阶 Lanczos 三对角压缩的内部次对角元均正。证明其每个特征值的特征空间维数至多为一，并据此解释所有特征值为何互异、对应权重为何为正。

</div>
