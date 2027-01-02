# 第一百二十八章　Hermitian 矩阵的 Lanczos 三项递推与矩匹配

一般 Arnoldi 过程需将每步新向量对已有全部基向量正交化。若原矩阵为 Hermitian 矩阵，则其 Arnoldi 压缩矩阵同时为自伴矩阵与上 Hessenberg 矩阵，因而为三对角矩阵。相应的正交化简化为三项递推，即 Lanczos 过程。本章建立三项递推及 Ritz 残差公式，并证明一个 $k$ 阶压缩矩阵精确匹配原矩阵相对于初始单位向量的前 $2k$ 个标量矩（从零阶起计）。

## 128.1 三项递推与三对角压缩

令 $A=A^*\in\mathbb C^{n\times n}$，$b\ne0$。沿用上一章的正交基 $Q_k=(q_1,\ldots,q_k)$，取 $q_1=b/\|b\|$。记
$$
\alpha_j=q_j^*Aq_j\in\mathbb R,\qquad
\beta_j=h_{j+1,j}\ge0
$$
（终止步的 $\beta_s=0$），并令 $\beta_0=0$、$q_0=0$。

**定理 128.1（Hermitian Lanczos 三项递推）。** Hermitian 情形的 Arnoldi 过程在精确算术下简化为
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

**证明。** 由上一章的构造，$H_k=Q_k^*AQ_k$ 是上 Hessenberg 矩阵。$A$ 自伴使 $H_k$ 也自伴，因此主对角线下第二条及更低的对角线元素均为零，由自伴性知主对角线上第二条及更高的对角线元素也为零。故非零元限于三条对角线。其主对角元为实数 $\alpha_j$，次对角元素为 Arnoldi 正交化所得非负实数 $\beta_j$，相应上对角元素是这些数的共轭，仍为 $\beta_j$。

因此正交化时对 $i<j-1$ 的系数 $q_i^*Aq_j$ 均为零，而 $i=j-1$ 的系数为 $\beta_{j-1}$，$i=j$ 的系数为 $\alpha_j$。将这些系数代入 Arnoldi 的正交化公式，即得 (128.1)，并得到 (128.2) 的三对角矩阵。$\square$

该结论以精确算术为前提。在有限精度计算中，递推过程中舍入误差可能使基向量组失去正交性；精确三项递推的正交性质并不自动适用于浮点计算。实际计算须适当检查基矩阵的正交性。

## 128.2 Ritz 特征对残差及谱距离估计

若 $k<s$，从上一章的 Arnoldi 分解得到
$$
AQ_k=Q_kT_k+\beta_k q_{k+1}e_k^*.
\tag{128.3}
$$
若 $T_ky=\theta y$、$\|y\|=1$，则 $\theta$ 为实数，且 $x=Q_ky$ 是原空间中的单位向量。相应残差范数为
$$
\|Ax-\theta x\|=\beta_k|e_k^*y|.
\tag{128.4}
$$
当 $k=s$ 时，$AQ_s=Q_sT_s$，故压缩矩阵的特征对对应原矩阵在这个不变空间内的精确特征对。

由于 $A$ 是 Hermitian，下述估计给出 Ritz 值到真实谱的距离界。取正交归一特征基 $u_i$，对应特征值 $\lambda_i$，将单位向量 $x$ 按该基展开，则
$$
\beta_k^2|e_k^*y|^2
=\sum_{i=1}^n|\lambda_i-\theta|^2|u_i^*x|^2
\ge\min_i|\lambda_i-\theta|^2.
$$
因此至少存在一个真实特征值属于区间
$$
[\theta-\beta_k|e_k^*y|,\ \theta+\beta_k|e_k^*y|].
$$
与一般非正规矩阵不同，该距离估计利用了 Hermitian 矩阵的正交谱分解。

## 128.3 Lanczos 压缩的矩匹配定理

对每个非负整数 $p$ 定义相对于初始单位向量的标量矩
$$
m_p=q_1^*A^p q_1.
$$
该矩为实数；例如 $m_0=1$，$m_1$ 是初始 Rayleigh 商，$m_2=\|Aq_1\|^2$。若 $A$ 的特征分解为 $A=\sum_i\lambda_i u_iu_i^*$，则 $m_p=\sum_i |u_i^*q_1|^2\lambda_i^p$。由此可见，这些矩为谱点的非负加权幂和。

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
故等式对给定范围内所有整数 $p$ 成立。在 $k=s$ 时子空间不变，(128.6) 可推广至任意非负整数次数，故矩等式对所有非负整数次数成立。$\square$

由线性性可知对任意次数不超过 $2k-1$ 的多项式 $f$，有精确的标量恒等式
$$
q_1^*f(A)q_1=e_1^*f(T_k)e_1.
\tag{128.7}
$$
该式的适用次数高于一般 Arnoldi 向量多项式公式，但仅给出相对于 $q_1$ 的标量二次型，不能据此推出相应高次矩阵多项式的向量表示。

## 128.4 谱测度与高斯求积

设 $T_k=Y\operatorname{diag}(\theta_1,\ldots,\theta_k)Y^*$，其中 $Y$ 酉，其列为 $y_i$。则对所有多项式 $f$，
$$
e_1^*f(T_k)e_1
=\sum_{i=1}^k\omega_i f(\theta_i),\qquad
\omega_i=|y_i^*e_1|^2\ge0,\quad \sum_i\omega_i=1.
$$
结合 (128.7)，这给出对次数至多 $2k-1$ 的多项式精确的谱点加权公式。若 $k>1$ 且 $k\le s$，内部次对角元 $\beta_1,\ldots,\beta_{k-1}$ 均严格为正，则每个特征向量 $y$ 的首坐标非零：若首项为零，第一行特征方程迫使第二坐标为零，再由各行方程逐次推出所有坐标为零。因此每个 $\omega_i$ 严格为正。对于 $k=1$，唯一权重为一。

上述矩匹配是 Lanczos 压缩与高斯求积的联系：由三对角压缩的谱及权重构造关于原谱测度的低阶精确求积公式，而无须显式计算原矩阵的全部特征值。实际上，若 $k<s$，则将 (128.3) 作用于 $T_k^{k-1}e_1$ 并利用 (128.6)，得到 $A^kq_1=Q_kT_k^ke_1+\beta_kq_{k+1}(e_k^*T_k^{k-1}e_1)$。两个分量互相正交；三对角结构使 $e_k^*T_k^{k-1}e_1=\prod_{j=1}^{k-1}\beta_j$（$k=1$ 时空积为一），因为从第一坐标到第 $k$ 坐标需要恰好 $k-1$ 次相邻坐标递增。由此 $m_{2k}-e_1^*T_k^{2k}e_1=(\prod_{j=1}^k\beta_j)^2>0$。因此终止前矩匹配的次数上界 $2k-1$ 恰为对所有多项式成立的最大保证；终止后则匹配所有阶矩。

![独立三点谱测度例：原谱点 −2、0、2 的权重分别为1/4、1/2、1/4；二阶Lanczos压缩的谱点 −√2、√2 各具权重1/2。两组零至三阶矩均为1、0、2、0；原谱第四阶矩为8，压缩谱第四阶矩为4。](assets/lanczos-spectral-measure-moments.svg)

图 128.1　取实对称对角矩阵的谱点为 −2、0、2，初始单位向量坐标为 (1/2,1/√2,1/2)，二阶压缩的主对角元为零、次对角元为 √2。其谱权重与原谱不同，但零至三阶矩精确一致；第四阶矩的差为4，恰为两个 Lanczos 次对角系数之积的平方。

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
