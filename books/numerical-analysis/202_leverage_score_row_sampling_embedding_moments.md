# 第二百零二章 杠杆分数抽行：保留少数关键数据行的概率界

Gaussian 草图把每一个输出坐标都构造成原行的随机线性组合，几何性质容易分析，但对极大且稀疏的数据矩阵，直接抽取部分并调整权重的原行可能更省计算和存储。若一些行承载了大部分列空间能量，均匀抽行就可能频繁遗漏关键信息。杠杆分数采样依照这些行在目标子空间中的几何权重分配抽样概率，能够消除对极端高能量行的不必要低估。

## 202.1 正交子空间的行杠杆分数

设固定 $d$ 维子空间 $\mathcal W\subset\mathbb R^m$（$1\le d\le m$），其标准正交基矩阵为 $Q\in\mathbb R^{m\times d}$。以列向量 $q_i\in\mathbb R^d$ 表示 $Q$ 的第 $i$ 行转置，即 $q_i=Q^Te_i$。定义

$$
\ell_i=\|q_i\|_2^2=e_i^TQQ^Te_i .
$$

因为 $QQ^T$ 是正交投影，$0\le\ell_i\le1$，且

$$
\sum_{i=1}^m\ell_i=\operatorname{tr}(Q^TQ)=d .
$$

这组数称为杠杆分数，是目标子空间在各原坐标方向上的能量分配。$Q$ 换为任何同空间的另一标准正交基时，投影 $QQ^T$ 不变，故杠杆分数不依赖选基。

在抽行算法中，选择 $p_i\ge0,\sum_i p_i=1$，并要求 $\ell_i>0$ 的位置均有 $p_i>0$。独立抽取 $s\ge1$ 个行下标 $I_1,\ldots,I_s$，第 $j$ 个下标取 $i$ 的概率为 $p_i$。构造抽样矩阵 $S$，其第 $j$ 行为 $e_{I_j}^T/\sqrt{s p_{I_j}}$。若某些 $p_i=0$，这些行永不会被抽中（且其杠杆分数必须为0）。允许重复抽取同一行；独立有放回是下面二阶矩证明的条件之一。

## 202.2 Gram 矩阵的无偏性与二阶矩

令 $X_j=q_{I_j}q_{I_j}^T/p_{I_j}$，则

$$
Q^TS^TSQ=\frac1s\sum_{j=1}^s X_j .
$$

因为每个 $\ell_i=0$ 的位置都有 $q_i=0$，

$$
\mathbb E X_j=\sum_{i:p_i>0} p_i\frac{q_iq_i^T}{p_i}
=\sum_i q_iq_i^T=I_d .
$$

但无偏性并不代表每一次抽样都保持范数。利用独立性与居中矩阵均值为0，

$$
\begin{aligned}
\mathbb E\|Q^TS^TSQ-I_d\|_F^2
&=\frac1s\mathbb E\|X_1-I_d\|_F^2\\
&=\frac1s\left(\sum_{i:p_i>0}\frac{\ell_i^2}{p_i}-d\right).
\end{aligned}
$$

其中交叉内积的期望为0；最后一步用秩一矩阵 $\|q_iq_i^T\|_F^2=\|q_i\|_2^4$ 与 $\operatorname{tr}\mathbb E X_1=d$。这是一条精确二阶矩公式，并非只给一个渐近量级。

**定理（杠杆分数抽样的二阶矩嵌入界）。** 若 $p_i\ge\gamma\ell_i/d$ 对所有 $i$ 成立（固定 $0<\gamma\le1$），则

$$
\mathbb E\|Q^TS^TSQ-I_d\|_F^2\le\frac1s(d^2/\gamma-d).
$$

且对任意 $\epsilon>0$，有

$$
\Pr\{\|Q^TS^TSQ-I_d\|_2>\epsilon\}
\le\min\left(1,\frac{d^2/\gamma-d}{s\epsilon^2}\right).
$$

**证明。** 对正杠杆分数的项 $\ell_i^2/p_i\le d\ell_i/\gamma$，求和得 $\sum_i\ell_i^2/p_i\le d^2/\gamma$。再利用谱范数不超过 Frobenius 范数，对后者的平方应用 Markov 不等式。证毕。

当 $0<\epsilon<1$ 且希望失败概率不超过 $\eta>0$，可以取 $s\ge(d^2/\gamma-d)/(\eta\epsilon^2)$ 且 $s\ge1$。这只是二阶矩配合 Markov 得到的可证充分预算，依赖维数平方，不能声称比高斯连续草图的网络浓缩上界更优。实际抽行成本与存储可能更低；要获得更紧的抽样数量理论，需要额外的矩阵浓缩估计。

## 202.3 杠杆概率为什么优于均匀抽取的代理界

当取 $p_i=\ell_i/d$（零杠杆分数的位置不抽），有 $\sum_i\ell_i^2/p_i=d^2$。实际上这个概率选择恰好最小化第二节的二阶矩代理：由 Cauchy–Schwarz，

$$
d^2=\left(\sum_{i:p_i>0}\frac{\ell_i}{\sqrt{p_i}}\sqrt{p_i}\right)^2
\le\left(\sum_{i:p_i>0}\frac{\ell_i^2}{p_i}\right)\sum_{i:p_i>0}p_i
=\sum_{i:p_i>0}\frac{\ell_i^2}{p_i}.
$$

等号可由 $p_i\propto\ell_i$ 取得。若权重给了杠杆为0的位置反而可能增大代理界。对于 $d=1$，精确杠杆采样时该二阶矩恰为0，乃至每一次抽样本身就保持一维子空间的范数。

若使用均匀抽样 $p_i=1/m$，令相干性 $\mu=m\ell_{\max}/d$，则 $m\sum_i\ell_i^2\le m\ell_{\max}d=\mu d^2$。于是同样的 Markov 分析只给 $(\mu d^2-d)/(s\epsilon^2)$，高相干子空间具有更大的代理风险。例取 $d=1,Q=e_1$，若按均匀概率抽行，就以 $(1-1/m)^s$ 的概率完全漏掉第一行，此时 $SQ=0$，没有任何 $\epsilon<1$ 的嵌入保证。杠杆采样却总选择第一行，一维范数被精确保持。这里“高能量行”具体指已给定子空间的杠杆，而不一定是原始矩阵行的 Euclidean 长度。

## 202.4 用近似杠杆分数引出预条件与草图拟合

若原目标空间是满列秩矩阵 $A$ 的列空间，记 $a_i^T$ 为 $A$ 的第 $i$ 行，可取标准正交列空间基 $Q=A(A^TA)^{-1/2}$，故

$$
\ell_i=a_i^T(A^TA)^{-1}a_i .
$$

若已有第201章的嵌入草图三角因子 $R$，并认证

$$
(1-\epsilon)A^TA\preceq R^TR\preceq(1+\epsilon)A^TA,
$$

则用正定矩阵逆序性质（从合同变换化到 $I$ 后逐特征值求倒数可证），可获得近似杠杆权重

$$
\widehat\ell_i=\|a_i^TR^{-1}\|_2^2
\in[\ell_i/(1+\epsilon),\ell_i/(1-\epsilon)].
$$

因为 $\sum_i\widehat\ell_i\le d/(1-\epsilon)$，归一化 $p_i=\widehat\ell_i/\sum_j\widehat\ell_j$ 后得到

$$
p_i\ge\frac{1-\epsilon}{1+\epsilon}\frac{\ell_i}{d}.
$$

这说明只需取得一定相对质量的近似杠杆权重，仍可用第202.2节的 $\gamma=(1-\epsilon)/(1+\epsilon)$ 定量分析抽行；不必追求逐行精确计算昂贵的原 Gram 逆。计算近似权重自身的误差也必须在概率分析前纳入已核验的比例界。

若随后要用抽行草图直接解有右端的非一致最小二乘，需要对包含右端的残差空间 $\operatorname{ran}[A,b]$ 做上述杠杆与概率认证；只在 $\operatorname{ran}A$ 抽样并不足以保证拟合误差，见第200章。若抽行用于第201章的右预条件，而实际迭代仍使用原 $A,b$，则保留 $\operatorname{ran}A$ 的几何已经足够。

## 习题

<div data-mb-exercise="ch202-ex01">

取 $Q=[(1,1,0)^T/\sqrt2,e_3]$。计算其杠杆分数、最优杠杆抽样概率及二阶矩公式。与均匀抽样情况比较。

</div>

<div data-mb-exercise="ch202-ex02">

令 $Q=e_1\in\mathbb R^{100\times1}$，均匀有放回抽取50行。计算完全漏掉关键方向的概率并与精确杠杆抽样比较。

</div>

<div data-mb-exercise="ch202-ex03">

若用于近似杠杆权重的三角因子嵌入误差 $\epsilon=0.1$，目标子空间维数 $d=5$，随后抽取1000行。计算可证比例 $\gamma$ 与第202.2节针对谱误差阈值0.2的失败概率上界。

</div>

<div data-mb-exercise="ch202-ex04">

严格证明在所有满足正杠杆位置概率正的概率分布中，$\sum_{i:p_i>0}\ell_i^2/p_i$ 的最小值为 $d^2$，并说明为何零杠杆位置的抽样概率在等号情形必须为零。

</div>

<div data-mb-exercise="ch202-ex05">

取 $A=(1,1)^T\in\mathbb R^{2\times1}$、$b=(0,2)^T$。用针对 $\operatorname{ran}A$ 的精确杠杆概率只抽一行。验证任意采样结果都在 $\operatorname{ran}A$ 上精确保范，但计算所得草图最小二乘解与原最优拟合残差并不一致。

</div>

[本章习题解答](SOLUTIONS.md#第二百零二章)
