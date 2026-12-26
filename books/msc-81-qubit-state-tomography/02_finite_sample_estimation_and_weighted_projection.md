# 第二章　有限样本估计与带权投影

在三轴测量中，若每轴只测一次，一个计数结果可以让三个估计坐标都等于 $1$。这三个数分别都是合法的二结果读数，合在一起却落在 Bloch 球外。真实态仍然在球内，问题来自把独立有限样本的频率直接当作精确概率。

本章先计算这种线性估计的平均值与方差，再对球外的结果给出带权平方损失下的唯一解。最后用同一份虚构频数比较平方损失和二项似然，说明约束相同也可能得到不同估计。

## 2.1 三轴线性估计的方差

假定有许多独立同态的副本，在坐标轴 $i\in\{x,y,z\}$ 上各取 $N_i\ge1$ 个副本。不同轴的批次相互独立。把每次结果记为 $Y_{ik}\in\{+1,-1\}$，其中 $1\le k\le N_i$，正结果次数为 $n_{i,+}$。第一章给 $\mathbb E Y_{ik}=r_i$ 且 $\mathbb E Y_{ik}^2=1$。定义
$$
\widehat r_i=\frac1{N_i}\sum_{k=1}^{N_i}Y_{ik}
             =\frac{2n_{i,+}}{N_i}-1,\qquad
\widehat\rho_{\mathrm{lin}}=\tfrac12(I+\widehat r\cdot\sigma).
$$

**命题 2.1（有限样本的一阶与二阶量）。** 三轴线性估计满足
$$
\mathbb E\widehat r_i=r_i,\qquad
\operatorname{Var}(\widehat r_i)=\frac{1-r_i^2}{N_i},\qquad
\operatorname{Cov}(\widehat r_i,\widehat r_j)=0\quad (i\ne j).
$$
并且
$$
\mathbb E\|\widehat r-r\|^2=\sum_i\frac{1-r_i^2}{N_i},\qquad
\mathbb E\|\widehat\rho_{\mathrm{lin}}-\rho\|_F^2
=\tfrac12\sum_i\frac{1-r_i^2}{N_i}.
$$
$\|B\|_F^2=\operatorname{Tr}(B^\dagger B)$ 是 Frobenius 范数的平方。

**证明。** 每个读数的期望和方差分别是 $r_i$、$1-r_i^2$。独立求和后再除以 $N_i$，给出样本平均的期望与方差。不同批次的独立性给零交叉协方差。欧氏平方误差等于三个分量误差平方之和。对于矩阵误差，利用 Pauli 矩阵的迹内积，
$$
\left\|\tfrac12\sum_i(\widehat r_i-r_i)\sigma_i\right\|_F^2
=\tfrac12\|\widehat r-r\|^2 .
$$
取期望即得结论。$\square$

例如真实态是 $r=0$，而每轴只测一个副本。无论三次测量得到怎样的正负组合，$\widehat r$ 都是立方体的一个角，$|\widehat r|=\sqrt3$，最小矩阵特征值 $(1-\sqrt3)/2<0$。所以一个无偏估计量在每次使用时都可能给出球外数据，此例甚至每次都会如此。

## 2.2 带权平方损失的球约束

给定事先指定的权重 $w_x,w_y,w_z>0$。在 Bloch 球 $\mathcal B=\{s\in\mathbb R^3:|s|\le1\}$ 内选择估计 $s$，使
$$
L(s)=\tfrac12\sum_i w_i(s_i-\widehat r_i)^2
$$
最小。权重表示三个方向的平方误差在拟合中各占多少。这一定义也适用于按各轴样本数分配权重的情况。

**命题 2.2（唯一的带权投影）。** 若 $\widehat r\in\mathcal B$，最优解是 $\widehat r$。否则最优解在球面上，形如
$$
s_i=\frac{w_i}{w_i+\lambda}\widehat r_i,\qquad
\sum_i\left(\frac{w_i}{w_i+\lambda}\widehat r_i\right)^2=1
$$
且 $\lambda>0$ 唯一。权重相同时，这化为径向投影 $s=\widehat r/|\widehat r|$。

**证明。** 球内的 $\widehat r$ 本身使损失为零，权重正保证唯一。球外时，将给出的平方和看成 $\lambda$ 的函数。它连续，从 $|\widehat r|^2>1$ 开始严格下降至零，因为至少有一个坐标 $\widehat r_i\ne0$。故有且只有一个正 $\lambda$ 使球面方程成立。令此向量为 $s^*$，它满足 $w_i(s_i^*-\widehat r_i)=-\lambda s_i^*$。对任意 $s\in\mathcal B$，
$$
L(s)-L(s^*)=\tfrac12\sum_i w_i(s_i-s_i^*)^2
-\lambda\,s^*\cdot(s-s^*) .
$$
由于 $|s^*|=1$、$|s|\le1$，$s^*\cdot(s-s^*)\le0$。所以损失差非负，且只有 $s=s^*$ 时才为零。权重相同使各分量乘相同系数，模长条件给径向投影。$\square$

用虚构频数 $(n_{x,+},N_x)=(9,10)$、$(n_{y,+},N_y)=(5,5)$、$(n_{z,+},N_z)=(1,2)$，得 $\widehat r=(4/5,1,0)$。取权重 $(3,4,1)$，代入 $\lambda=1$ 得 $s=(3/5,4/5,0)$，恰在球面上。两个非零坐标分别乘 $3/4$ 与 $4/5$，所以带权解通常会改变方向。

## 2.3 平方损失与二项对数似然

同一组频数也可按二项抽样模型拟合。给候选物理态 $s$，忽略与 $s$ 无关的常数，其对数似然为
$$
\ell(s)=\sum_i\left[
 n_{i,+}\log\left(\tfrac{1+s_i}{2}\right)
 +(N_i-n_{i,+})\log\left(\tfrac{1-s_i}{2}\right)\right].
$$
计数为零的项取零。若一个结果有正计数，而候选态给该结果零概率，对数似然为负无穷。最大似然估计在球内最大化这一个函数，命题 2.2 则最小化指定的二次损失。在所有坐标严格介于 $-1$ 与 $1$ 时，
$$
\partial_{s_i}\ell(s)=\frac{N_i(\widehat r_i-s_i)}{1-s_i^2}.
$$
与平方损失相比，各坐标的似然梯度还有一个随候选态改变的分母。习题 2.5 用球面上的切向变化验证，二者的最优点可以不同。施加球约束也会改变估计量的期望，故线性估计的无偏性不能直接移给投影后的估计。

## 练习

<div data-mb-exercise="qubit-shot-three-axis-error">

**练习 2.1.** 对真实 $r=(1/2,-1/2,0)$ 与样本量 $(N_x,N_y,N_z)=(12,12,4)$，求三坐标方差、Bloch 向量的均方误差及矩阵的 Frobenius 均方误差。

</div>

<div data-mb-exercise="qubit-shot-two-trials-per-axis">

**练习 2.2.** 对真实 $r=0$，每轴独立测量两次。求线性估计不在 Bloch 球内的概率，并分别求线性估计与等权投影估计的欧氏均方误差。

</div>

<div data-mb-exercise="qubit-shot-projection-bias">

**练习 2.3.** 对真实纯态 $r=(0,0,1)$，每轴独立测一次。求等权投影后向量的期望，由此判断投影是否保持无偏。

</div>

<div data-mb-exercise="qubit-shot-weighted-projection-risk">

**练习 2.4.** 令 $s^*$ 是命题 2.2 的投影，真实态为任意 $r\in\mathcal B$。证明逐样本有 $\sum_iw_i(s_i^*-r_i)^2\le\sum_iw_i(\widehat r_i-r_i)^2$。指出投影在球外时，证明中的哪一项由球几何控制。

</div>

<div data-mb-exercise="qubit-shot-likelihood-tangent-counterexample">

**练习 2.5.** 取各轴样本量均为 $4$，正结果次数为 $(4,3,2)$。求等权平方损失的物理态估计。在该估计点检查对数似然梯度是否平行于球面外法向，判断该点是否是最大似然估计。

</div>
