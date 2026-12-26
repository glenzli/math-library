# 第一章　怎样把直接估计和共同回归合在一起

设要估计每个街区通勤时间的平均值。每个街区都有少量调查记录，此外也知道各街区的平均出行距离。某个街区的样本量很小时，一两次格外长的通勤就可能大幅拉高它的直接均值。共同回归可以利用邻近街区及其他街区的信息，但本街区仍可能偏离回归。以下模型用两种方差来决定直接均值该保留多少。

## 1.1　把地区的真实差异与抽样误差分开

对 $i=1,\ldots,m$，令 $x_i\in\mathbb R^p$ 是已知的地区解释变量，$X$ 的第 $i$ 行为 $x_i^{\mathsf T}$。记地区目标为 $\theta_i$、直接估计为 $y_i$。**Fay–Herriot 地区层级模型**写成

$$
\theta_i=x_i^{\mathsf T}\beta+v_i,\qquad y_i=\theta_i+e_i,
$$

其中 $\beta\in\mathbb R^p$ 固定，所有 $v_i,e_i$ 相互独立、均值为零，且 $\operatorname{Var}(v_i)=A\ge0$、$\operatorname{Var}(e_i)=D_i>0$。本章把 $A,D_i$ 当作已知。$v_i$ 表示地区对共同回归的偏离，$e_i$ 表示直接估计的抽样误差。记 $V=\operatorname{diag}(A+D_1,\ldots,A+D_m)$，它是 $y$ 的协方差矩阵。

先设 $\beta$ 也已知。这时以 $x_i^{\mathsf T}\beta$ 为中心，用直接估计的偏离作修正。若给这个偏离权重 $q$，预测误差便是 $qe_i-(1-q)v_i$，均方误差为 $q^2D_i+(1-q)^2A$。这个严格凸的二次函数在 $q_i=A/(A+D_i)$ 处取最小值。所以预测及其误差为

$$
\widetilde\theta_i=x_i^{\mathsf T}\beta+q_i(y_i-x_i^{\mathsf T}\beta),\qquad
g_i=\mathbb E(\widetilde\theta_i-\theta_i)^2=\frac{AD_i}{A+D_i}.
\tag{1.1}
$$

这个误差和全部 $y_j$ 都不相关。对 $j\ne i$ 由独立性成立，对 $j=i$，协方差为 $q_iD_i-(1-q_i)A=0$。若加上联合高斯假设，它因而独立于 $y$，且均值为零。此时 $\widetilde\theta_i=\mathbb E[\theta_i\mid y]$。单就二阶矩而言，零协方差已经足够用于下面的线性预测。

若给定具体地区偏离 $v_i$，其预测误差的条件均值为 $-(1-q_i)v_i$。因此共同回归会在给定偏离很大的地区引入系统性的收缩。式（1.1）在随机地区和抽样误差的共同分布下计算，与逐一固定地区偏离后要求条件无偏不同。

## 1.2　从其他地区估计共同回归

现设 $\beta$ 未知，且 $X$ 的列线性独立，故 $p\le m$。置 $H=X^{\mathsf T}V^{-1}X$，它正定。广义最小二乘估计为

$$
\widehat\beta=H^{-1}X^{\mathsf T}V^{-1}y.
$$

**定理 1.2（最佳线性无偏地区预测）。** 在线性预测 $\ell^{\mathsf T}y$ 中，要求 $\mathbb E_\beta(\ell^{\mathsf T}y-\theta_i)=0$ 对每个 $\beta$ 都成立。满足这个要求且均方误差最小的预测为

$$
\widehat\theta_i(A)=q_i y_i+(1-q_i)x_i^{\mathsf T}\widehat\beta,
\qquad
\mathbb E(\widehat\theta_i(A)-\theta_i)^2
=g_i+(1-q_i)^2x_i^{\mathsf T}H^{-1}x_i.
\tag{1.2}
$$

**证明。** 无偏条件恰为 $X^{\mathsf T}\ell=x_i$。写 $\ell=q_i\mathbf e_i+w$，其中 $\mathbf e_i$ 是第 $i$ 个坐标向量。于是 $X^{\mathsf T}w=(1-q_i)x_i$，且

$$
\ell^{\mathsf T}y-\theta_i=(\widetilde\theta_i-\theta_i)+w^{\mathsf T}(y-X\beta).
$$

两项都中心化且不相关，故均方误差为 $g_i+w^{\mathsf T}Vw$。令 $w_*=(1-q_i)V^{-1}XH^{-1}x_i$。它满足线性约束，且对任何其他可行 $w$，有 $(w-w_*)^{\mathsf T}Vw_*=(1-q_i)(X^{\mathsf T}(w-w_*))^{\mathsf T}H^{-1}x_i=0$。因此

$$
w^{\mathsf T}Vw=w_*^{\mathsf T}Vw_*+(w-w_*)^{\mathsf T}V(w-w_*).
$$

$V$ 正定，故 $w_*$ 是唯一最小点。代入得到预测式，且 $w_*^{\mathsf T}Vw_*=(1-q_i)^2x_i^{\mathsf T}H^{-1}x_i$。直接估计 $y_i$ 本身也在无偏线性预测类内，所以（1.2）的误差至多为 $D_i$。

**例题 1.3（抽样噪声不等的两个地区）。** 设只含共同截距，$A=1$、$D_1=1,D_2=3$，观察到 $y=(4,10)^{\mathsf T}$。广义最小二乘权重与 $1/2,1/4$ 成比例，故 $\widehat\beta=6$。两个直接估计的保留权重分别为 $1/2,1/4$，预测为 $5,7$。这里 $H=3/4$，由（1.2）得到均方误差 $5/6,3/2$。第二个地区的抽样误差方差更大，它的预测也向共同回归移动得更多。

**反例 1.4（模型不总能从其他地区借到信息）。** 若 $X=I_m$，每个地区都有自己的固定均值参数。无偏约束迫使 $\ell=\mathbf e_i$，所以（1.2）的解就是直接估计，均方误差为 $D_i$。样本少本身无法产生跨地区的共同结构。

[第二章](02_balanced_variance_estimation_and_empirical_prediction.md)让 $A$ 未知，利用观测中无法由共同回归解释的平方和估计它。

## 习题

<div data-mb-exercise="sae-01-01">

**练习 1.1。** 已知某地区 $x_i^{\mathsf T}\beta=10$、$A=2,D_i=8$，直接估计为 $15$。求保留权重、预测与均方误差，并与只使用共同回归和只使用直接估计的均方误差比较。

</div>

<div data-mb-exercise="sae-01-02">

**练习 1.2。** 取共同截距，$A=2,D_1=2,D_2=6$，数据为 $(5,11)$。求广义最小二乘截距、两个预测以及各自的均方误差。

</div>

<div data-mb-exercise="sae-01-03">

**练习 1.3。** 证明 $x_i^{\mathsf T}H^{-1}x_i\le A+D_i$。用 $V^{-1/2}X$ 的列空间投影解释何时取等，并在误差公式中检查取等时的均方误差。

</div>

<div data-mb-exercise="sae-01-04">

**练习 1.4。** 假定 $\beta$ 已知且 $A=1,D_i=4$。若某地区实际偏离 $v_i=3$，求共同回归预测、直接估计和（1.1）预测各自的条件均方误差，只对 $e_i$ 平均。指出联合模型下最优的预测在此固定地区是否仍有最小误差。

</div>

<div data-mb-exercise="sae-01-05">

**练习 1.5。** 加上高斯假设并设 $\beta$ 已知，求 $\theta_i\mid y$ 的条件分布。若 $A=0$，说明这个分布应怎样理解。解释为什么其他地区的直接估计在这里不出现在条件均值中。

</div>
