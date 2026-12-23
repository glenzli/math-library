# 第二十五章　均值和协方差都未知，怎样用同一组参数更新

测量一批玻璃片的长度和宽度，两个量会随共同的温度变化一起偏移。若只给两列数据各配一个方差，就丢掉了哪两个方向容易一起变化的信息；若样本不多，直接把样本协方差固定下来，又会把这份不确定性从预测里抹掉。本章给整张正定协方差矩阵一份先验，并让均值在给定协方差时服从多元正态。更新时既要加入新数据内部的散布，还要计入新旧中心之间的一次方向性修正。先写清楚矩阵密度的参考测度和归一常数，才能核对更新后的四个参数和整批数据的积分似然。

## 正定矩阵上的归一常数从哪里来

以下在实对称矩阵的独立坐标 $A_{ij}$（$i\ge j$）上使用 Lebesgue 测度 $dA$，记 $A\succ0$ 表示正定，$|A|$ 是行列式。定义
$$
\Gamma_p(a)=\pi^{p(p-1)/4}\prod_{j=1}^p\Gamma\!\left(a+\frac{1-j}{2}\right),
\qquad a>(p-1)/2 .
$$

**引理 25.1（逆 Wishart 的积分）。** 若 $\Psi\succ0,\ \nu>p-1$，则
$$
\int_{\Sigma\succ0} |\Sigma|^{-(\nu+p+1)/2}
 e^{-\operatorname{tr}(\Psi\Sigma^{-1})/2}\,d\Sigma
=2^{\nu p/2}|\Psi|^{-\nu/2}\Gamma_p(\nu/2).
\tag{25.1}
$$
若 $\Psi\succ0$ 但 $\nu\le p-1$，同一积分发散。

**证明。** 首先对 $Q=TT^\top$ 用 Cholesky 变量，下三角 $T$ 的对角元为正。第一列的变化把 $t_{11}$ 变成 $t_{11}^2$、把 $t_{i1}$ 变成 $t_{i1}t_{11}$，Jacobian 为 $2t_{11}^p$；扣掉这一列的已知外积后，对右下块递归，故完整 Jacobian 为 $2^p\prod_j t_{jj}^{p+1-j}$。于是积分 $\int_{Q\succ0}|Q|^{a-(p+1)/2}e^{-\operatorname{tr}Q}dQ$ 分成严格下三角上的普通高斯积分，以及 $2\int_0^\infty t^{2a-j}e^{-t^2}\,dt$。这些因子给 $\Gamma_p(a)$；任一对角积分在零处发散就使全积分发散，门槛为 $a>(p-1)/2$。

对可逆矩阵 $B$，正定矩阵的合同变换 $K\mapsto BKB^\top$ 的绝对 Jacobian 为 $|\det B|^{p+1}$：正交因子保持 Frobenius 体积，正对角因子 $B=\operatorname{diag}(b_j)$ 将对角元乘 $b_j^2$、非对角元乘 $b_ib_j$，乘积给所述幂次。由微分 $d(\Sigma^{-1})=-\Sigma^{-1}(d\Sigma)\Sigma^{-1}$，求逆的绝对 Jacobian 为 $|\Sigma|^{-(p+1)}$。在积分中先设 $K=\Sigma^{-1}$，再设 $Q=\Psi^{1/2}K\Psi^{1/2}/2$，合同 Jacobian 和行列式合并出 $2^{\nu p/2}|\Psi|^{-\nu/2}$，剩余积分的参数为 $a=\nu/2$。这也说明发散门槛。

**定义 25.2（正态与逆 Wishart 联合先验）。** 记 $\Sigma\sim IW_p(\nu_0,\Psi_0)$，表示以 (25.1) 的被积函数除以右端归一化；并设 $\mu\mid\Sigma\sim N_p(m_0,\Sigma/\kappa_0)$，$\kappa_0>0$。参数 $\Psi_0\succ0$ 是矩阵尺度，不是说协方差先验均值就是 $\Psi_0$。定义只要求 $\nu_0>p-1$；更高阶矩是否存在是另一件事。

## 补上从样本中心到先验中心的那一项

令 $x_1,\ldots,x_n$ 给定 $(\mu,\Sigma)$ 时独立服从 $N_p(\mu,\Sigma)$，$n\ge1$。写 $\bar x=n^{-1}\sum_i x_i$、$S=\sum_i(x_i-\bar x)(x_i-\bar x)^\top$，注意 $S$ 没有除以 $n$ 或 $n-1$。

**定理 25.3（共轭更新与积分似然）。** 后验仍属定义 25.2 的形状，更新为
$$
\kappa_n=\kappa_0+n,\qquad m_n=\frac{\kappa_0m_0+n\bar x}{\kappa_n},\qquad
\nu_n=\nu_0+n,\qquad
\Psi_n=\Psi_0+S+\frac{\kappa_0n}{\kappa_n}(\bar x-m_0)(\bar x-m_0)^\top .
\tag{25.2}
$$
相对于 $n$ 个向量的 Lebesgue 测度，样本的积分似然为
$$
p(x_1,\ldots,x_n)=\pi^{-np/2}\left(\frac{\kappa_0}{\kappa_n}\right)^{p/2}
\frac{|\Psi_0|^{\nu_0/2}}{|\Psi_n|^{\nu_n/2}}\,
\frac{\Gamma_p(\nu_n/2)}{\Gamma_p(\nu_0/2)}.
\tag{25.3}
$$

**证明。** 在指数的迹里，似然的平方和首先分成 $S+n(\bar x-\mu)(\bar x-\mu)^\top$，交叉项因 $\sum_i(x_i-\bar x)=0$ 消去。加上先验条件均值的 $\kappa_0(\mu-m_0)(\mu-m_0)^\top$，对 $\mu$ 配平方，得到 $\kappa_n(\mu-m_n)(\mu-m_n)^\top$ 加上 (25.2) 的方向修正。直到这一步 $\Psi_n$ 是正定矩阵加两个半正定矩阵，故即使 $S$ 奇异，后验参数仍正常。行列式的幂次由 $\nu_0$ 增到 $\nu_n$；把配好的核除以正常的后验密度，剩下似然常数 $(2\pi)^{-np/2}$、均值常数比 $(\kappa_0/\kappa_n)^{p/2}$ 与两份逆 Wishart 归一常数比。其中 $2^{(\nu_n-\nu_0)p/2}$ 消掉似然的二，得到 (25.3)。

最后一项沿向量 $\bar x-m_0$ 的方向增加尺度。若新数据自身完全一致，这一项仍可能非零；若它们恰好集中在先验中心，则只改变参数中的自由度和权重，不凭空增加散布。按任意可逆仿射变换 $x'=Ax+d$ 测量时，均值位置变成 $Am+d$，每个尺度矩阵应变成 $A\Psi A^\top$，而 $\kappa,\nu$ 不变。直接代入 (25.2) 核对更新，(25.3) 则恰乘 $|\det A|^{-n}$，这是变换后的样本密度该付的体积因子。比较不同数据单位或不同模型的证据时，不能随意丢掉这些常数。

下一章 [多元 t 预测与非正规先验](26_multivariate_t_prediction_and_improper_priors.md) 分别计算均值的不确定性和下一次观测的不确定性，并检查没有这份正定尺度时哪些数据根本不能产生后验。

## 习题

<div data-mb-exercise="ch25-ex01">

令 $p=2,\ \kappa_0=2,\ m_0=(0,0)^\top,\ \nu_0=4,\ \Psi_0=I$，观测 $x_1=(1,0)^\top,x_2=(3,2)^\top$。算 $S$ 与四个更新参数，并求 $|\Psi_n|$。

</div>

<div data-mb-exercise="ch25-ex02">

所有观测均为同一个向量 $z$。写出 $\Psi_n-\Psi_0$，比较 $z=m_0$ 与 $z\ne m_0$ 两种情况。若后者发生，这一增量在哪些方向上为零？

</div>

<div data-mb-exercise="ch25-ex03">

将第一题改用坐标 $x'=Ax+d$，$A=\operatorname{diag}(2,3)$、$d=(1,-1)^\top$，先验也按同一个变换更换单位。求新的后验中心、尺度矩阵和积分似然相对于原来的因子。

</div>

<div data-mb-exercise="ch25-ex04">

令 $p=2,n=1,\kappa_0=1,\nu_0=3,\Psi_0=I,m_0=x_1=0$。用多元 Gamma 函数的乘积定义化简 (25.3)，求这个观测点的边际密度。

</div>

<div data-mb-exercise="ch25-ex05">

把两批观测分别作更新，证明「先第一批再第二批」得到的联合后验与一次性使用全部样本相同。请写出一个与更新顺序无关的后验尺度表达，而不只引用贝叶斯公式。

</div>

## 延伸阅读

[A. P. Dawid, *Some matrix-variate distribution theory: Notational considerations and a Bayesian application*](https://doi.org/10.1093/biomet/68.1.265) 讨论正定矩阵的分布、记号与多元线性模型中的预测应用。
