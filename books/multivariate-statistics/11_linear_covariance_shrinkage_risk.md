# 第十一章　把样本协方差往一张简单矩阵拉，能少犯多少错

把很小的样本特征值稍微抬高，求逆往往会稳定些。但如果真实的协方差很不均匀，拉得太猛又会抹掉真实差异。本章先把目标和收缩权重固定，精确拆开方差与偏差，再解释看不见真实协方差时如何验证两种取舍。沿用[第十章](10_covariance_operator_norm_and_ridge.md)的已知零均值高斯模型。

## 11.1 先量出样本协方差的噪声

记 $\|A\|_F^2=\operatorname{tr}(A^{\mathsf T}A)$。与算子范数只看最坏方向不同，Frobenius 平方误差把矩阵中的平方差都加总。设 $V=\mathbb E\|\widehat\Sigma-\Sigma\|_F^2$。

**命题 11.1（高斯协方差的精确平方风险）。** 在上述模型下，
$$
V=\frac{(\operatorname{tr}\Sigma)^2+\operatorname{tr}(\Sigma^2)}{n}.
$$

**证明。** 记 $A_i=X_iX_i^{\mathsf T}-\Sigma$。$\mathbb EA_i=0$，且相互独立，故 $V=n^{-1}\mathbb E\|A_1\|_F^2$。展开平方可得 $\mathbb E\|A_1\|_F^2=\mathbb E\|X_1\|_2^4-\operatorname{tr}(\Sigma^2)$。设 $\lambda_j$ 为 $\Sigma$ 的特征值，$\|X_1\|_2^2$ 的分布等同于 $\sum_j\lambda_jZ_j^2$，$Z_j$ 独立标准正态。高斯二、四阶矩给这个平方和的均值 $\operatorname{tr}\Sigma$、方差 $2\operatorname{tr}(\Sigma^2)$；将方差与均值平方相加得到所需四阶矩。 $\square$

例如 $\Sigma=I_p$ 时，$V=(p^2+p)/n$。这说的是收集全矩阵的平方误差，不与「单一方向的方差误差约为 $n^{-1/2}$」冲突。

## 11.2 固定目标下，两笔风险可以直接平衡

给一张不依赖当前样本的对称目标矩阵 $T$，选固定权重 $w\in[0,1]$，用
$\widehat C_w=(1-w)\widehat\Sigma+wT$。若 $T\succeq0$，这个估计始终半正定。

**定理 11.2（理想权重）。** 记 $B=\|T-\Sigma\|_F^2$。则
$$
\mathbb E\|\widehat C_w-\Sigma\|_F^2=(1-w)^2V+w^2B.
$$
若 $V+B>0$，其唯一最小点为 $w_*=V/(V+B)$，最小风险为 $VB/(V+B)$；若 $V+B=0$，任意权重的风险均为零。

**证明。** 将偏差分成 $(1-w)(\widehat\Sigma-\Sigma)$ 与 $w(T-\Sigma)$；第一项均值为零、第二项固定，交叉项期望为零。得到的二次式二阶系数是 $V+B$，配方后得到最小点与最小风险。由于 $V,B\ge0$，该点落在闭区间中，包含一端为零的情况。 $\square$

最常用的目标之一是 $T=\tau I_p$。若只允许固定球形目标，$\tau=\operatorname{tr}(\Sigma)/p$ 使目标偏差最小；这个值和 $w_*$ 一样，都是知道总体后的理想选择。不要把定理直接用于以同一批样本估得的目标和权重，那时固定项不再固定，交叉项可能不为零。高维中从数据选择收缩权重的经典研究见 [Ledoit 与 Wolf](https://doi.org/10.1016/S0047-259X(03)00096-4)；本节的等式只服务于有限样本、固定目标与固定权重的比较。

**例 11.3。** $\Sigma=\operatorname{diag}(1,3)$、$T=2I_2$、$n=13$ 时，$V=(16+10)/13=2$，$B=2$。不收缩和完全相信目标的风险都为 $2$，而权重 $1/2$ 将风险降为 $1$。方差项按 $(1-w)^2$ 缩小，固定偏差只按 $w^2$ 增长。

## 11.3 看不见总体时，如何核对一个权重

若 $\Sigma$ 未知但 $n\ge2$，两个独立向量的期望给
$$
\mathbb E(X_i^{\mathsf T}X_j)^2=\operatorname{tr}(\Sigma^2),\qquad
\mathbb E \|X_i\|_2^2\|X_j\|_2^2=(\operatorname{tr}\Sigma)^2,\qquad i\ne j .
$$
第一式先对 $X_j$ 条件取期望，得到 $X_i^{\mathsf T}\Sigma X_i$ 再取期望；第二式直接用独立性。对不同样本对取平均，就能估风险公式里两种迹。若进一步估 $B$ 并把结果代入理想权重，这一步变成另一条估计规则；特别是由估计量相减得到的 $\widehat B$ 可能为负，把它截到零会改变它的平均值，不能再自动声称无偏。

另一个办法是将训练与验证分开。固定训练资料后，训练得到的某个候选 $\widehat C_w$ 已是固定矩阵。取独立的验证协方差 $\widehat S_{\rm v}$（用正确的已知零均值公式），则
$$
\mathbb E_{\rm v}\|\widehat C_w-\widehat S_{\rm v}\|_F^2
=\|\widehat C_w-\Sigma\|_F^2+\mathbb E_{\rm v}\|\widehat S_{\rm v}-\Sigma\|_F^2 .
$$
展开平方，用 $\mathbb E_{\rm v}\widehat S_{\rm v}=\Sigma$ 消掉交叉项；最右一项与 $w$ 无关。这解释了验证矩阵为何能比较候选。若在同一验证集上挑最小分数后再报这个分数，就不是对提前固定候选的同一保证：以验证波动挑出来的最小值一般偏乐观。

## 习题

[查看本章题解](SOLUTIONS.md#第十一章)

<div data-mb-exercise="ch11-ex01">

**练习 11.1。** 保留例 11.3 的 $\Sigma,n$，但改用 $T=I_2$。求 $B,V,w_*$ 和最小风险，并与 $T=2I_2$ 的结果比较。

</div>

<div data-mb-exercise="ch11-ex02">

**练习 11.2。** 不逐一对每个特征值求导，证明 $\tau_*=\operatorname{tr}(\Sigma)/p$ 最小化 $\|\tau I_p-\Sigma\|_F^2$。当 $\Sigma=I_p$ 时，若误取 $\tau=0$，最优权重还等于 $1$ 吗？

</div>

<div data-mb-exercise="ch11-ex03">

**练习 11.3。** 用所有不同的无序样本对写出 $V$ 的一个无偏估计，再用 $\widehat\Sigma$ 和相同样本对构造 $B$ 的一个无偏估计。是否可以把每个样本对当作独立？

</div>

<div data-mb-exercise="ch11-ex04">

**练习 11.4。** 设 $T=\tau I_p$、$\tau>0$，样本协方差的最小与最大特征值分别为 $a\le b$。证明任意 $w>0$ 的 $\widehat C_w$ 可逆，且其谱条件数随 $w$ 不增；什么情况下严格下降？

</div>

<div data-mb-exercise="ch11-ex05">

**练习 11.5。** 固定训练资料后，一维方差有候选 $1,3$，验证二阶矩为 $v$。分别写出获胜的 $v$ 区间；若真实方差为 $1.5$，求两个验证分数的条件期望之差（候选 $3$ 减候选 $1$），并解释单次排名会不会相反。

</div>
