# 第一百九十三章 Landweber 迭代的谱滤波与早停正则化

在前面两个典型方案中，Tikhonov 通过参数惩罚抑制小奇异值方向，截断 SVD 通过阈值直接丢弃这些方向。还可以不显式计算奇异向量，而是让最小二乘的迭代本身逐渐恢复谱分量：较大奇异值方向先接近精确解，较小奇异值方向恢复较慢。Landweber 迭代正是这样一种最简单而可精确分析的迭代正则化，停止步数起到谱滤波参数的作用。

## 193.1 残差梯度迭代的标量谱表示

设 $A\in\mathbb R^{m\times n}$ 非零，已知正奇异值 $\sigma_i$ 及标准正交左右奇异向量 $u_i,v_i$（仅作分析，不要求计算），精确数据 $b=Ax^\dagger$、$x^\dagger\in\operatorname{ran}A^T$，观测为 $b^\delta=b+h$、$\|h\|_2\le\delta$。固定步长 $0<\omega\le1/\|A\|_2^2$，从0开始迭代

$$
x_{k+1}^\delta=x_k^\delta+\omega A^T(b^\delta-Ax_k^\delta),\qquad x_0^\delta=0 .
$$

它是最小二乘目标 $\tfrac12\|Ax-b^\delta\|_2^2$ 的梯度下降。每次增量位于 $\operatorname{ran}A^T$，所以整个序列始终属于该子空间，不会引入未确定的零空间方向。沿任一正奇异方向的系数 $c_{i,k}=v_i^T x_k^\delta$ 满足

$$
c_{i,k+1}=(1-\omega\sigma_i^2)c_{i,k}+\omega\sigma_i u_i^Tb^\delta .
$$

有限几何级数求和给出

$$
x_k^\delta=\sum_{i=1}^r g_k(\sigma_i)(u_i^Tb^\delta)v_i,
\qquad g_k(\sigma)=\frac{1-(1-\omega\sigma^2)^k}{\sigma}\quad(\sigma>0).
$$

这说明算法虽然只做原矩阵与转置的乘法，却在每个奇异方向上施加了一个明确的滤波因子。令 $x_k^0$ 是同一步长下精确数据的序列，则 $x_k^0$ 与带噪序列仅在数据系数上不同。

## 193.2 迭代次数如何放大数据噪声

在给定步长条件下，$0\le\omega\sigma^2\le1$。对 $k\ge1,z\in[0,1]$，有

$$
0\le1-(1-z)^k\le\min(kz,1).
$$

这里 $1-(1-z)^k=z\sum_{j=0}^{k-1}(1-z)^j$，所以第一上界 $kz$ 立即成立，第二上界来自幂非负。由此

$$
0\le g_k(\sigma)\le\min(k\omega\sigma,1/\sigma)\le\sqrt{k\omega}.
$$

最后一步可通过分情况讨论 $\sigma\le1/\sqrt{k\omega}$ 与 $\sigma>1/\sqrt{k\omega}$，或利用两个正数的最小值不大于它们的几何平均。于是

$$
\|x_k^\delta-x_k^0\|_2\le\delta\sqrt{k\omega} .
$$

对 $k=0$ 两个序列都为0，该界亦成立。与 Tikhonov 的噪声界 $\delta/(2\lambda)$ 相比，这里逐渐增大的噪声因子正是迭代时间 $k\omega$ 的平方根；迭代执行更多次数，不一定对最终恢复更有利。

这种平方根量级并不只是代数上的粗估对所有谱都能改善。例如考虑正奇异值 $\sigma=(k\omega)^{-1/2}$（它满足步长限制 $\omega\sigma^2=1/k\le1$）。此方向的滤波增益为

$$
g_k(\sigma)=\sqrt{k\omega}\left[1-(1-1/k)^k\right]
\ge(1-e^{-1})\sqrt{k\omega},
$$

因为 $(1-z)^k\le e^{-kz}$。这给出与统一上界同阶的可达噪声放大。对某个固定有限矩阵，当已知最小正奇异值不小于 $s_0>0$，还可以用 $g_k(\sigma_i)\le1/s_0$，于是所有 $k$ 的噪声放大都有 $\delta/s_0$ 上界。不能将跨谱的最坏方根增长理解成每个固定有限矩阵随迭代步数无界放大。

## 193.3 源条件下的精确数据偏差

假设存在 $\nu>0$、$w$，使 $x^\dagger=(A^TA)^\nu w$、$\|w\|_2\le M$，令 $G=A^TA$。矩阵迭代用精确数据写为

$$
x_{k+1}^0-x^\dagger=(I-\omega G)(x_k^0-x^\dagger),
\qquad
x_k^0-x^\dagger=-(I-\omega G)^kG^\nu w.
$$

正谱方向的偏差系数是 $(1-\omega\sigma_i^2)^k\sigma_i^{2\nu}$。令 $t=\sigma_i^2$，则 $t^\nu(1-\omega t)^k\le t^\nu e^{-k\omega t}$。对 $k\ge1$，函数 $t^\nu e^{-k\omega t}$ 在 $t\ge0$ 的最大值为 $(\nu/(e k\omega))^\nu$（最大点 $t=\nu/(k\omega)$，端点不超过它）。所以

$$
\|x_k^0-x^\dagger\|_2\le M\left(\frac{\nu}{e k\omega}\right)^\nu .
$$

**命题（Landweber 早停的统一误差）。** 在上述源条件、固定步长和噪声假设下，对 $k\ge1$ 有

$$
\|x_k^\delta-x^\dagger\|_2
\le M\left(\frac{\nu}{e k\omega}\right)^\nu+\delta\sqrt{k\omega}.
$$

**证明。** 将误差写成精确数据迭代偏差与数据扰动引起的迭代差，以三角不等式和前两条界合并。注意此处两项一般不正交，因为 Landweber 的平滑滤波在同一谱方向同时产生偏差和噪声。证毕。

若 $M,\delta>0$，令 $T=(M/\delta)^{2/(2\nu+1)}$。当 $T\ge\omega$ 时，取 $k=\lceil T/\omega\rceil$，有 $T\le k\omega\le 2T$，因此

$$
\|x_k^\delta-x^\dagger\|_2\le
[(\nu/e)^\nu+\sqrt2] M^{1/(2\nu+1)}\delta^{2\nu/(2\nu+1)} .
$$

这是已知源阶和噪声界情况下的一种先验停止预算；与第191章截断 SVD 的统一界具有同一噪声指数，但这里无需显式奇异值阈值。源条件参数通常并不已知，所以后续还需要一种只基于观测残差的停止规则。

## 193.4 残差下降和解误差下降不是同一件事

取 $A=\operatorname{diag}(1,0.01)$，精确真解 $x^\dagger=(1,0)^T$、$b=(1,0)^T$，噪声 $h=(0,0.01)^T$、$\omega=1$。带噪迭代的第一方向在一步后已精确达到1，第二方向的系数为

$$
(x_k^\delta)_2=1-(1-10^{-4})^k,\qquad k\ge1 .
$$

因此第二方向的真实解误差从 $10^{-4}$（$k=1$）逐渐增大到1，而其带噪拟合残差绝对值 $0.01(1-10^{-4})^k$ 逐渐趋0。这个简化例子揭示了所谓的半收敛现象：随着迭代，先恢复较稳定的谱方向，再逐渐纳入较小奇异值方向的噪声。如果仅以拟合残差尽可能接近0作为完成标准，可能牺牲真实解的准确性。

## 习题

<div data-mb-exercise="ch193-ex01">

取 $A=\operatorname{diag}(2,1)$、$b=(2,1)^T$、$\omega=1/4$、无噪声。从0开始直接计算精确数据 Landweber 序列的闭式（$k\ge1$）及拟合残差。

</div>

<div data-mb-exercise="ch193-ex02">

对第193.4节的二阶对角例，计算 $k=1$、$k=100$ 的解误差与其极限，比较带噪拟合残差变化，说明为何早停可能有实际价值。

</div>

<div data-mb-exercise="ch193-ex03">

若 $\nu=1/2,M=2,\delta=0.01$、$\omega=1/4$ 且步长条件成立，用第193.3节的先验选择给出 $T,k$，并分别计算偏差与噪声的统一上界。

</div>

<div data-mb-exercise="ch193-ex04">

证明 $\min(k\omega\sigma,1/\sigma)\le\sqrt{k\omega}$，并核对 $\sigma=(k\omega)^{-1/2}$ 时滤波增益达到同阶的结论。解释这个构造为何不能证明某个固定有限矩阵的噪声增益必然无界。

</div>

<div data-mb-exercise="ch193-ex05">

对某个固定有限矩阵，若最小正奇异值至少 $s_0>0$，证明无噪声迭代偏差可以直接用 $(1-\omega s_0^2)^k\|x^\dagger\|_2$ 控制，并给含噪重建的相应上界。

</div>

[本章习题解答](SOLUTIONS.md#第一百九十三章)
