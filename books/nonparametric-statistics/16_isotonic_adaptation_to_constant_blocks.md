# 第十六章　平台的位置不必预先知道，误差也能跟着平台变小

如果响应曲线有几段很长的平台，知道平台边界的人可以在每段内直接平均，把许多读数的噪声抵消。保序回归并不知道真实边界，算法合出来的块也不必和它们逐个重合；但在真实平台的中央，估计仍能借到两侧的许多近邻。这里要算的是这种借力在多大程度上降低风险。我们用上一章的区间刻画夹住逐点误差，再看平滑上升的真曲线能够用多少个平台近似，从而让同一个估计器适应两类形状。

## 16.1 平台两端给出两类噪声平均

考虑固定设计的等权模型
$$
Y_i=\theta_i+\varepsilon_i,\qquad
\theta_1\le\cdots\le\theta_n,
$$
其中误差独立，$\mathbb E\varepsilon_i=0,\ \mathbb E\varepsilon_i^2\le\sigma^2$。记 $\widehat\theta$ 为[上一章](15_weighted_isotonic_regression_and_pava.md)的保序解。它不使用已知边界或噪声分布。

**引理 16.1（长度至少为 $d$ 的部分和平均）。** 设 $S_k$ 是一列独立中心变量的前 $k$ 项和，每项方差不超过 $\sigma^2$。若 $1\le d\le N$，则
$$
\mathbb E\max_{d\le k\le N}\frac{|S_k|^2}{k^2}\le\frac{16\sigma^2}{d}.
$$

**证明。** 将 $k$ 按 $2^j d\le k<2^{j+1}d$ 分组，落在有限索引外的组略去。在第 $j$ 组用分母下界 $(2^j d)^2$，分子则用前 $\min(N,2^{j+1}d)$ 项的最大部分和平方。由 Doob 的平方最大不等式（见同库《鞅论》第六章），它的期望至多 $4\sigma^2\, 2^{j+1}d$。整个最大值的期望不超过这些非负上界之和，即 $\sum_{j\ge0}8\sigma^2/(2^j d)=16\sigma^2/d$。 $\square$

**命题 16.2（平台内点的风险）。** 若 $i$ 位于真实常值块 $[l,r]$，则
$$
\mathbb E(\widehat\theta_i-\theta_i)^2
\le16\sigma^2\left(\frac{1}{r-i+1}+\frac{1}{i-l+1}\right).
$$

**证明。** 用逐坐标极大极小公式。对每个左端 $a\le i$，将内层右端限制为 $r$，只会使最小值上升，故 $\widehat\theta_i\le\max_{a\le i}\overline Y_{a:r}$。由于所有 $t\le r$ 的真值都不超过 $\theta_i$，正向超量至多为所有长度 $\ge r-i+1$ 的从 $r$ 向左噪声平均的最大正部。反过来只选左端 $l$，最小值不超过原外层最大值，所以 $\widehat\theta_i\ge\min_{b\ge i}\overline Y_{l:b}$。所有 $t\ge l$ 的真值不低于 $\theta_i$，故负向超量受从 $l$ 向右、长度 $\ge i-l+1$ 的噪声平均负部控制。分别用引理 16.1 估计两个方向的平方，再把它们相加即得。 $\square$

在一段长平台正中，两边都有很多可借用的记录；在靠近边缘的位置，只能保证其中一边的贡献小。这是一个上界，并不谓每个平台边上都会出现同样大小的误差。

## 16.2 块数决定一个不需要事先选块的风险界

令 $\mathcal R(\widehat\theta,\theta)=n^{-1}\mathbb E\|\widehat\theta-\theta\|^2$，$H_m=\sum_{j=1}^m1/j$。若真向量由 $k$ 个常值块组成，长度 $m_1,\ldots,m_k$，则命题 16.2 在每块求和给
$$
\mathcal R(\widehat\theta,\theta)\le
\frac{32\sigma^2}{n}\sum_{j=1}^k H_{m_j}
\le \frac{32\sigma^2 k}{n}\bigl(1+\log(n/k)\bigr).
$$
最后用 $H_m\le1+\log m$ 和对数的凹性。尤其真值全常数时，误差上界是 $\sigma^2\log(en)/n$ 量级；算法从未被告知 $k=1$。若已知全常数，只用普通平均能给 $\sigma^2/n$，因此这个上界也不是说未知平台的代价为零。

## 16.3 真曲线不是平台时，比较一条近似的阶梯

记 $k(u)$ 为保序比较向量 $u$ 的最大常值块个数。令另一份构造的数据 $Y'=u+\varepsilon$ 与原数据 $Y=\theta+\varepsilon$ 共用一份噪声，分别拟合为 $\widehat\theta(Y')$ 与 $\widehat\theta(Y)$。由上一章的投影不扩张性，
$$
\|\widehat\theta(Y)-\theta\|
\le \|\widehat\theta(Y')-u\|+2\|u-\theta\|.
$$
平方后用 $(a+b)^2\le2a^2+2b^2$，并对 $Y'$ 使用分块风险界，得
$$
\mathcal R(\widehat\theta,\theta)
\le
\frac{8\|u-\theta\|^2}{n}
+\frac{64\sigma^2 k(u)}n\bigl(1+\log(n/k(u))\bigr).
$$
保序估计没有实际挑选这个 $u$；不等式对每个固定的保序比较向量都成立，只是帮助我们择一种好算的形状来分析。

例如令总变化幅度为 $V=\theta_n-\theta_1$。若 $V>0$，把值域分成 $k$ 个区间，把每个真值往所在区间的左端舍入，最高端归入最后一段，得到单调的 $u$，最多 $k$ 个块，且每点误差至多 $V/k$。上式就同时给 $O(V^2/k^2)$ 的阶梯近似项和 $O(\sigma^2 k\log(en/k)/n)$ 的噪声项。这个简单证明给出适应机制，不主张对每种曲线都取到了最佳常数或最优对数因子；更精细的风险比较见 [Chatterjee、Guntuboyina 与 Sen 的原论文](https://doi.org/10.1214/15-AOS1324)。

## 习题

[查看本章题解](SOLUTIONS.md#第十六章)

<div data-mb-exercise="ch16-ex01">

**练习 16.1。** 若只需考虑长度 $d\le k\le2d$ 的部分和平均，给一个无需把多个尺度相加的平方期望上界。指出它与引理 16.1 的不同。

</div>

<div data-mb-exercise="ch16-ex02">

**练习 16.2。** 真值全部相同且 $n$ 为奇数。由命题 16.2 给正中央位置的平方误差上界，再给全体平均风险上界。为什么中央点的那个上界不能直接赋给所有位置？

</div>

<div data-mb-exercise="ch16-ex03">

**练习 16.3。** 真值有两个不同水平的常值块，长度分别为 $m,n-m$。写出用各块调和数计算的风险上界；当 $m=1$ 时，它变成什么？

</div>

<div data-mb-exercise="ch16-ex04">

**练习 16.4。** 取 $\theta_i=i/n$ 且 $\sigma^2=1$。选择 $k=\lceil n^{1/3}\rceil$ 个值域间隔构造阶梯比较量，给出由第 16.3 节不等式得到的风险阶，不要求消去对数。

</div>

<div data-mb-exercise="ch16-ex05">

**练习 16.5。** $n=2$，两个真值同为零，误差独立且以各半概率取 $\pm\sigma$。直接算保序估计的平均平方风险，并和直接使用每个原始读数的风险比较。

</div>
