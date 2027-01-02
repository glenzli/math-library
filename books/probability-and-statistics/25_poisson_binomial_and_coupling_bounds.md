# 第二十五章　Poisson 二项分布的耦合与 Poisson 近似

Poisson 二项分布是相互独立但成功概率不必相同的 Bernoulli 随机变量之和的分布。当各项成功概率较小时，可用参数等于成功概率总和的 Poisson 分布近似。本章利用耦合方法建立全变差距离的上界，从而统一控制任意事件的绝对概率误差。

## 25.1　耦合与全变差距离

对可数集合上的概率 $\mu$、$\nu$，定义全变差距离（亦称总变差距离）
$$
d_{\rm TV}(\mu,\nu)=\sup_A|\mu(A)-\nu(A)|
=\frac12\sum_x|\mu(\{x\})-\nu(\{x\})|.
\tag{25.1}
$$
第二式成立是因为概率质量之差的总和为零，取正差项构成的事件即达到上确界。该距离度量绝对概率误差；例如上界 $0.01$ 意味着任一事件的概率误差不超过一个百分点，不能直接解释为相对误差不超过 $1\%$。

**引理 25.1（极大耦合与不相等概率）。** 若随机变量 $U,V$ 在同一概率空间，边际分别为 $\mu,\nu$，则 $d_{\rm TV}(\mu,\nu)\le\mathbb P(U\ne V)$。反过来存在一种联合抽样，使等号成立。

**证明。** 对任意事件 $A$，$\mathbf1_A(U)-\mathbf1_A(V)$ 仅在两个随机变量取值不同时可能非零，取期望即得上界。反之，对每个点 $x$，以公共概率质量 $\min(\mu(\{x\}),\nu(\{x\}))$ 令 $U,V$ 同时取值 $x$。两边剩余概率质量的总和相同且支撑不交，故可在剩余事件上分别按归一化剩余分布抽样。于是两变量不相等的概率为 $1-\sum_x\min(\mu(\{x\}),\nu(\{x\}))$，恰等于 (25.1)。若公共概率质量的总和为一，则直接令两变量相等。

## 25.2　独立 Bernoulli 和的 Poisson 近似

**定理 25.2（独立 Bernoulli 和的 Poisson 近似）。** 设 $X_i$ 为相互独立的 Bernoulli$(p_i)$，记 $W=\sum_{i=1}^nX_i$、$\lambda=\sum_i p_i$，则
$$
d_{\rm TV}\big(\mathcal L(W),\operatorname{Pois}(\lambda)\big)
\le \sum_i p_i(1-e^{-p_i})
\le \sum_i p_i^2 .
\tag{25.2}
$$

**证明。** 比较单个 Bernoulli$(p)$ 与 Poisson$(p)$。零点处的 Poisson 概率质量满足 $e^{-p}\ge1-p$；在一点，Bernoulli 的概率质量满足 $p\ge pe^{-p}$；大于一的整数仅可能具有正的 Poisson 概率质量。由 (25.1)，总变差距离等于一点处的质量差 $p-pe^{-p}$。 对每个 $i$，由引理 25.1 构造耦合 $(X_i,Z_i)$，其中 $Z_i\sim\operatorname{Pois}(p_i)$，使 $\mathbb P(X_i\ne Z_i)=p_i(1-e^{-p_i})$，不同 $i$ 对应的耦合相互独立。由 Poisson 分布的概率生成函数相乘可知 $Z=\sum_iZ_i$ 服从 $\operatorname{Pois}(\lambda)$。若每对变量均相等，则两和相等，故 $\mathbb P(W\ne Z)\le\sum_i\mathbb P(X_i\ne Z_i)$；由引理 25.1 得第一不等式，再由 $1-e^{-p_i}\le p_i$ 得第二不等式。

该误差界不要求所有 $p_i$ 相等；由于平方和的贡献，较大的成功概率可能成为近似误差的主要来源。例如，在 $n$ 个独立试验中各以概率 $3/n$ 成功（$n\ge3$），总期望为三，由 (25.2) 得总变差距离不超过 $9/n$。对于具有相同总期望的不同 Bernoulli 和，仍需比较各自的 $p_i$ 所确定的误差界，不能仅依据相同的 Poisson 参数判断近似精度。

## 25.3　稀有事件阵列的总变差收敛

**推论 25.3（稀有事件阵列的全分布收敛）。** 对一列相互独立的 Bernoulli 数组，每一行内部独立、参数记为 $p_{n,i}$。如果 $\lambda_n=\sum_i p_{n,i}\to\lambda<\infty$ 且 $\max_i p_{n,i}\to0$，则和的分布在总变差距离下趋于 $\operatorname{Pois}(\lambda)$。

**证明。** 第一项误差由 (25.2) 不超过 $(\max_i p_{n,i})\lambda_n$，趋零。对两个非负的 Poisson 均值 $\lambda_n,\lambda$，先构造均值较小的 Poisson 随机变量，再加上一个独立的、均值为参数差的 Poisson 随机变量，即得均值较大的变量。这种配对不一致的概率为 $1-e^{-|\lambda_n-\lambda|}$，因此总变差也趋零。用三角不等式合并两项，得所求。

缺少独立性条件时，结论一般不成立。取 $X_1=\dots=X_n=B$，其中 $B\sim\operatorname{Bernoulli}(1/n)$。各变量的成功概率趋于零，总期望等于一，但 $W=nB$ 且 $\mathbb P(W=0)=1-1/n\to1$，不同于 $\operatorname{Pois}(1)$ 在零点的概率质量 $e^{-1}$。该反例中各指标完全依赖；[下一章](26_local_dependence_poisson_stein_bounds.md)研究仅在局部邻域存在依赖关系的情形。

## 习题

[查看本章题解](SOLUTIONS.md#第二十五章)

<div data-mb-exercise="ch25-ex01">

**练习 25.1。** 三个独立 Bernoulli 试验的成功概率分别为 $0.04,0.07,0.09$。利用 Poisson 近似求至少两次成功的概率及式 (25.2) 的平方和误差界，并由独立性直接计算精确概率。

</div>

<div data-mb-exercise="ch25-ex02">

**练习 25.2。** $n$ 次独立试验各有成功概率 $c/n$，$c>0$ 固定。给出总变差上界；再比较完全无成功事件的精确概率与 $e^{-c}$，说明总误差的 $1/n$ 阶一般不能改成 $o(1/n)$。

</div>

<div data-mb-exercise="ch25-ex03">

**练习 25.3。** 设相互独立的 Bernoulli 随机变量的成功概率之和为 $0.72$，平方和为 $0.018$。若采用均值为 $0.6$ 的 Poisson 分布近似其和的分布，求任意事件的绝对概率误差上界，并说明仅比较两种分布的均值会遗漏哪一项误差。

</div>

<div data-mb-exercise="ch25-ex04">

**练习 25.4。** $X_0$ 的成功概率为 $1/2$，其余 $n$ 个独立 Bernoulli 变量的成功概率均为 $1/n$，且均与 $X_0$ 独立。求成功总数为零的概率极限，说明其分布不能在总变差距离下收敛至 $\operatorname{Pois}(3/2)$，并确定其极限分布。

</div>

<div data-mb-exercise="ch25-ex05">

**练习 25.5。** 将相互独立的 Bernoulli 随机变量的指标集合预先划分为 $r$ 个互不相交的组，各组统计其成功次数。证明所得计数向量的联合分布可由 $r$ 个相互独立的 Poisson 随机变量的联合分布近似，各 Poisson 参数取相应组的成功概率之和，且总变差距离仍不超过 $\sum_i p_i^2$。

</div>

## 继续阅读

Lucien Le Cam，[An Approximation Theorem for the Poisson Binomial Distribution](https://msp.org/pjm/1960/10-4/pjm-v10-n4-p11-p.pdf)，Pacific Journal of Mathematics，1960。
