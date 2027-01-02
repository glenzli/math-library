# 第二十五章　Poisson 二项分布的耦合与 Poisson 近似

园丁在几百个盆里试种，某些盆每天只冒出一个芽的机会很小，但各盆的品种和温湿条件并不相同。要知道第二天一起冒芽的盆数，不必把成功概率硬换成同一个数，再套用二项分布。如果各盆的发芽事件独立，可以比较的是一整张不同概率的清单与一个 Poisson 随机数。本章给出一个可直接从清单计算的总误差上界：它对所有事件同时有效，不仅是均值接近或没有抽到芽的概率接近。

## 25.1　耦合与全变差距离

对可数集合上的概率 $\mu$、$\nu$，定义总变差距离
$$
d_{\rm TV}(\mu,\nu)=\sup_A|\mu(A)-\nu(A)|
=\frac12\sum_x|\mu(\{x\})-\nu(\{x\})|.
\tag{25.1}
$$
第二式是因为差值总和为零，取所有正差项便达到上确界。这里的误差是绝对概率误差；例如上界 $0.01$ 意味着任一事件的概率误差不超过一个百分点，不能直接解释为相对误差不超过 $1\%$。

**引理 25.1（一起抽样与最小不一致概率）。** 若随机变量 $U,V$ 在同一概率空间，边际分别为 $\mu,\nu$，则 $d_{\rm TV}(\mu,\nu)\le\mathbb P(U\ne V)$。反过来存在一种联合抽样，使等号成立。

**证明。** 对任意 $A$，$\mathbf1_A(U)-\mathbf1_A(V)$ 只能在两个值不相同时非零，取期望即给上界。对逆方向，在每一个点 $x$ 上以公共质量 $\min(\mu(\{x\}),\nu(\{x\}))$ 把 $U,V$ 同时置为 $x$。公共质量以外的两张剩余表具有相同总质量，且支撑互不相交，可以按归一化后的剩余表分别抽取。于是两者不一致的概率是 $1-\sum_x\min(\mu(\{x\}),\nu(\{x\}))$，与 (25.1) 相等。若公共部分已为一，直接令两者相同。

## 25.2　独立 Bernoulli 和的 Poisson 近似

**定理 25.2（独立 Bernoulli 和的 Poisson 近似）。** 设 $X_i$ 为相互独立的 Bernoulli$(p_i)$，记 $W=\sum_{i=1}^nX_i$、$\lambda=\sum_i p_i$，则
$$
d_{\rm TV}\big(\mathcal L(W),\operatorname{Pois}(\lambda)\big)
\le \sum_i p_i(1-e^{-p_i})
\le \sum_i p_i^2 .
\tag{25.2}
$$

**证明。** 比较单个 Bernoulli$(p)$ 与 Poisson$(p)$。在零点，Poisson 质量 $e^{-p}\ge1-p$；在一点，Bernoulli 的质量 $p\ge pe^{-p}$；再大的整数上只有 Poisson 有质量。因此总变差就是一点上的质量差 $p-pe^{-p}$。 用引理 25.1 为每个 $i$ 共同生成一对 $(X_i,Z_i)$，其中 $Z_i\sim\operatorname{Pois}(p_i)$，使 $\mathbb P(X_i\ne Z_i)=p_i(1-e^{-p_i})$，并令这些配对在不同 $i$ 之间独立。$Z=\sum_iZ_i$ 是 $\operatorname{Pois}(\lambda)$，如直接相乘概率生成函数所见。当每对都匹配时两个和相等，所以 $\mathbb P(W\ne Z)\le\sum_i\mathbb P(X_i\ne Z_i)$，由引理得第一界。再用 $1-e^{-p_i}\le p_i$ 得第二界。

每个 $p_i$ 不需要一样小。误差量由它们的平方累积，少数较大的概率会格外显眼。例如在 $n$ 个独立点上各有概率 $3/n$ 出现标记（$n\ge3$），总期望为三，(25.2) 给概率误差上界 $9/n$。若任意两组用了同样总期望而第二组存在不小的 $p_i$，不能只拿同一个 Poisson 均值来声称等精度；需再看误差表。

## 25.3　稀有事件阵列的全分布收敛

**推论 25.3（稀有事件阵列的全分布收敛）。** 对一列相互独立的 Bernoulli 数组，每一行内部独立、参数记为 $p_{n,i}$。如果 $\lambda_n=\sum_i p_{n,i}\to\lambda<\infty$ 且 $\max_i p_{n,i}\to0$，则和的分布在总变差距离下趋于 $\operatorname{Pois}(\lambda)$。

**证明。** 第一项误差由 (25.2) 不超过 $(\max_i p_{n,i})\lambda_n$，趋零。对两个非负的 Poisson 均值 $\lambda_n,\lambda$，先抽一个均值较小的 Poisson 值，再加一个独立的、均值为两者差的 Poisson 值得到较大者。这种配对不一致的概率为 $1-e^{-|\lambda_n-\lambda|}$，因此总变差也趋零。用三角不等式合并两项，得所求。

同样的算术若缺失独立性，可能完全失败。令 $X_1=\dots=X_n=B$，其中 $B\sim\operatorname{Bernoulli}(1/n)$。每个事件都稀有，总期望也等于一，但 $W=nB$ 且 $\mathbb P(W=0)=1-1/n\to1$，不是 $\operatorname{Pois}(1)$ 的 $e^{-1}$。所有“芽”都共享一个开关，读数实际是成团出现的。[下一章](26_local_dependence_poisson_stein_bounds.md)将区分这种全局依赖与只在几个附近位置产生的依赖。

## 习题

[查看本章题解](SOLUTIONS.md#第二十五章)

<div data-mb-exercise="ch25-ex01">

**练习 25.1。** 三盆独立冒芽概率为 $0.04,0.07,0.09$。用 Poisson 近似求至少两盆冒芽的概率，并给 (25.2) 的平方和误差上界。再用三件事的独立性算出精确概率作对照。

</div>

<div data-mb-exercise="ch25-ex02">

**练习 25.2。** $n$ 次独立试验各有成功概率 $c/n$，$c>0$ 固定。给出总变差上界；再比较完全无成功事件的精确概率与 $e^{-c}$，说明总误差的 $1/n$ 阶一般不能改成 $o(1/n)$。

</div>

<div data-mb-exercise="ch25-ex03">

**练习 25.3。** 真实清单的 Bernoulli 均值之和为 $0.72$，平方和为 $0.018$，各项独立。若方便起见用均值 $0.6$ 的 Poisson 近似，给任意事件概率误差的一个上界。只比较样本均值，会漏掉哪一项？

</div>

<div data-mb-exercise="ch25-ex04">

**练习 25.4。** $X_0$ 的成功概率为 $1/2$，其余 $n$ 个独立 Bernoulli 的成功概率各是 $1/n$，且都与 $X_0$ 独立。求总数不发生的概率极限，说明不能近似成 $\operatorname{Pois}(3/2)$。这个总数的极限分布是什么？

</div>

<div data-mb-exercise="ch25-ex05">

**练习 25.5。** 给独立的 Bernoulli 清单预先分成 $r$ 个不交组，每组报告各自的成功数。证明整个计数向量的联合分布可用 $r$ 个相互独立、分别匹配组均值的 Poisson 变量逼近，误差仍不超过全清单的 $\sum_i p_i^2$。

</div>

## 继续阅读

Lucien Le Cam，[An Approximation Theorem for the Poisson Binomial Distribution](https://msp.org/pjm/1960/10-4/pjm-v10-n4-p11-p.pdf)，Pacific Journal of Mathematics，1960。
