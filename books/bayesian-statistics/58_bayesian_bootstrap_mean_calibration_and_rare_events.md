# 第五十八章　贝叶斯自助什么时候能校准均值，什么时候会完全错过稀有事件

贝叶斯自助把经验分布的概率质量随机摇一摇。对均值这样的线性函数，这些变化可以接近真实反复抽样的不确定性；若目标是某类稀有记录的概率，没抽中时却连这类位置都不在支持里。本章证明均值的条件中心极限与区间覆盖，再用“样本量增大、事件概率同比减小”的模型给出两者分道扬镳的精确原因。

## 58.1 峰值不独占波动时，权重扰动趋于正态

给定一列确定表 $z_{n,1},\ldots,z_{n,n}$，记 $\bar z_n$ 与 $s_n^2=n^{-1}\sum_i(z_{n,i}-\bar z_n)^2$。仅在新抽的权重 $E_i$（独立单位指数）上取概率。设

$$
 T_n=\frac{\sum_i E_i z_{n,i}}{\sum_i E_i},\qquad
 s_n^2\longrightarrow\sigma^2\in(0,\infty),\qquad
 \max_i|z_{n,i}-\bar z_n|/\sqrt n\longrightarrow0.
 \tag{58.1}
$$

**定理 58.1（均值的条件极限）。** 对满足（58.1）的表，$\sqrt n(T_n-\bar z_n)$ 在贝叶斯自助随机化下趋于 $N(0,\sigma^2)$。

**证明。** 用 $\sum_i(z_{n,i}-\bar z_n)=0$，可将中心化的量写成

$$
 \sqrt n(T_n-\bar z_n)=
 \frac{n^{-1/2}\sum_i(E_i-1)(z_{n,i}-\bar z_n)}
 {n^{-1}\sum_i E_i}.
$$

固定这份表，分子各项独立、中心为零，总方差为 $s_n^2$。记 $\delta_n=\max_i|z_{n,i}-\bar z_n|/\sqrt n$，则对任一 $\epsilon>0$，Lindeberg 尾项和至多
$s_n^2\,E[(E_1-1)^2 1_{\{|E_1-1|>\epsilon/\delta_n\}}]$，
因为每个非零系数的绝对值不超过 $\delta_n$。该界趋零。由三角数组中心极限定理，分子趋于目标正态；分母趋于一，Slutsky 给结论。两者使用同一组指数变量，不需要独立。

## 58.2 在独立有有限方差的数据上得到频率覆盖

若 $z_{n,i}=f(X_i)$，其中 $X_i$ 独立同分布，$\theta=Ef(X)$、$\operatorname{Var}(f(X))=\sigma^2\in(0,\infty)$，强大数律给 $s_n^2\to\sigma^2$ 几乎必然。有限二阶矩还保证对任何 $\epsilon>0$，

$$
 \sum_iP(|f(X_i)|>\epsilon\sqrt i)
 \le \epsilon^{-2}E[f(X)^2]<\infty.
$$

由 Borel–Cantelli，$|f(X_i)|/\sqrt i\to0$ 几乎必然；将取最大值时的有限前缀和其后分开，即得 $\max_{i\le n}|f(X_i)|/\sqrt n\to0$。加上 $\bar z_n/\sqrt n\to0$，两个条件同时成立。

**推论 58.2（自助等尾区间的均值覆盖）。** 若 $0<a<b<1$，记固定原数据得到的 $T_n$ 的两个条件分位数为 $q_{n,a},q_{n,b}$，则
$$
 \sqrt n(q_{n,a}-\bar z_n)\to \sigma z_a,\qquad
 \sqrt n(q_{n,b}-\bar z_n)\to \sigma z_b
$$
几乎必然成立，其中 $z_a,z_b$ 是标准正态相应分位数；在反复抽取原数据时，真均值 $\theta$ 落入区间 $[q_{n,a},q_{n,b}]$ 的概率趋于 $b-a$。

**证明。** 在满足条件的一条数据轨迹上应用定理 58.1。极限正态分布连续严格递增，所以其各内部分位数也收敛，可在目标分位点左右两侧固定点夹逼。再用通常的样本均值中心极限定理，$\sqrt n(\theta-\bar z_n)/\sigma$ 也趋于标准正态；两个随机分位阈值已收敛为常数，故区间内概率趋于 $\Phi(z_b)-\Phi(z_a)=b-a$。这个结论是有限方差下对固定总体、均值目标的渐近结论，不是所有后验泛函的统一覆盖定理。

## 58.3 稀有事件仍可能在支持之外

对事件 $A$，设 $K_n$ 是 $n$ 条数据中命中 $A$ 的次数。贝叶斯自助质量 $P_{\mathrm{BB}}(A)$ 的条件律是 $\operatorname{Beta}(K_n,n-K_n)$（$K_n=0$ 或 $n$ 时为对应的端点常数）。在固定真实概率 $p\in(0,1)$ 下，漏掉该事件的概率 $(1-p)^n$ 趋零，上一节可以应用于指示变量。但若每个 $n$ 的真实概率是 $p_n=\lambda/n$、$\lambda>0$ 固定，$K_n$ 的边缘趋于 $\operatorname{Poisson}(\lambda)$，所以以渐近概率 $e^{-\lambda}$，后验仍全部集中在零，而真实 $p_n$ 是正的。此时任何通常的后验等尾区间都会在这些样本上漏掉 $p_n$。

还可直接看局部刻度。给定 $K_n=k\ge1$ 固定，使用独立 Gamma 变量 $G\sim\Gamma(k,1)$ 与 $H_n\sim\Gamma(n-k,1)$，比例 $G/(G+H_n)$ 即后验事件质量。由于 $H_n/n\to1$ 依概率，$nP_{\mathrm{BB}}(A)$ 的条件律趋于 $\Gamma(k,1)$；若 $k=0$ 则退化为零。这种有限命中数下的 Gamma 后验与均值的正态极限是两个不同的实验。用固定正先验质量也许会避免点质量为零，但会在这同一尺度上留下不可忽略的先验作用，绝不能把它当成无需检验的覆盖修复。

## 习题

[查看本章题解](SOLUTIONS.md#第五十八章)

<div data-mb-exercise="ch58-ex01">

**练习 58.1（平衡的两个观测值）。** 令 $n$ 为偶数，表中一半 $z_{n,i}=-1$、一半 $+1$。证明条件极限是标准正态，并把 $T_n$ 的精确条件分布写成一个 Beta 变量的仿射变换。

</div>

<div data-mb-exercise="ch58-ex02">

**练习 58.2（最大单条记录不压过总波动）。** 细证二阶矩有限时，$\sum_iP(|f(X_i)|>\epsilon\sqrt i)\le \epsilon^{-2}E[f(X)^2]$，再由此推出 $\max_{i\le n}|f(X_i)|/\sqrt n\to0$ 几乎必然。

</div>

<div data-mb-exercise="ch58-ex03">

**练习 58.3（区间的两个阈值为什么可以随机）。** 假定已知 $A_n\to a$、$B_n\to b$ 依概率，$T_n\Rightarrow T$ 且 $T$ 的分布在 $a,b$ 连续。证明 $P(A_n\le T_n\le B_n)\to P(a\le T\le b)$，其中 $a<b$。解释与推论 58.2 的关系。

</div>

<div data-mb-exercise="ch58-ex04">

**练习 58.4（只有两次命中的局部分布）。** 在 $p_n=\lambda/n$ 的情形中，给定 $K_n=2$，计算 $nP_{\mathrm{BB}}(A)$ 的条件极限和极限均值。给定 $K_n=0$ 和无条件时出现退化后验的概率各是什么？

</div>

<div data-mb-exercise="ch58-ex05">

**练习 58.5（留一点先验质量会发生什么）。** 在事件 $A$ 上有先验浓度 $\alpha H(A)=a>0$，总浓度 $\alpha$ 固定。给定 $K_n=k$ 固定，求 $nP_\alpha(A)$ 的条件后验极限。它和贝叶斯自助相比改变了什么，仍不能凭此宣称什么？

</div>
