# 第三十九章　已经把参数信息汇总好了，剩下的形状还会跟这份汇总一起变吗

同一批寿命资料可以看作总时长，也可以看每件东西占总时长的比例。改动计时单位，前者跟着变，后者完全不变。仅仅知道比例的分布不含未知参数，还不能马上说它与总时长独立。本章给出一条更强的条件：当汇总既充分又完备时，任何分布不随参数变的统计量，都会和这份汇总分开。

## 39.1 什么叫没有参数的抽样分布

在参数族 $\{P_\theta\}$ 中，若统计量 $A$ 的边缘分布不依赖 $\theta$，称它为**辅助统计量**。它不一定是常数；一批数据去除共同的地点偏移，或除去共同的尺度，常能得到这种有波动的量。辅助性只谈边缘分布，不谈与别的量的依赖。

沿用[第十一章](11_sufficient_statistics_and_unbiased_estimation.md)的充分性、完备性概念。样本 $X$ 取值于 Borel 空间 $\mathcal X$，统计量 $S,A$ 是 $X$ 的可测函数。这里的充分性要求存在共同的概率核 $K(s,D)$，其中 $s$ 是 $S$ 的取值，$D\subseteq\mathcal X$ 为任意可测集。对固定 $s$，$K(s,\cdot)$ 是 $\mathcal X$ 上的概率测度。对固定 $D$，$K(\cdot,D)$ 可测，而且对每个参数 $\theta$，$K(S,D)$ 都是 $P_\theta(X\in D\mid\sigma(S))$ 的版本。条件概率的检验式见[第五十一章](51_conditional_expectation_and_observed_information.md)定义 51.1。完备性则指，任一在各参数下均可积的 $g(S)$，若在每个参数下期望都为零，就在每个参数下几乎必然为零。

**定理 39.1（Basu：完备充分量与辅助量独立）。** 若 $S$ 完备且充分，$A$ 辅助，则每个 $P_\theta$ 下 $S$ 和 $A$ 独立。

**证明。** 固定 $A$ 的任意可测事件 $B$，记 $p_B=P_\theta(A\in B)$，它与 $\theta$ 无关。由充分性，给定 $S$ 的概率 $P_\theta(A\in B\mid S)$ 可写为同一个函数 $h_B(S)$。全期望给 $\mathbb E_\theta[h_B(S)-p_B]=0$ 对所有 $\theta$ 成立；函数有界，故由完备性，$h_B(S)=p_B$ 在每个参数下几乎必然成立。于是对任意 $S$ 的事件 $C$，
$$
 P_\theta(S\in C,A\in B)
 =\mathbb E_\theta[1_{\{S\in C\}}h_B(S)]
 =P_\theta(S\in C)\,p_B .
$$
这就是独立性。充分性把条件概率做成了同一个函数，完备性再由所有参数下的平均相同推出其值几乎处处相同；两步各有用途。

不能从充分性单独得到结论。若观测由随 $\theta$ 变化的 $X$ 和一个独立公平币 $U$ 组成，取 $S=(X,U)$ 当然充分，$A=U$ 也辅助，却不独立：$A$ 就是 $S$ 的一部分。这个 $S$ 不完备，因为 $U-1/2$ 均值恒为零，却不是零变量。

## 39.2 能用指数重新称重时，完备性怎样检查

一种常用核对来自变换唯一性。设有限符号测度 $\eta$ 在实轴上满足 $\int e^{a|s|}\,|\eta|(\mathrm ds)<\infty$（某个 $a>0$），且 $\int e^{ts}\,\eta(\mathrm ds)=0$ 对零附近的每个实数 $t$ 成立，则 $\eta=0$。事实上，$F(z)=\int e^{zs}\,\eta(\mathrm ds)$ 在条带 $|\operatorname{Re}z|<a$ 上全纯。在任一条带内点附近选 $b<a$ 使实部的绝对值都小于 $b$，差商由 $|s|e^{b|s|}$ 支配。这个函数对 $|\eta|$ 可积，因为 $|s|e^{-(a-b)|s|}$ 有界，所以可在积分下求复导数。$F$ 在含零的实区间上为零，由[全纯函数恒等定理](https://github.com/glenzli/math-library/blob/3d168f1f9c5c91646fef8acdae71728fced63090/books/complex-analysis/05_zeros_and_identity_theorem.md#L69)，$F$ 在整个条带上为零，特别是 $F(it)=0$ 对实数 $t$ 成立。$\eta$ 的正、负部分由 $F(0)=0$ 有相同总质量。若该质量为正，归一化成两个概率，两者的特征函数由 $F(it)=0$ 相同。按[第十章定理 10.2](10_de_moivre_laplace_from_characteristic_functions.md)的唯一性，这两个概率相等，所以 $\eta=0$。质量为零时结论也成立。

**例 39.2（正态位置）。** 设 $n\ge2$，$X_i$ 独立同分布于 $N(\mu,\sigma^2)$，$\sigma^2>0$ 已知且 $\mu$ 可取任意实数。取 $S=\bar X$，残差向量 $A=(X_i-\bar X)_{i=1}^n$ 的分布 $Q$ 不随 $\mu$ 变。按[第十九章定理 19.1](19_exact_normal_confidence_and_prediction.md)的正交换基，$S$ 用第一条坐标轴，$A$ 只用其余独立坐标。故给定 $S=s$ 时，样本的共同条件核是 $K(s,D)=\int\mathbf1_D(s\mathbf1_n+a)\,Q(\mathrm da)$，其中 $\mathbf1_n$ 是全一向量。独立性与 $X=S\mathbf1_n+A$ 给出条件概率检验式，所以 $S$ 充分。

$S$ 的方差为 $v=\sigma^2/n$，从 $\mu=0$ 的密度到 $\mu$ 的密度，乘子是 $e^{\mu S/v-\mu^2/(2v)}$。若 $\mathbb E_\mu g(S)=0$ 对所有 $\mu$ 成立，把 $g(s)$ 乘入零均值的基准测度得符号测度 $\eta$。$g$ 在所有位置参数下可积，所以 $\int e^{ts}|\eta|(\mathrm ds)<\infty$ 对任意实 $t$ 成立。将 $t=\pm a$ 两式相加可上界 $\int e^{a|s|}|\eta|(\mathrm ds)$。同一密度乘子又给出 $\int e^{ts}\eta(\mathrm ds)=0$。由变换唯一性，$g$ 在基准分布下几乎处处为零。各位置下的分布都对基准分布绝对连续，所以 $S$ 完备。这样也可用定理 39.1 从完备充分性和辅助性得到样本均值与残差向量独立。

**例 39.3（指数尺度）。** 设 $n\ge2$，$X_i$ 独立同分布于速率 $\lambda>0$ 的指数律，$S=\sum_iX_i$。[第四十章式（40.1）](40_exponential_proportions_spacings_and_exact_maximum_test.md)直接从联合密度得出 $S$ 与比例向量 $U=X/S$ 独立，且 $U$ 的分布 $Q$ 与 $\lambda$ 无关。于是 $K(s,D)=\int\mathbf1_D(su)\,Q(\mathrm du)$ 给出样本的共同条件核，故 $S$ 充分。$S$ 的分布为形状 $n$、速率 $\lambda$ 的 Gamma 律。以 $\lambda=1$ 的律为基准，密度乘子为 $\lambda^n e^{-(\lambda-1)S}$。$g(S)$ 在各参数下可积，给出乘基准测度所得符号测度在零附近的绝对指数矩。零均值条件使其变换在同一区间为零。变换唯一性与各速率下分布的绝对连续性随即证明 $S$ 完备。

而 $U_i=X_i/S$ 同时放大所有 $X_i$ 时不变，$\lambda X_i$ 又具有固定的速率 1 指数分布，故整组比例 $U$ 是辅助统计量。Basu 定理说明比例形状与总时长独立；下一章从坐标变换进一步读出比例的联合分布，并给一个尺度无关的检验。

## 习题

[查看本章题解](SOLUTIONS.md#第三十九章)

<div data-mb-exercise="ch39-ex01">

**练习 39.1。** 假设只知道对某一固定参数 $\theta_0$，函数 $h_B(S)-p_B$ 的期望为零。能否用完备性推出它在 $\theta_0$ 下几乎必然为零？给一个均值为零而不恒为零的例子，并指出 Basu 证明到底用到了什么。

</div>

<div data-mb-exercise="ch39-ex02">

**练习 39.2。** 对 39.1 节的公平币例核对：$S$ 充分；$A$ 辅助；$S$ 不完备；二者确实不独立。

</div>

<div data-mb-exercise="ch39-ex03">

**练习 39.3。** 在例 39.2 中直接计算 $\operatorname{Cov}(\bar X,X_i-\bar X)$。如果把共同方差也当成未知参数，未归一化的残差向量仍是辅助统计量吗？

</div>

<div data-mb-exercise="ch39-ex04">

**练习 39.4。** 对例 39.3，若 $\mathbb E_\lambda g(S)=0$ 对每个 $\lambda>0$ 成立，将它写成速率 1 基准下的变换条件。为什么这一转换能证明“完备”，而不仅仅证明“充分”？

</div>

<div data-mb-exercise="ch39-ex05">

**练习 39.5。** 若实值辅助统计量 $A$ 本身就是完备充分统计量 $S$ 的函数，证明 $A$ 几乎必然等于同一个非随机常数。

</div>
