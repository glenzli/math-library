# 第五章　预测窗口重叠时，平均分的方差从哪里来

今天的预报比较未来三天的发电量，明天的预报也比较未来三天。即便每天的实况波动相互独立，两次验证仍共用了两天的实况。评分差连起来以后，问题不再只是每个差值本身有多大波动，而是这些波动在取平均时有多少会叠在一起。

沿用[第四章](04_paired_forecast_scores.md)的同一结局配对：先算 $D_t=A_t-B_t$，再估计目标差 $\mu=\mathbb E D_t$。本章假定评分差的相依性只跨越有限个时点。这样既能精确推导协方差的作用，也能说明哪些步骤不能直接推广到无限记忆的序列。

## 5.1 平均差的方差还有跨期项

**定义 5.1（平稳、有限长相依与长程方差）。** 设 $(D_t)_{t\in\mathbb Z}$ 为严格平稳序列，即任意有限个时点的联合分布平移后不变。假定有有限二阶矩，令 $\mu=\mathbb E D_0$，$\gamma_k=\operatorname{Cov}(D_0,D_k)$。给定非负整数 $m$。若对任意两个非空有限指标集 $I,J$，只要 $\min_{i\in I,j\in J}|i-j|>m$，两组随机向量 $(D_i)_{i\in I}$、$(D_j)_{j\in J}$ 就独立，则称序列为 **$m$ 依赖**。此时 $|k|>m$ 时 $\gamma_k=0$，定义长程方差为
$$
\sigma_\star^2=\gamma_0+2\sum_{k=1}^m\gamma_k.
$$
这里严格平稳要求的不只是均值与方差恒定；$m$ 依赖也不只是远距离协方差恰好为零。

**命题 5.2（样本长度与滞后权重）。** 在定义 5.1 的条件下，对任意正整数 $n$，
$$
\bar D_n=\frac1n\sum_{t=1}^n D_t,\qquad
n\operatorname{Var}(\bar D_n)=
\gamma_0+2\sum_{k=1}^{\min(m,n-1)}\left(1-\frac{k}{n}\right)\gamma_k.
$$
因此 $n\operatorname{Var}(\bar D_n)\to\sigma_\star^2$，且 $\sigma_\star^2\ge0$。较远的滞后乘数不是模型假设，而是有限样本中还剩多少对可以相隔这么远。

**证明。** 将总和的方差展开。对角线上有 $n$ 项，每项都是 $\gamma_0$。对 $1\le k\le n-1$，恰有 $n-k$ 个有序对满足 $s-t=k$。它们的协方差按平稳性均为 $\gamma_k$；把次序反过来再得同样多项。$k>m$ 时协方差为零。除以 $n$ 即得到 $n\operatorname{Var}(\bar D_n)$ 的公式。固定 $m$ 时每个乘数趋于 $1$，所以极限为 $\sigma_\star^2$；每个有限样本方差都非负，极限也非负。

**例 5.3（相邻波动相加或相消）。** 设 $\varepsilon_t$ 独立同分布，均值 $0$，方差 $\tau^2>0$。考虑
$$
D_t=\mu+\varepsilon_t+\theta\varepsilon_{t-1},\qquad \theta\in\mathbb R.
$$
整体平移不改变创新序列的联合律，故 $D_t$ 严格平稳。两组时点相隔超过 $1$ 时使用互不相交的创新，故是 $1$ 依赖的。由各创新的独立性，
$$
\gamma_0=(1+\theta^2)\tau^2,\qquad
\gamma_1=\theta\tau^2,\qquad
\sigma_\star^2=(1+\theta)^2\tau^2.
$$
若取 $\theta=1$，只用 $\gamma_0/n$ 会把渐近方差低估为一半。若取 $\theta=-1$，则均值偏差为 $(\varepsilon_n-\varepsilon_0)/n$，方差精确等于 $2\tau^2/n^2$，反比独立公式的 $2\tau^2/n$ 小。后一个例子表明，单点的分数差有波动，不代表把它们加总后还保持同一量级的波动。

## 5.2 为什么可以用分块得到正态极限

隔开超过 $m$ 的样本块就独立。若只保留彼此分离的一小批单点，确实容易恢复独立性，但会丢掉很多有用数据。下述证明把每个保留块变长，中间只留下足够让各块分离的间隔。间隔对方差的贡献可以用上一节的计数方法控制。

**定理 5.4（有界有限依赖序列的中心极限定理）。** 在定义 5.1 的条件下，另假设存在 $M<\infty$ 使 $|D_t-\mu|\le M$ 几乎处处成立。若 $\sigma_\star^2>0$，则
$$
\sqrt n(\bar D_n-\mu)\ \xrightarrow{\mathcal D}\ N(0,\sigma_\star^2).
$$
若 $\sigma_\star^2=0$，同一个标准化量趋于 $0$，且是均方收敛；不应再除以 $\sigma_\star$。

**证明。** 零方差情形直接由命题 5.2 得到。现在令 $b_n=\lfloor n^{1/3}\rfloor$，从 $1,\ldots,n$ 中每取一块连续的 $b_n$ 项就跳过 $m$ 项，取 $k_n=\lfloor n/(b_n+m)\rfloor$ 个完整的“块加间隔”。令 $B_{n,j}$ 为第 $j$ 个保留块的中心化和，$T_n=\sum_{j=1}^{k_n}B_{n,j}$。各块相互独立：每个新块与所有此前保留指标的并集相隔超过 $m$。各块均值为零，由严格平稳性有相同的方差。按命题 5.2，
$$
s_n^2:=\operatorname{Var}(T_n)=
k_n b_n\left[\gamma_0+
2\sum_{k=1}^{\min(m,b_n-1)}(1-k/b_n)\gamma_k\right],\qquad
s_n^2/n\longrightarrow \sigma_\star^2.
$$
极限中用到了 $b_n\to\infty$，以及被删去的比例趋于零，即 $k_n b_n/n\to1$。

每块绝对值不超过 $Mb_n$，所以 $\max_j |B_{n,j}|/s_n\to0$；事实上这是由 $b_n=o(\sqrt n)$ 得到的确定性上界。对每个固定的 $\epsilon>0$，当 $n$ 足够大时，独立三角阵 Lindeberg 条件中的各项
$\mathbb E[(B_{n,j}/s_n)^2\mathbf 1_{\{|B_{n,j}|/s_n>\epsilon\}}]$
全部为零。又因总方差标准化为 $1$，Lindeberg 中心极限定理给出 $T_n/s_n\Rightarrow N(0,1)$。

最后令 $J_n$ 为丢下的指标集合，包括块间的间隔和末尾不足一段的余项，满足 $|J_n|\le k_n m+(b_n+m)=o(n)$。对任何一个被丢下的指标，其协方差只可能与两侧各 $m$ 项不为零，因此
$$
\operatorname{Var}\left(\sum_{t\in J_n}(D_t-\mu)\right)
\le |J_n|\left(\gamma_0+2\sum_{k=1}^m|\gamma_k|\right).
$$
除以 $n$ 后趋于零，故遗漏和除以 $\sqrt n$ 在均方中趋于零。将保留和与遗漏和相加，用 Slutsky 定理及 $s_n/\sqrt n\to\sigma_\star$ 得到所述结论。

## 5.3 先估协方差，再给平均差配区间

若从评分差的构造知道一个有效相依上限 $m$，只需估计直到第 $m$ 阶的协方差。比如一个统计量只依赖最近 $h$ 份独立观测，那么相隔 $h$ 个时点以后，两个窗口不再共享观测，$m=h-1$ 就是上限。天气序列等原始观测若本身还有时间相关，则窗口不重叠并不足以给出这个上限。

**命题 5.5（固定滞后的方差估计和区间）。** 沿用定理 5.4 的有界假设，且 $m$ 已知或是事前给定的有效固定上限。对于 $n>m$，令
$$
\widehat\gamma_k=\frac1n\sum_{t=1}^{n-k}
(D_t-\bar D_n)(D_{t+k}-\bar D_n),\quad 0\le k\le m,\qquad
\widehat v_n=\widehat\gamma_0+2\sum_{k=1}^m\widehat\gamma_k.
$$
则 $\widehat\gamma_k$ 依概率收敛到 $\gamma_k$，$\widehat v_n$ 依概率收敛到 $\sigma_\star^2$。若 $\sigma_\star^2>0$，在 $\widehat v_n>0$ 时以
$$
[\bar D_n-z_{1-\alpha/2}\sqrt{\widehat v_n/n},\
 \bar D_n+z_{1-\alpha/2}\sqrt{\widehat v_n/n}]
$$
估计 $\mu$ 的区间，覆盖率趋于 $1-\alpha$，其中 $0<\alpha<1$ 且 $z_{1-\alpha/2}$ 是标准正态分位数。有限样本的 $\widehat v_n$ 可能不为正；该事件概率趋于零，在其上不必报告上述正态区间。

**证明。** 先把 $\widehat\gamma_k$ 中的 $\bar D_n$ 换为真实均值 $\mu$。令 $H_t=(D_t-\mu)(D_{t+k}-\mu)$；它有均值 $\gamma_k$，并因原序列平稳而平稳。两组 $H_t$ 的指标相隔超过 $m+k$ 时，它们涉及的所有原先 $D_t$ 指标也一定相隔超过 $m$，故 $H_t$ 是 $(m+k)$ 依赖的。由命题 5.2 应用于 $H_t$，$n^{-1}\sum_{t=1}^{n-k}H_t$ 的方差为 $O(1/n)$，其均值为 $(1-k/n)\gamma_k$，故它依概率收敛到 $\gamma_k$。

用 $\bar D_n$ 代替 $\mu$ 后，每项的变化是
$$
-(\bar D_n-\mu)\bigl((D_t-\mu)+(D_{t+k}-\mu)\bigr)+(\bar D_n-\mu)^2.
$$
因为各中心化值都不超过 $M$（绝对值），全部变化经 $1/n$ 平均后，绝对值最多为 $2M|\bar D_n-\mu|+|\bar D_n-\mu|^2$。命题 5.2 已给出 $\bar D_n$ 的方差趋于零，因此这项也依概率趋于零。有限求和给出 $\widehat v_n$ 的一致性。最后，若 $\sigma_\star^2>0$，则 $\Pr(\widehat v_n\le0)\to0$；利用定理 5.4 与 Slutsky 定理，用 $\sqrt{\widehat v_n}$ 替换正的 $\sigma_\star$，得标准正态极限。区间端点在极限分布下无原子，便得到覆盖率结论。

这一次估计的不是每天的方差，而是每天的方差加上相邻各天对同一个平均数的贡献。用样本图判断是否近似平稳，或者在不知道 $m$ 时怎样设置随样本量变化的权重，需要另外的假设与分析。不能只凭有限样本里远滞后的样本协方差接近零，就把它们当作独立。

## 习题

[查看本章题解](SOLUTIONS.md#第五章)

<div data-mb-exercise="ch05-ex01">

**练习 5.1（重叠窗口的精确误差）。** 设 $\varepsilon_t$ 独立同分布，均值 $0$，方差 $\tau^2>0$，令 $D_t=h^{-1}\sum_{a=0}^{h-1}\varepsilon_{t-a}$，其中 $h\ge1$ 是整数。求所有非负滞后的 $\gamma_k$、长程方差、$n\ge h$ 时的 $n\operatorname{Var}(\bar D_n)$。当只用 $\gamma_0$ 来近似长程方差时，渐近方差被乘以了什么因子？

</div>

<div data-mb-exercise="ch05-ex02">

**练习 5.2（不相关仍可能相依）。** 令 $\varepsilon_t$ 独立地等概率取 $-1,1$，设 $D_t=\varepsilon_t(1+\varepsilon_{t-1})$。证明该序列严格平稳且 $1$ 依赖，求 $\gamma_0,\gamma_1$，并用具体事件证明 $D_t$ 与 $D_{t+1}$ 不独立。它的长程方差是否恰等于单期方差？

</div>

<div data-mb-exercise="ch05-ex03">

**练习 5.3（保留块要多长）。** 在定理 5.4 的正长程方差情形中，把块长换成正整数 $b_n\to\infty$ 且 $b_n/\sqrt n\to0$。逐一核对总方差、Lindeberg 条件和遗漏和的方差界仍成立。若取 $b_n=\lfloor\sqrt n\rfloor$，哪个估计不再足以验证原证明的某个条件？这是否推翻该定理的结论？

</div>

<div data-mb-exercise="ch05-ex04">

**练习 5.4（负的样本长程方差）。** 用 $m=1$，$n=3$，数据 $(1,-2,1)$ 计算命题 5.5 中的 $\widehat\gamma_0,\widehat\gamma_1,\widehat v_3$。构造一个满足命题假设且 $\sigma_\star^2>0$ 的过程，使该观测具有正概率。解释为何有限样本的负值并不和一致性矛盾，也不能报告一个带实数标准误的正态区间。

</div>

<div data-mb-exercise="ch05-ex05">

**练习 5.5（每隔一期取样，能换来多少精度）。** 沿用例 5.3，从 $1,\ldots,2n$ 中只保留奇数项。证明保留项独立同分布，计算这份均值的方差。把它与全 $2n$ 项均值的方差比较，在共同的 $2n$ 倍方差尺度下求两者极限的差。在哪个 $\theta$ 下这两个极限刚好相等？

</div>
