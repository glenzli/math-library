# 第十一章　允许偶尔跳得很大，还能不能得到正态

一份逐轮累积的读数，可能每天都由许多细小调整叠起来，却偶尔冒出一笔特别大的调整。若硬性要求每笔都小，这类数据不在第九章的定理之内。需要检查的是，大笔调整在当前信息下还占多少平方波动，而不是它理论上能跳多远。本章把可能过大的单步剥下来，再把剩下的小步重新居中。整个操作必须在每一步读数揭晓前先决定预算是否还能承受，这样误差才能作为鞅控制，而不是事后挑几条看起来顺眼的路径。

## 11.1 过去已经知道多少大跳方差

仍用三角阵 $d_{n,k}$、滤过 $\mathcal F_{n,k}$ 和末步 $m_n$，每个差值平方可积，并有 $\mathbb E[d_{n,k}\mid\mathcal F_{n,k-1}]=0$。写
$$
S_{n,k}=\sum_{j\le k}d_{n,j},\quad
V_{n,k}=\sum_{j\le k}\mathbb E[d_{n,j}^2\mid\mathcal F_{n,j-1}].
$$
对固定门槛 $\varepsilon>0$，记
$$
\ell_{n,k}(\varepsilon)
=\mathbb E[d_{n,k}^2\mathbf1_{\{|d_{n,k}|>\varepsilon\}}\mid\mathcal F_{n,k-1}],
\qquad
L_n(\varepsilon)=\sum_{k=1}^{m_n}\ell_{n,k}(\varepsilon).
$$
**条件 Lindeberg 条件**是：对每个 $\varepsilon>0$，$L_n(\varepsilon)\to0$ 依概率。它没有限制单步的可能范围，也没有要求 $\mathbb E L_n(\varepsilon)\to0$。关键是这里先取了给定该步过去信息的期望，留下一个可以在步前记账的随机数。

## 11.2 截断之后要再次居中

**命题 11.1（统一小跳近似）。** 若满足条件 Lindeberg 条件，则可在同一滤过下构造鞅差 $y_{n,k}$，满足 $|y_{n,k}|\le b_n$，其中 $b_n\downarrow0$ 为确定常数。若 $S^y,V^y$ 为相应的部分和与可预测方差，则
$$
\max_{k\le m_n}|S_{n,k}-S^y_{n,k}|\to0,\qquad
\max_{k\le m_n}|V_{n,k}-V^y_{n,k}|\to0
\quad\text{依概率}.
\tag{11.1}
$$

**证明。** 取严格递增的整数 $N_j$，使 $n\ge N_j$ 时 $\Pr(L_n(1/j)>j^{-4})\le1/j$。令 $\varepsilon_n=1/j,\eta_n=j^{-4}$ 在 $N_j\le n<N_{j+1}$，有限个较早的行任选正数。这给 $\varepsilon_n,\eta_n\downarrow0$，且 $\Pr(L_n(\varepsilon_n)>\eta_n)\to0$。以下省略 $\ell_{n,k}$ 中的门槛。设
$$
I_{n,k}=\mathbf1_{\{\sum_{j\le k}\ell_{n,j}\le\eta_n\}},\qquad
q_{n,k}=d_{n,k}\mathbf1_{\{|d_{n,k}|\le\varepsilon_n\}},
\qquad
y_{n,k}=I_{n,k}\big(q_{n,k}-\mathbb E[q_{n,k}\mid\mathcal F_{n,k-1}]\big).
$$
当前 $\ell_{n,k}$ 也是 $\mathcal F_{n,k-1}$ 可测的，因此放进预算并不偷看当前跳值。超过预算的那步及后续都丢弃，故 $\sum_k I_{n,k}\ell_{n,k}\le\eta_n$。$y$ 已经重新居中，且有确定幅度界 $2\varepsilon_n$。

由 $d$ 的条件均值为零，差 $I_{n,k}d_{n,k}-y_{n,k}$ 就是被删掉的大跳减去其条件均值，再乘 $I_{n,k}$。它的条件方差至多 $I_{n,k}\ell_{n,k}$，故其整行部分和之差的平方最大值的期望至多 $4\eta_n$，这是鞅差平方等距和 [Doob 最大不等式](06_doob_lp_maximal_inequality.md)的直接结果。另一方面，若 $v_{n,k}$ 是原条件方差，$v^y_{n,k}$ 是新条件方差，则
$$
I_{n,k}v_{n,k}-v^y_{n,k}
=I_{n,k}\left(\ell_{n,k}
+\big(\mathbb E[q_{n,k}\mid\mathcal F_{n,k-1}]\big)^2\right)
\le 2I_{n,k}\ell_{n,k}.
$$
最后一步因 $\mathbb E q$ 的条件值是大跳条件均值的相反数，条件 Cauchy–Schwarz 将其平方界在 $\ell_{n,k}$ 下。故累积方差差至多 $2\eta_n$。在 $L_n(\varepsilon_n)\le\eta_n$ 的高概率事件上，所有 $I$ 均为 $1$，将两个界转回未作预算截停的原过程，得到式（11.1）。这一步并不要求总方差收敛，也没有要求大跳方差的无条件期望趋零。 $\square$

## 11.3 大跳不占方差，原终点也服从中心极限定理

**定理 11.2（条件 Lindeberg 鞅中心极限定理）。** 若 $V_{n,m_n}\to\sigma^2$ 依概率，其中 $\sigma^2\ge0$ 为有限常数，且条件 Lindeberg 条件成立，则
$$
S_{n,m_n}\Rightarrow N(0,\sigma^2).
\tag{11.2}
$$

**证明。** 命题 11.1 给出一致小跳的 $y$，且 $V^y_{n,m_n}\to\sigma^2$ 依概率。对 $y$ 用[定理 9.2](09_martingale_clt_for_small_increments.md)；再由末步的差趋于零依概率，将弱极限转回 $S_{n,m_n}$。不需要逐行的末端二阶矩收敛，也不需要各步独立。 $\square$

只知道 $V_{n,m_n}$ 接近常数仍不够：如果每一步有 $1/n$ 的概率贡献近似为 $1$ 的正跳，方差可以趋于 $1$，但一整行仍保留泊松型的大跳计数。见练习 11.3。历史来源可参阅 [Brown 的鞅中心极限定理论文](https://doi.org/10.1214/aoms/1177693494)。

## 习题

<div data-mb-exercise="ch11-ex01">

**练习 11.1。** 证明若 $\sum_{k\le m_n}\mathbb E|d_{n,k}|^4\to0$，则条件 Lindeberg 成立。应用到独立的 $d_{n,k}\sim N(0,1/n)$、$m_n=n$，并核对原和的精确分布。

</div>

<div data-mb-exercise="ch11-ex02">

**练习 11.2。** 第 $n$ 行开始时已知一个标记，稀有标记概率 $1/n$。若无标记，取 $n$ 个独立等概率符号除以 $\sqrt n$；若有标记，只在第一步取独立等概率符号乘以 $n$，以后均为零。求 $V_{n,n}$ 和 $L_n(\varepsilon)$ 的依概率极限；对固定 $\varepsilon>0$，说明 $\mathbb E L_n(\varepsilon)$ 为什么可以发散。

</div>

<div data-mb-exercise="ch11-ex03">

**练习 11.3。** 令 $d_{n,k}=B_{n,k}-1/n$，其中每行 $n$ 个 $B_{n,k}$ 独立且为 Bernoulli$(1/n)$。求总条件方差和终点极限分布，并检查门槛 $\varepsilon=1/2$ 的条件 Lindeberg 量。

</div>

<div data-mb-exercise="ch11-ex04">

**练习 11.4。** 设 $Y$ 关于零对称，并且 $\Pr(|Y|>u)=u^{-3}$ 对 $u\ge1$ 成立。每行取 $n$ 个独立同分布的 $d_{n,k}=Y_k/\sqrt n$。求固定门槛下 $L_n(\varepsilon)$ 的显式渐近，并得到终点正态极限。

</div>

<div data-mb-exercise="ch11-ex05">

**练习 11.5。** 单步 $d$ 在 $-1,2$ 处的概率分别为 $2/3,1/3$。设过去信息平凡，门槛为 $3/2$。求未居中的截断 $q$ 的均值、重新居中后的两种取值及方差；用 $\ell$ 与 $\mathbb E q$ 核对命题证明中的方差损失恒等式。

</div>
