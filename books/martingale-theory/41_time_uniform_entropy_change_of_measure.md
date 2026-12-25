# 第四十一章　看过数据再挑方法，也能在任意时刻检查误差吗

一批测量并行比较几十种读数规则。每次拿到新结果，就想把重点放到目前看来最可靠的几种上；若一条规则表现不稳，还想提前停掉。若磨到最后才声明「始终只关注这一条」，原来给单条规则的误差保证就不再适用。本章把两件事放在同一个概率事件上：何时停止可以由数据决定，给各条规则的权重也可以由数据决定，但后者要相对于事前权重为这次选择付出代价。

## 41.1 随机选择的权重，不等于随机更换事前权重

设 $\mathcal H$ 是非空有限集合，$\pi=(\pi_h)_{h\in\mathcal H}$ 是事前固定的严格正概率向量。$t$ 时刻可以根据已见数据选概率向量 $\rho$；在机器学习里常称 $\pi$ 为先验、$\rho$ 为后验，但这里不假定 $\rho$ 按贝叶斯公式来，$\pi$ 也不是数据的生成分布。用
$$
\mathrm{KL}(\rho\Vert\pi)=\sum_{h:\rho_h>0}\rho_h\log\frac{\rho_h}{\pi_h}
$$
量化两套权重在本结论中的代价。若集中到 $h$，代价为 $\log(1/\pi_h)$；若 $\rho=\pi$ 则代价为零。

**引理 41.1（指数加权的变分公式）。** 对任意有限实向量 $F=(F_h)$，
$$
\log\sum_h\pi_h e^{F_h}
=\sup_{\rho}\left\{\sum_h\rho_h F_h-\mathrm{KL}(\rho\Vert\pi)\right\}.
$$
最优权重为 $\rho_h^\star=\pi_h e^{F_h}/\sum_j\pi_j e^{F_j}$。

**证明。** 把 $\log(\rho_h/\rho_h^\star)$ 按定义展开并取 $\rho$ 加权和，得
$$
\sum_h\rho_h F_h-\mathrm{KL}(\rho\Vert\pi)
=\log\sum_h\pi_h e^{F_h}-\mathrm{KL}(\rho\Vert\rho^\star).
$$
右端最后一项非负，且只在 $\rho=\rho^\star$ 时为零。非负性由对正权重的支撑使用 $\log x\le x-1$ 立即得到。$\square$

这个公式逐个数据结果成立。它允许 $\rho$ 按事后信息取值，不允许在看过数据之后把 $\pi$ 改为同一个 $\rho$ 并省掉代价。

## 41.2 同一个混合超鞅控制所有时刻与所有后验

设 $(\mathcal F_t)_{t\ge0}$ 是信息流，$M_t(h)>0$ 对每个 $h$ 是其上的非负超鞅，且 $M_0(h)=1$。固定先验并令 $\bar M_t=\sum_h\pi_hM_t(h)$，由条件期望的线性知 $\bar M_t$ 也是初值一的非负超鞅。

**定理 41.2（时间一致的换测度界）。** 对任何 $0<\alpha<1$，存在概率至少为 $1-\alpha$ 的事件，其上同时对所有整数 $t\ge0$、所有概率权重 $\rho$ 有
$$
\sum_h\rho_h\log M_t(h)
\le \mathrm{KL}(\rho\Vert\pi)+\log(1/\alpha).
$$

**证明。** 若 $\bar M_t$ 首次达到 $1/\alpha$ 的时刻为 $\tau$，对有限 $n$ 有 $\mathbb E\bar M_{\tau\wedge n}\le1$，而 $\bar M_{\tau\wedge n}\ge(1/\alpha)\mathbf1\{\tau\le n\}$。因此 $\Pr(\tau\le n)\le\alpha$，再令 $n\to\infty$。在从未达到阈值的事件上，用引理 41.1 逐次比较 $F_h=\log M_t(h)$ 即得。$\square$

尤其可以把 $t$ 换成任意有限停止时间，把 $\rho$ 换成依赖样本的选择，无须再次为停止或事后选择模型做一次并合界。也可以给一个有限或可数的调节参数集合 $\Lambda$ 固定权重 $w_\lambda>0$、$\sum_\lambda w_\lambda=1$，对每个 $(h,\lambda)$ 有一条初值一的超鞅。以乘积权重 $\pi_hw_\lambda$ 混合后，依然只需控制一条过程；对于可数和，非负性保证能交换条件期望与求和。选择任一个 $\lambda$ 并在 $h$ 上取权重 $\rho$，代价刚好增加 $\log(1/w_\lambda)$。这个结果覆盖数据后选参数，但不是说数据后选参数免费。

## 41.3 一个可计算的例子：有界条件差值

对每个 $h$，令 $Y_s(h)$ 是 $\mathcal F_s$ 可见的读数，已知它落在预先可计算的区间 $[a_s(h),b_s(h)]$。这里两端点只需 $\mathcal F_{s-1}$ 可见；假设条件期望存在，置
$$
X_s(h)=Y_s(h)-\mathbb E[Y_s(h)\mid\mathcal F_{s-1}],\qquad
S_t(h)=\sum_{s\le t}X_s(h),\qquad V_t(h)=\sum_{s\le t}(b_s(h)-a_s(h))^2.
$$
各 $h$ 的读数可以任意依赖。[第七章](07_exponential_supermartingales_and_azuma.md)用指数函数的弦证明的 Hoeffding 指数界，条件化后给
$$
\mathbb E[e^{\lambda X_s(h)}\mid\mathcal F_{s-1}]
\le e^{\lambda^2(b_s(h)-a_s(h))^2/8}.
$$
因此 $M_t(h,\lambda)=\exp(\lambda S_t(h)-\lambda^2 V_t(h)/8)$ 逐步是超鞅。选任意事前参数网格、符号都放进去，在同一个成功事件上有
$$
\lambda\sum_h\rho_h S_t(h)-\frac{\lambda^2}{8}\sum_h\rho_h V_t(h)
\le \mathrm{KL}(\rho\Vert\pi)+\log\frac1{\alpha w_\lambda}.
$$
正负 $\lambda$ 分别控制不同方向的偏差。$V_t$ 是区间宽度平方的累计值，并不等于条件方差；如果要换成较小的方差预算，必须另证相应的单步指数不等式。只要模型条件均值能给定为欲检验的值，就可以据此做区间反演，而不是用同一批 $Y_s$ 回填未知的条件均值。

**例 41.3（均摊规则与重点规则）。** 有 $16$ 条事前同权规则。选中一条的代价是 $\log16$。若看过数据后对其中四条均分权重，代价降到 $\log4$，但界同时只控制这四条的**平均**偏差，不保证每条偏差都小。更一般的事后权重把「集中注意力的代价」连同「能控制的实际目标」一起改变。

延伸阅读：Chugg、Wang 与 Ramdas 的[时间一致 PAC-Bayes 界](https://arxiv.org/abs/2302.03421)将混合超鞅、变分换测度和停止边界结合起来。本章使用有限规则集合来分清三者各自负责什么。

## 41.4 习题

<div data-mb-exercise="ch41-ex01">

**练习 41.1。** 事前权重是 $(1/2,1/3,1/6)$。比较集中于第二条的代价，与对前两条各分一半权重的代价。前两条的平均界能当成第二条单独的界吗？

</div>

<div data-mb-exercise="ch41-ex02">

**练习 41.2。** 两条规则事前同权，当前分数为 $(\log4,0)$。写出引理 41.1 的极大权重，并代入核对极大值。

</div>

<div data-mb-exercise="ch41-ex03">

**练习 41.3。** 只用 $\lambda=\pm1$，各分参数权重 $1/2$，$\alpha=0.05$。若某时刻的事后 $\rho$ 满足 $\sum_h \rho_hV_t(h)=64$、$\mathrm{KL}(\rho\Vert\pi)=0.2$，给出 $\left|\sum_h\rho_h S_t(h)\right|$ 的界。若时刻是看过数据选的，式子有无改变？

</div>

<div data-mb-exercise="ch41-ex04">

**练习 41.4。** 一次观测 $J$ 均匀落在 $1,\ldots,m$。令每条规则的 $M_0(h)=1,M_1(h)=m\mathbf1\{h=J\}$。验证每条规则都是非负鞅，并用它说明观察后换事前权重可能让混合越过阈值的概率变成一。

</div>

<div data-mb-exercise="ch41-ex05">

**练习 41.5。** 对正参数网格取 $\lambda_j=2^{-j}$、$w_{\lambda_j}=2^{-j-1}$，$j=0,1,\ldots$。记 $K=\mathrm{KL}(\rho\Vert\pi)+\log(1/\alpha)$，当前的加权区间预算是 $256$。写出 $j=1$ 和 $j=2$ 两个上界，判断何时后一个更小。

</div>

[查看本章题解](SOLUTIONS.md#第四十一章)
