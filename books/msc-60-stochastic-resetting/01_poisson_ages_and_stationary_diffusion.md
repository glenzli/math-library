# 第一章　最近一次重置决定粒子的位置

把一粒质点放在直线的原点上，任它随布朗运动左右扩散。实验员用另一只独立的随机时钟控制回收，每响一次就把质点放回原点，然后继续观察。某次在时刻 $t$ 读数时，质点可能刚回到原点，也可能已经走了很久。若能知道它离上次回收已经过了多久，就能先算这段扩散的高斯分布，再对这个随机时长求平均。

## 1.1　固定时刻读到哪一段

设 $(B_t)_{t\ge0}$ 为标准实布朗运动，$(N_t)_{t\ge0}$ 为与它独立、速率 $r>0$ 的 Poisson 过程。取扩散尺度 $\sigma>0$ 和固定重置点 $x_0\in\mathbb R$。若初始点为 $x$，在 $N$ 的每个跳时把状态送回 $x_0$。记 $L_t$ 为 $[0,t]$ 内最近一次跳时，若没有跳则记 $L_t=0$。具体定义
$$
X_t=\begin{cases}
x+\sigma B_t,&N_t=0,\\
x_0+\sigma(B_t-B_{L_t}),&N_t\ge1.
\end{cases}
$$
重置时刻使用重置后的值。在任意有限时间内，Poisson 过程几乎必然只有有限次跳跃，因此这个公式定义右连续、有左极限的路径。给定两过程截至某个确定时刻的记录，未来布朗增量和未来 Poisson 增量独立于记录。在下一次重置之前，未来位置只需当前状态作为起点。第一次未来重置以后，公式只用未来的增量。因此 $X$ 是时间齐次马尔可夫过程。

令 $A_t=t-L_t$，称为时刻 $t$ 的年龄。对固定 $t>0$ 及 $0\le u<t$，事件 $A_t>u$ 表示最近长度为 $u$ 的区间内没有重置，忽略重置时刻恰等于 $t-u$ 的零概率情形。由 Poisson 增量，
$$
\mathbb P(A_t>u)=e^{-ru}\quad(0\le u<t),\qquad
\mathbb P(A_t=t)=e^{-rt}.
$$
所以在 $[0,t)$ 内有密度 $r e^{-ru}$，在端点 $t$ 保留无重置路径的全体概率。由于重置时钟独立于布朗运动，给定时钟之后，可用确定时长 $A_t$ 的布朗增量分布计算位置。这一步在 $N_t=0$ 时从 $x$ 起算，在 $N_t\ge1$ 时从 $x_0$ 起算。

## 1.2　由年龄分布得到转移核与稳态

对有界 Borel 函数 $f$ 记 $P_u f(y)=\mathbb E f(y+\sigma B_u)$，这是无重置的扩散算子。独立增量给出 $P_uP_v=P_{u+v}$。若 $P^r_t$ 表示重置扩散的转移算子，上一节的条件期望给出
$$
P_t^r f(x)=e^{-rt}P_t f(x)+\int_0^t r e^{-ru}P_u f(x_0)\,\mathrm du.
\tag{1.1}
$$
第一项来自没有重置的情形，积分累加所有至少重置过一次的情形。用 $f=1$ 代入，两部分的总质量是 $e^{-rt}+1-e^{-rt}=1$。

**定理 1.1（唯一稳态与总变差收敛）。** 令 $E$ 是与布朗运动独立、速率为 $r$ 的指数随机变量。则 $x_0+\sigma B_E$ 的概率律 $\pi$ 是唯一稳态。对每个初始概率律 $\mu$，有
$$
\sup_{C\in\mathcal B(\mathbb R)}|\mu P^r_t(C)-\pi(C)|\le e^{-rt}.
\tag{1.2}
$$

**证明。** 定义给出 $\pi f=\int_0^\infty r e^{-ru}P_u f(x_0)\,\mathrm du$。对式（1.1）从 $x\sim\pi$ 积分，并用无重置半群，得到
$$
\pi P^r_t f=\int_0^\infty r e^{-r(u+t)}P_{u+t}f(x_0)\,\mathrm du+\int_0^t r e^{-ru}P_u f(x_0)\,\mathrm du=\pi f .
$$
这两项分别对应年龄至少为 $t$ 及小于 $t$ 的概率质量，故 $\pi$ 是稳态。

用同一对 $B,N$ 同时构造从 $x\sim\mu$ 与从 $y\sim\pi$ 出发的过程，初始变量独立于 $B,N$。一旦出现第一次重置，两条路径就重合，所以时刻 $t$ 的两个位置只可能在 $N_t=0$ 时不同。对任一可测集 $C$，两条路径是否落在 $C$ 的指示量相差至多为 $\mathbf1_{\{N_t=0\}}$。取期望，再用从 $\pi$ 出发的分布仍为 $\pi$，得式（1.2）。最后，若 $\mu$ 也是稳态，则左侧不随 $t$ 变化。让 $t\to\infty$ 便得到 $\mu=\pi$。

## 1.3　稳态密度与重置率的尺度

对中心化的稳态位置 $Z=X-x_0$，给定 $E=u$ 后有 $Z\sim N(0,\sigma^2 u)$。利用正态特征函数，
$$
\mathbb E e^{\mathrm i\lambda Z}=\int_0^\infty r e^{-ru}e^{-\sigma^2\lambda^2u/2}\,\mathrm du
=\frac{r}{r+\sigma^2\lambda^2/2}.
$$
设 $q=\sqrt{2r}/\sigma$。密度 $z\mapsto(q/2)e^{-q|z|}$ 的特征函数由正负半轴积分直接算成 $\tfrac q2[(q-\mathrm i\lambda)^{-1}+(q+\mathrm i\lambda)^{-1}]=q^2/(q^2+\lambda^2)$，与上式相同。用[特征函数唯一性](https://github.com/glenzli/math-library/blob/e69a9ade6e2e063fe84e0c6da1f3728bf6aed549/books/probability-and-statistics/10_de_moivre_laplace_from_characteristic_functions.md)可知
$$
\pi(\mathrm dx)=\frac{\sqrt{2r}}{2\sigma}\exp\!\left(-\frac{\sqrt{2r}}{\sigma}|x-x_0|\right)\,\mathrm dx.
$$
这是一种双边指数分布，亦称 Laplace 分布。其方差也可用条件高斯直接计算为 $\sigma^2\mathbb E E=\sigma^2/r$。例如取 $r=2$、$\sigma=2$，则 $q=1$，稳态下质点离重置点至少一个单位的概率为 $e^{-1}$。提高重置率缩短了典型年龄，稳态分布因而更集中。若希望知道质点是否曾经到达远处，单个时刻的稳态密度无法代替路径的首达分析，下一章将跟踪每次重置之间的尝试。

## 习题

<div data-mb-exercise="reset-01-01">

**1.1　年龄的有限时刻均值。** 用尾概率算出 $\mathbb E A_t$。取 $x=x_0$，由条件方差计算 $X_t$ 的方差及其随 $t$ 增长的极限。

</div>

<div data-mb-exercise="reset-01-02">

**1.2　从远离重置点的位置开始。** 让 $x$ 任意。用是否已重置区分时钟条件下的均值，算出 $\mathbb E X_t$ 和 $\operatorname{Var}(X_t)$。说明额外的方差项来自什么。

</div>

<div data-mb-exercise="reset-01-03">

**1.3　稳态的四阶矩。** 用独立指数年龄表示，求稳态中心四阶矩及其与方差平方的比值。与同方差高斯分布比较。

</div>

<div data-mb-exercise="reset-01-04">

**1.4　关掉重置时钟。** 对一般 $r>0$，求稳态下 $\mathbb P(|X-x_0|\ge a)$，其中 $a>0$。再考虑 $r=0$ 时的纯布朗扩散，证明它在整条实线上没有平稳概率律。可考察一个假定的稳态特征函数在任意非零频率处应满足的等式。

</div>

<div data-mb-exercise="reset-01-05">

**1.5　从短时转移读出生成元。** 取 $f\in C_c^2(\mathbb R)$。由式（1.1）求 $\lim_{t\downarrow0}(P_t^r f(x)-f(x))/t$。可以先在固定 $x$ 展开 $f(x+\sigma\sqrt t\,G)$，其中 $G$ 是标准正态，并为二阶余项给出可积支配。

</div>
