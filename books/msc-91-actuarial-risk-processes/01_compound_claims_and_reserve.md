# 第一章　赔付次数和单次金额怎样共同改变余额

想象一条采用合成金额单位的余额轨迹。没有赔付的间隔内，保费让余额沿直线增长；赔付到达后，余额立即减少。即使两条轨迹在同一时刻具有相同的平均赔付，一条轨迹也可能因为较大的单次跳跃更早跌到零以下。要衡量这一差别，既要记录赔付金额，也要记录它们在日历时间里的到达次数。

## 1.1　先给到达和金额分别建模

设 $N=(N_t)_{t\ge0}$ 是速率为 $\lambda>0$ 的齐次泊松过程。$N_0=0$，路径右连续，有限时间内有有限次单位跳跃。不重叠的时间段有独立的计数增量，长度为 $h$ 的一段的计数服从 $\operatorname{Pois}(\lambda h)$。记第 $j$ 次到达的时刻为 $T_j$，并约定 $T_0=0$。对每个固定 $j$，由泊松概率 $\mathbb P(T_j>t)=\mathbb P(N_t<j)\to0$，可知 $T_j$ 几乎处处有限。所需的泊松过程基础可从《点过程》的前六章复习。

设 $(X_j)_{j\ge1}$ 为独立同分布的非负赔付额，与整个 $N$ 独立，且 $\mathbb P(X_1>0)>0$。到时刻 $t$ 的**聚合赔付**与**余额**分别为

$$
S_t=\sum_{j=1}^{N_t}X_j,\qquad U_t=u+ct-S_t.
$$

空和取零，初始余额 $u\ge0$，保费流率 $c>0$。$S_t,U_t,u,X_j$ 都以金额为单位，$c$ 是金额除以时间，$\lambda$ 是次数除以时间。此处每次到达只使余额减去对应的一项金额。定义破产时刻

$$
\tau=\inf\{t\ge0:U_t<0\},\qquad \inf\varnothing=\infty.
$$

这一定义使用严格负值。若某次赔付后恰为零，余额仍未越界。由于两次到达之间余额以正斜率 $c$ 增长，首次进入负值只能发生在某一次到达。该事件由到达时刻和这些到达所带的赔付额决定。

## 1.2　对赔付次数取条件

记 $M_X(r)=\mathbb E e^{rX_1}$，对使该量有限的实数 $r$，称它为矩生成函数的相应取值。$r$ 的量纲是金额的倒数，使指数无量纲。若 $r\le0$，由于 $X_1\ge0$，$M_X(r)$ 总是有限。

**命题 1.1（复合泊松赔付的生成函数和矩）** 对模型的任意 $t\ge0$，若 $M_X(r)<\infty$，则

$$
\mathbb E e^{rS_t}=\exp\{\lambda t(M_X(r)-1)\}.
$$

若 $m_1=\mathbb E X_1<\infty$，则 $\mathbb E S_t=\lambda t m_1$。若另有 $m_2=\mathbb E X_1^2<\infty$，则 $\operatorname{Var}(S_t)=\lambda t m_2$。在赔付额为非负整数的模型中，令 $G_X(z)=\mathbb E z^{X_1}$，则对 $0\le z\le1$ 还有

$$
\mathbb E z^{S_t}=\exp\{\lambda t(G_X(z)-1)\}.
$$

这里 $z=0$ 时约定 $0^0=1$，使生成函数值给出聚合赔付为零的概率。

**证明。** 给定 $N_t=n$，赔付额求和中的 $n$ 项仍独立同分布。指数变换的条件期望为 $M_X(r)^n$，包含 $n=0$ 时的值 $1$。按泊松概率加总得到

$$
\sum_{n=0}^\infty e^{-\lambda t}\frac{(\lambda t)^n}{n!}M_X(r)^n
=e^{-\lambda t}e^{\lambda t M_X(r)}.
$$

整数赔付情形以 $z^{X_j}$ 代替 $e^{rX_j}$，同样求得概率生成函数。再看矩，条件均值为 $nm_1$，条件方差为 $n(m_2-m_1^2)$。由泊松计数的均值和方差均为 $\lambda t$，

$$
\operatorname{Var}(S_t)
=\lambda t(m_2-m_1^2)+m_1^2\lambda t
=\lambda t m_2.
$$

前一项是给定次数时的金额波动，后一项来自次数本身的波动。只求均值时，按条件均值加总即可。

## 1.3　保费漂移与早期的向下跨越

取 $\lambda=2$，每次赔付以相同概率取 $1$ 或 $3$。于是 $m_1=2,m_2=5$，得到

$$
\mathbb E S_t=4t,\qquad \operatorname{Var}(S_t)=10t,\qquad
\mathbb E z^{S_t}=\exp\{2t((z+z^3)/2-1)\}.
$$

令 $u=1,c=5$，平均余额随时间增长为 $1+t$。但若第一次到达前所经时间不足 $2/5$，同时该次赔付为 $3$，则赔付后的余额 $1+5T_1-3<0$。由 $\mathbb P(T_1>h)=\mathbb P(N_h=0)=e^{-2h}$，$T_1$ 的分布是连续的。再由金额独立性，这个早期破产事件有概率 $(1-e^{-4/5})/2>0$。平均漂移只描述平均路径的斜率。

**命题 1.2（余额的均方漂移）** 假设 $m_2<\infty$。令 $\nu=c-\lambda m_1$。对 $t>0$，

$$
\mathbb E U_t=u+\nu t,\qquad
\mathbb E\left[\left(\frac{U_t}{t}-\nu\right)^2\right]
=\frac{\lambda m_2}{t}+\frac{u^2}{t^2}.
$$

故 $U_t/t$ 随 $t\to\infty$ 在均方及概率意义下收敛到 $\nu$。若 $\nu>0$，则对任何固定金额 $b$，$\mathbb P(U_t\le b)\to0$。若 $\nu<0$，则 $\mathbb P(\tau<\infty)=1$。

**证明。** 代入余额定义，均值与方差由命题 1.1 立即给出，且 $\operatorname{Var}(U_t)=\lambda t m_2$。$U_t/t$ 的均值与 $\nu$ 相差 $u/t$，方差为 $\lambda m_2/t$，平方偏差与方差相加即得均方误差。均方收敛蕴含概率收敛，可由对误差平方使用 Markov 不等式见到。若 $\nu>0$，最终有 $b/t<\nu/2$，所以 $\{U_t\le b\}\subseteq\{|U_t/t-\nu|\ge\nu/2\}$，其概率趋零。若 $\nu<0$，$\mathbb P(U_t<0)\to1$，而每个 $\{U_t<0\}$ 均包含在 $\{\tau<\infty\}$ 中，故最终破产概率为 $1$。

我们要界定的是在某段时间内**曾经**跌到零以下的概率。即使固定时刻的余额趋于正值，这个路径事件也可能已经发生。下一章用指数变换在第一次越界处截住路径，从而把同一个模型的固定时刻计算变成有限期限的上界。

## 习题

<div data-mb-exercise="risk-compound-deterministic-claims">

**练习 1.1** 取 $\lambda=3$、$X_j\equiv2$，观察到时刻 $t=2$。求 $S_2$ 的均值、方差、矩生成函数和 $\mathbb P(S_2=4)$。

</div>

<div data-mb-exercise="risk-compound-zero-sized-claims">

**练习 1.2** 取 $\lambda=2$，单次赔付以概率 $1/3$ 为零、以概率 $2/3$ 为 $2$。求 $S_t$ 的概率生成函数和 $\mathbb P(S_t=0)$，并比较它与 $\mathbb P(N_t=0)$。

</div>

<div data-mb-exercise="risk-compound-equal-drift-different-variance">

**练习 1.3** 取 $\lambda=1,c=3$ 和相同的初始余额。模型甲每次赔付为 $2$；模型乙每次以相同概率取 $1$ 或 $3$。比较两个模型在任意时刻的平均余额及余额方差。

</div>

<div data-mb-exercise="risk-compound-first-claim-horizon">

**练习 1.4** 取 $u=1,c=2,\lambda=1,X_j\equiv2$。对给定期限 $T>0$，求第一次赔付就使余额跌破零、且这次赔付发生在 $T$ 之前的概率。这对期限内的总破产概率给出什么关系？

</div>

<div data-mb-exercise="risk-compound-negative-drift-survival">

**练习 1.5** 取 $\lambda=2,X_j\equiv3,c=4,u=3$。对 $T>3/2$，使用余额的均值与方差求 $\mathbb P(\tau>T)$ 的一个上界，并说明此界在 $T\to\infty$ 时的极限。

</div>
