# 第八章　走得很宽却很少走：用条件方差重算越界

上一章每轮按整个允许区间收费。如果某个事件每次都有可能发生、却只有百分之一的机会，区间宽度不会告诉我们它究竟有多少波动。改用逐轮条件方差，便可以让这种稀有增量交更少的代价。但方差不能单独控制单步的极端值，还得留下一个向上的步长上界。这个方向性很重要：约束了向上一步，并没有自动约束向下的一大步。

## 8.1 用向上步长控制指数展开的余项

沿用鞅 $(M_t,\mathcal F_t)$、$M_0=0$ 与鞅差 $D_t$。本章假设每个 $D_t$ 平方可积，且存在确定常数 $b>0$ 使 $D_t\le b$ 几乎处处；不要求 $D_t\ge-b$。令
$$
v_t=\mathbb E(D_t^2\mid\mathcal F_{t-1}),\qquad
V_t=\sum_{s=1}^t v_s,\quad V_0=0 .
$$
这就是第五章的可预测二次变差。它由条件方差相加，和本次实际观测到的平方跳跃之和不是一个量。

**引理 8.1（带条件方差的指数矩）。** 对 $\lambda\ge0$，定义
$$
g_b(\lambda)=\frac{e^{\lambda b}-1-\lambda b}{b^2}.
$$
则 $\mathbb E[e^{\lambda D_t}\mid\mathcal F_{t-1}]\le\exp(g_b(\lambda)v_t)$。

**证明。** 对任意实 $x\le b$，由指数函数的 Taylor 积分余项，
$$
e^{\lambda x}-1-\lambda x
=\lambda^2x^2\int_0^1(1-s)e^{s\lambda x}\,ds
\le\lambda^2x^2\int_0^1(1-s)e^{s\lambda b}\,ds
=g_b(\lambda)x^2 .
$$
比较利用 $\lambda\ge0$ 和 $x\le b$，即便 $x$ 很负也成立。将 $x=D_t$ 取条件期望，线性项消去，得到 $1+g_b(\lambda)v_t\le e^{g_b(\lambda)v_t}$。证毕。

和上一章同样地，
$$
Z_t=\exp\bigl(\lambda M_t-g_b(\lambda)V_t\bigr)
\tag{8.1}
$$
是从 $1$ 开始的非负超鞅。原因是取 $\mathcal F_{t-1}$ 条件期望时可以先提取第 $t$ 轮已经可预测的 $v_t$，再应用引理 8.1。

## 8.2 方差预算以内撞上门槛的概率

**定理 8.2（Freedman 型越界界）。** 在上述条件下，若 $x,v>0$，则
$$
\begin{aligned}
\mathbb P\{\exists\,t\ge1:\ M_t\ge x,\ V_t\le v\}
&\le\exp\!\left[-\frac{v}{b^2}\,\Psi\!\left(\frac{bx}{v}\right)\right]\\
&\le \exp\!\left[-\frac{x^2}{2(v+bx/3)}\right],
\end{aligned}
\quad
\Psi(u)=(1+u)\log(1+u)-u .
\tag{8.2}
$$
若 $v=0$ 且 $x>0$，事件概率为零。只要求向上增量不超过 $b$；要同时控制向下越界，还需对 $-D_t$ 有自己的上界。

**证明。** 在该事件上，某一时刻的式（8.1）至少为 $\exp(\lambda x-g_b(\lambda)v)$。第七章命题 7.2 给概率不超过 $\exp(-\lambda x+g_b(\lambda)v)$，对每个 $\lambda>0$ 均成立。对 $v>0$ 优化这个指数，取
$$
\lambda_*=\frac1b\log(1+bx/v).
$$
直接代回得到第一个上界。为比较两个写法，对 $k\ge2$ 有 $k!\ge2\cdot3^{k-2}$（从 $2!$ 开始逐项相乘），故当 $0\le\lambda b<3$，
$$
g_b(\lambda)=\sum_{k\ge2}\frac{\lambda^k b^{k-2}}{k!}
\le\frac{\lambda^2}{2(1-\lambda b/3)}.
$$
取 $\lambda=x/(v+bx/3)$，确有 $\lambda b<3$，并且
$$
-\lambda x+g_b(\lambda)v\le-\frac{x^2}{2(v+bx/3)}.
$$
因为第一个上界已在所有 $\lambda$ 上取最优，它不大于这个较简便的上界。若 $v=0$，最开始的界对每个 $\lambda>0$ 简化为 $e^{-\lambda x}$，令 $\lambda\to\infty$ 即得。证毕。

这和“已经观察到一条路径的 $V_t$ 很小，因此可把它代进某个固定时刻的无条件尾界”不同。式（8.2）控制的是**同时**达到高偏差和事先指定的方差预算这一个联合事件。若想让警戒线随 $V_t$ 变化，可从式（8.1）直接读出：对固定 $\lambda>0$ 和 $0<\alpha<1$，
$$
\mathbb P\!\left\{\exists\,t\ge1:\
M_t\ge \frac{g_b(\lambda)}{\lambda}V_t+
       \frac{\log(1/\alpha)}{\lambda}\right\}\le\alpha .
$$
同样不能在数据出来之后无代价地选一条最容易穿过的线。原始的鞅方差集中结果见 [Freedman, On Tail Probabilities for Martingales](https://doi.org/10.1214/aop/1176996452)。

## 8.3 什么时候用方差预算更合适

**例 8.3（区间宽度相同，但触发很稀少）。** 逐轮观察一个零一结果 $Y_t$，其条件成功概率是过去可知的 $p_t$。取 $D_t=Y_t-p_t$，则 $D_t\le1$，而
$$
v_t=p_t(1-p_t),\qquad V_t=\sum_{s\le t}p_s(1-p_s).
$$
若实验的前 $100$ 轮都规定 $p_t=1/100$，则这段时间内 $V_t\le99/100$。用式（8.2）的简式，累计差值曾向上超过 $5$ 的概率不超过
$$
\exp\!\left[-\frac{25}{2(99/100+5/3)}\right]
\approx0.0091 .
$$
第七章取每轮区间宽度 $1$，同一事件的上界为 $e^{-2\cdot25/100}\approx0.607$。两者都是上界，不是这次越界的精确概率。在稀有结果模型下，方差界利用了上一步的区间宽度遗漏的那一部分信息。

特别要检查比较的是哪一侧。若负跳跃可能远大于正跳跃的上界 $b$，Freedman 型上界仍可控制向上的越界，却不能不改参数就用来控制向下越界。双侧界可以分别向两边应用，再做并集界，而不是从单侧结论直接加倍。

## 习题

[查看本章题解](SOLUTIONS.md#第八章)

<div data-mb-exercise="ch08-ex01">

**练习 8.1。** 取 $D$ 为等概率的 $\pm b$，$\lambda=(\log2)/b$。算精确指数矩、方差以及引理 8.1 给的上界，并核对二者的大小。

</div>

<div data-mb-exercise="ch08-ex02">

**练习 8.2。** 在式（8.2）取 $b=1,x=2,v=1$，分别算两个概率上界并在指定参数下比较。第一个基于最优的固定 $\lambda$，这一点怎样从公式中看出来？

</div>

<div data-mb-exercise="ch08-ex03">

**练习 8.3。** 对例 8.3 的自适应零一试验，不把 $p_t$ 固定为常数。控制“在某有限时刻，成功次数超过条件均值累计至少 $3$，且当时 $\sum_{s\le t}p_s\le4$”的概率。若还关心相同条件下少于条件均值累计至少 $3$，怎样给联合上界？

</div>

<div data-mb-exercise="ch08-ex04">

**练习 8.4。** 仅一步增量 $D$，以概率 $20/21$ 取 $1$，以概率 $1/21$ 取 $-20$。核对均值、方差、向上界，并说明若把 $b=1$ 直接挪到向下越界会出什么错误。用式（8.2）的简式和真实概率比较。

</div>

<div data-mb-exercise="ch08-ex05">

**练习 8.5。** 不使用指数超鞅，直接从 $v_t=\mathbb E(D_t^2\mid\mathcal F_{t-1})$ 证明：几乎处处在每个满足 $V_t=0$ 的有限时刻都有 $M_t=0$。为什么要留意“对每个时刻”与概率一事件的关系？

</div>
