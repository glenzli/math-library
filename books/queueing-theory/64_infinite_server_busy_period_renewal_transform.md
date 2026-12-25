# 第六十四章　无限服务台也有忙期：从空系统的概率反求忙期分布

有足够多台机器，每个新任务都能立刻启动，这不表示机器房会常常全空：前一个任务还没结束，后一个可能已经接上来。所谓忙期，是从空系统接到第一个任务起，到下次所有任务同时做完为止。它由许多重叠的服务区间拼成，不可把每个服务时长相加。本章先算容易的问题：给定从空系统起步，在某个时刻还有没有任务；再用每次恢复为空的更新结构，把这个概率反过来变成忙期的变换。

## 从空系统开始，何时仍旧空着

到达是强度 $\lambda>0$ 的 Poisson 过程，服务时间 $S$ 独立同分布、与到达独立，且 $0<S<\infty$ 几乎必然、$\mathbb E S<\infty$。到达 $u$ 的任务占用区间 $[u,u+S)$，没有等待。记 $\bar G(v)=\mathbb P(S>v)$、$\rho=\lambda\mathbb ES$。若系统在时刻零为空，从零后到达的任务中，在时刻 $t$ 尚未完成的个数服从 Poisson 分布，其均值为 $\lambda\int_0^t \bar G(v)\,dv$。这是对到达–服务标记点过程在区域 $\{0<u\le t,\ S>t-u\}$ 的计数。因此
$$
p_0(t)=\mathbb P(N_t=0\mid\text{从空系统开始})
       =\exp\!\left[-\lambda\int_0^t\bar G(v)\,dv\right],
\qquad
c=\lim_{t\to\infty}p_0(t)=e^{-\rho}.
$$
$p_0(t)$ 不是「从起步后就没有到过任务」的概率；中间可以忙过许多次。整个实线上取平稳到达时，给时刻 $t$ 留下活动任务的点也构成一个强度为 $\rho$ 的计数区域，故平稳的空系统概率就是 $c$。

## 每次真正回到空时，才是新一轮开始

从空系统起步，设 $I$ 为第一次到达前的空闲时长，$B$ 为随后忙期长度，$C=I+B$。在证明忙期有限以前允许 $B=\infty$，并令 $e^{-s\infty}=0$。$I\sim\operatorname{Exp}(\lambda)$，且与 $B$ 独立：第一次到达的标记独立于等待时间，其后的标记到达也独立于之前的资料。可以在到达时便揭示服务长，下一次回空因而是相对于已揭示标记与到达的停止时刻。回到空时没有旧任务需要带入下一轮，Poisson 过程的强 Markov 性给相同的新周期。

**定理 64.1（空概率的变换反演）。** 令 $P(s)=\int_0^\infty e^{-st}p_0(t)\,dt$、$\widehat B(s)=\mathbb E e^{-sB}$，其中 $s>0$。则
$$
\widehat B(s)=1+\frac{s}{\lambda}-\frac{1}{\lambda P(s)},
\qquad
\mathbb E B=\frac{e^\rho-1}{\lambda}.
$$
特别地，忙期几乎必然结束，且不需要 $\rho<1$。

**证明。** 时刻 $t$ 为空，或是首个任务还没来，或是首个完整周期已经结束、此后又走到了某个空时刻。在第一个忙期内没有第三种可能。因此更新式为
$$
p_0(t)=e^{-\lambda t}+\mathbb E[\mathbf 1_{\{C\le t\}}p_0(t-C)].
$$
对 $t$ 作 Laplace 变换，非负性允许换积分与期望，得到 $P(s)=(s+\lambda)^{-1}+\mathbb E[e^{-sC}]P(s)$。利用 $I$ 与 $B$ 独立以及 $\mathbb E[e^{-sI}]=\lambda/(s+\lambda)$，便得变换式。代入 $u=st$ 并用支配收敛，$sP(s)\to c$ 当 $s\downarrow0$。另一方面
$$
\frac{1-\widehat B(s)}{s}=\mathbb E\int_0^B e^{-st}dt
        =\frac{1}{\lambda sP(s)}-\frac1\lambda.
$$
左式单调趋于 $\mathbb E B$，右式给 $(c^{-1}-1)/\lambda$。其有限性同时排除了永不回空的概率。

单服务台的 $\rho<1$ 条件不能照搬到这里；增加到达只会使许多服务重叠，并不让它们排在固定速率的出队口前。平均周期 $\mathbb E C=e^\rho/\lambda$，由更新报酬求得的长期空闲份额 $\mathbb E I/\mathbb E C=e^{-\rho}$，与实线上直接数在服任务得到的平稳概率吻合。经典的无限服务台忙期分布可参阅 [Stadje 的论文](https://www.cambridge.org/core/journals/journal-of-applied-probability/article/abs/busy-period-of-the-queueing-system-mg/869F33FF6E52877F57784A2E5B52E0E0)。

## 固定服务时长，可以用两种办法互相核对

**例 64.1（忙期是连续小间隔加最后一份服务）。** 若 $S=a>0$，则 $p_0(t)=e^{-\lambda\min(t,a)}$，所以
$$
P(s)=\frac{1-e^{-(s+\lambda)a}}{s+\lambda}
           +\frac{e^{-(s+\lambda)a}}{s},\qquad
\widehat B(s)=\frac{(s+\lambda)e^{-(s+\lambda)a}}
                         {s+\lambda e^{-(s+\lambda)a}}.
$$
也可以从第一次到达直接出发。只要下一个到达间隔不超过 $a$，忙期就延长到后一个任务结束；遇到第一个超过 $a$ 的间隔时终止。间隔 $J_1,J_2,\ldots$ 独立服从指数分布。若终止前有 $K$ 个小间隔，则 $B=a+\sum_{j=1}^K J_j$。故期望变换为 $e^{-sa}\mathbb P(J>a)\sum_{k\ge0}(\mathbb E[e^{-sJ}\mathbf 1_{\{J\le a\}}])^k$；代入指数密度，得到同一个有理–指数式。单个服务虽然恰为 $a$，忙期仍可长到任意程度。

只知道平均服务时间足以求平均忙期，却不够求这个变换；整个函数 $p_0(t)$ 保留了服务尾部形状。下一章还要区分从忙期起点测量 $B$，和在随手选中的繁忙时刻继续等多久，这两种观察会给不同的尾部。

## 习题

<div data-mb-exercise="ch64-ex01">

令 $\lambda=1/2$、$\mathbb ES=2$。分别求平均空闲、平均忙期和平均周期，以及平稳空闲比例。为什么不能把 $\rho$ 读成忙的概率？

</div>

<div data-mb-exercise="ch64-ex02">

证明即使服务时长有确定上界，只要 $\mathbb P(S\ge b)>0$ 对某个 $b>0$ 成立，忙期分布仍无有界支持。构造一个能保证忙期超过给定长度的有限事件。

</div>

<div data-mb-exercise="ch64-ex03">

固定服务时长 $a$，求一个忙期包含的服务件数分布、$\mathbb P(B=a)$。若 $\lambda=a=1$，求 $\mathbb E[e^{-B}]$。

</div>

<div data-mb-exercise="ch64-ex04">

若单次服务服从参数 $\mu$ 的指数分布，写出 $p_0(t)$，并把 $P(s)$ 表示成分母为 $s+k\mu$ 的非负级数。

</div>

<div data-mb-exercise="ch64-ex05">

用相同的 $\lambda$ 比较固定服务时长一，与等概率服务半单位或一个半单位。比较两者的 $p_0(t)$、$\mathbb E B$ 和 $\widehat B(s)$。两条忙期分布能相同吗？

</div>
