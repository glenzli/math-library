# 第十二章　相对熵预算下，最坏分布为什么是指数倾斜

当名义场景里有几个极少见、但损失很大的结果，人们有两种不同的反应：完全按原先的概率算，或者把全部概率压到最坏场景上。相对熵预算可以把这两个极端连起来。它不是给每个场景分别加一个区间，而是限制整份新分布与基准分布的偏离。我们会算出什么时候需要连续调节场景权重，什么时候预算已足够大，再加预算也不会让损失升高。

## 12.1 一个恒等式同时给上界和最优候选

取有限场景 $i=1,\ldots,n$，名义概率 $p_i>0$、$\sum_i p_i=1$，损失值为 $x_i\in\mathbb R$。对任一概率 $q$，定义
$$
D(q\|p)=\sum_i q_i\log(q_i/p_i),\qquad
R(\rho)=\max_{q:\ D(q\|p)\le\rho}\sum_i q_i x_i,\quad \rho\ge0 .
$$
对数是自然对数，约定零质量的项为零。这里明确限制 $D(q\|p)$，并非反过来的 $D(p\|q)$。若原始场景表含 $p_i=0$ 的格子，在有限的这个方向的熵预算下不能给它们加入正质量，可以先剔除。

相对熵非负：对 $q_i>0$ 用 $\log(p_i/q_i)\le p_i/q_i-1$，得 $q_i\log(q_i/p_i)\ge q_i-p_i$，相加至少为零（忽略了 $q_i=0$ 的位置上的非负 $p_i$）。取等只能当 $q=p$。并且 $q\mapsto D(q\|p)$ 连续，因此可行集是单纯形的闭子集且含 $p$，最坏值确能取到。

令
$$
K(\lambda)=\log\sum_i p_i e^{\lambda x_i},\qquad
q_i^\lambda=p_i e^{\lambda x_i-K(\lambda)}.
$$
把右式取对数放回相对熵，直接得到
$$
D(q\|q^\lambda)
=D(q\|p)-\lambda\mathbb E_q x+K(\lambda).
\tag{12.1}
$$
于是任取 $\lambda>0$，对任何可行的 $q$ 都有
$$
\mathbb E_q x\le\frac{K(\lambda)+\rho}{\lambda}.
\tag{12.2}
$$
右边用了预算 $\rho$；若 $q=q^\lambda$ 且恰花光预算，两步不等式同时取等。因而关键只剩一个问题：用哪一个 $\lambda$ 能恰好花光？

## 12.2 预算从零增大时，什么时候饱和

设 $M=\max_i x_i$，$A=\{i:x_i=M\}$，$\eta=\sum_{i\in A}p_i$。若损失非常数，则 $0<\eta<1$。记 $\rho_{\max}=-\log\eta$。

**定理 12.1（指数倾斜、饱和及对偶上界）。** 假定损失不全相同。如果 $0<\rho<\rho_{\max}$，存在唯一 $\lambda>0$ 满足
$$
D(q^\lambda\|p)=\lambda K'(\lambda)-K(\lambda)=\rho,
\tag{12.3}
$$
且 $q^\lambda$ 是唯一最坏分布，$R(\rho)=K'(\lambda)$。$\rho=0$ 时最坏分布是 $p$；$\rho\ge\rho_{\max}$ 时 $R(\rho)=M$，在临界预算上唯一的最坏分布是 $p(\,\cdot\mid A)$。所有预算下，
$$
R(\rho)=\inf_{\lambda>0}\frac{K(\lambda)+\rho}{\lambda}.
\tag{12.4}
$$
若损失恒为 $M$，则每个可行分布都给这个值，(12.4) 仍成立。

**证明。** 对有限和求导，$K'(\lambda)=\sum_i q_i^\lambda x_i$，$K''(\lambda)=\sum_i q_i^\lambda(x_i-K'(\lambda))^2$。在非常数情形，$q_i^\lambda>0$ 使方差严格正，$c(\lambda)=\lambda K'(\lambda)-K(\lambda)$ 从 $c(0)=0$ 开始，且 $c'(\lambda)=\lambda K''(\lambda)>0$。当 $\lambda\to\infty$ 时，把和中每个指数都除以 $e^{\lambda M}$，得
$$
K(\lambda)=\lambda M+\log\!\left(\eta+\sum_{i\notin A}p_i e^{-\lambda(M-x_i)}\right).
$$
同时 $M-K'(\lambda)=O(e^{-\lambda\delta})$，其中 $\delta=\min_{i\notin A}(M-x_i)>0$，所以 $\lambda(M-K'(\lambda))\to0$。由此 $c(\lambda)\to-\log\eta$；介值定理与严格递增性给出 (12.3) 的唯一解。用它代入 (12.1) 至 (12.2)，$q^\lambda$ 取等，而任何其他 $q$ 若也取等，须有 $D(q\|q^\lambda)=0$，即 $q=q^\lambda$。

零预算只有 $p$ 可行。若某个 $q$ 的期望损失等于 $M$，它必须全支撑在 $A$ 上，此时
$$
D(q\|p)=D(q\|p(\,\cdot\mid A))-\log\eta .
$$
故第一次能达到 $M$ 的预算是 $-\log\eta$，且第一次只能取条件分布；预算更大时条件分布仍可行。最后，(12.2) 对每个正 $\lambda$ 给对偶上界，中间预算已经有一个取等的 $\lambda$；零预算时让 $\lambda\downarrow0$，右边趋 $K'(0)=\mathbb E_p x$；饱和时让 $\lambda\to\infty$，右边趋 $M$。常数损失给 $K(\lambda)=\lambda M$，由同一个无穷远极限验证 (12.4)。

因此，「把全部概率放在最差一格」未必是达到最大损失时最省预算的做法。如果多格都同样差，按原来的相对比例把它们保留，花费的是到整个最坏集合的距离，而不是到某一个原本罕见的点的距离。

## 习题

<div data-mb-exercise="ch12-ex01">

**练习 12.1。** 公平的两场景损失分别为零和一。若预算为 $\frac34\log3-\log2$，求最坏分布和期望损失，并核对它不是已饱和预算。

</div>

<div data-mb-exercise="ch12-ex02">

**练习 12.2。** 取 $p=(1/2,1/3,1/6)$，损失 $x=(1,3,3)$。求第一次达到损失三的预算和分布，再求单把全部概率压在第二格至少需要的预算。

</div>

<div data-mb-exercise="ch12-ex03">

**练习 12.3。** 取 $p=(1/6,1/3,1/2)$，损失 $x=(0,1,2)$，以 $\lambda=\log2$ 作倾斜。求新概率、所花预算和该预算下的最大期望损失。

</div>

<div data-mb-exercise="ch12-ex04">

**练习 12.4。** 设事件 $B$ 的名义概率为 $p_B\in(0,1)$。证明只问最大事件概率 $q(B)$ 时，可把问题缩成一个二点相对熵不等式，写出使 $q(B)=1$ 可行的最小预算。

</div>

<div data-mb-exercise="ch12-ex05">

**练习 12.5。** 将损失全部改成 $x_i'=a x_i+b$，其中 $a>0$。比较最坏值、最坏分布和内部预算时的新倾斜参数。若只加常数而不缩放，参数会变吗？

</div>

[本章习题解答](SOLUTIONS.md#第十二章)
