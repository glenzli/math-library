# 第五十一章　M/G/1 队长的复合几何表示与重交通极限

M/G/1 队列具有可以精确写出的等待时间 Laplace 变换。借助分布 Little 恒等式，这一结果还可以用于计算平稳队长的生成函数，但更重要的是把队长解释为若干个独立随机计数的和：每个计数分别对应一段剩余服务时间或自身服务时间的 Poisson 到达数。本章从该分解出发，求出队长方差、高阶矩条件以及重交通时的分布尺度，并对照指数和确定服务时的表达。

## 51.1 队长生成函数及复合几何结构

沿用[上一章](50_fcfs_distributional_little_and_departure_counts.md)的稳态 M/G/1 FCFS 规则。服务需求 $B>0$，设 $b_j=\mathbb EB^j$，先假设 $0<b_1<\infty$。令到达速率 $\lambda>0$、$\rho=\lambda b_1<1$，服务需求的 Laplace 变换为 $\widetilde B(s)=\mathbb Ee^{-sB}$。典型到达等待时间 $W$ 与该任务服务需求 $B$ 独立，因为等待时间由它之前的系统状态决定，所以 $\widetilde T(s)=\widetilde W(s)\widetilde B(s)$。

**定理 51.1（M/G/1 队长的精确生成函数）。** 对 $z\in[0,1)$，

$$
 G_N(z)=(1-\rho)
 \frac{(1-z)\widetilde B(\lambda(1-z))}
      {\widetilde B(\lambda(1-z))-z}.
 \tag{51.1}
$$

在 $z=1$ 处连续延拓为一，且 $P(N=0)=1-\rho$。

**证明。** 由分布 Little 恒等式，

$$
 G_N(z)=\widetilde W(\lambda(1-z))
          \widetilde B(\lambda(1-z)).
$$

再代入[第七章](07_mg1_waiting_laplace_transform.md)的 Pollaczek–Khinchine 等待变换 $\widetilde W(s)=(1-\rho)s/[s-\lambda+\lambda\widetilde B(s)]$，消去 $\lambda$ 得（51.1）。因 $z\uparrow1$ 时 $G_N(z)\to1$，可连续延拓；对 $z<1$，$1-\widetilde B(\lambda(1-z))\le\lambda(1-z)b_1<1-z$，所以分母严格正。在 $z=0$ 时，分子分母都有 $\widetilde B(\lambda)>0$，消去即得空系统概率 $1-\rho$。

定义平衡剩余服务分布 $R$，其尾概率和 Laplace 变换为

$$
 P(R>x)=\frac1{b_1}\int_x^\infty P(B>y)\,dy,\qquad
 \widetilde R(s)=\frac{1-\widetilde B(s)}{b_1s}.
$$

由上尾积分，该分布合法。第七章的等待时间几何和表示给 $W\overset d=\sum_{i=1}^K R_i$，其中 $K$ 为 $P(K=k)=(1-\rho)\rho^k$ 的几何变量，$R_i$ 是独立平衡剩余服务变量、与 $K$ 独立。

**定理 51.2（队长的独立计数分解）。** 构造与上式独立的服务变量 $B$，再在给定各时间长度后独立生成 Poisson 计数 $J_B$ 与 $J_1,J_2,\ldots$，其条件均值分别为 $\lambda B$ 和 $\lambda R_i$。那么

$$
 N\ \overset d=\ J_B+\sum_{i=1}^K J_i.
 \tag{51.2}
$$

所有 $J_i$ 独立同分布，$J_B$ 独立于这组计数及 $K$；$K$ 与全部 $J_i$ 独立。

**证明。** 上述独立时间变量构造使 $B+\sum_{i\le K}R_i$ 与典型任务逗留时间 $T$ 同分布。给定全部时间变量和 $K$，独立 Poisson 计数的和为均值 $\lambda(B+\sum_{i\le K}R_i)$ 的 Poisson 变量；这可由生成函数相乘得出。再对时间和 $K$ 去条件化，由（50.2）恰得平稳人数的分布，故证明（51.2）。

这里的 $K$ 不是原队列路径中正在排队的任务数，而是等待分布的几何和表示的辅助变量。$J_B$ 也不是系统内固定某个任务的子客户数量，只是混合计数构造的一个组成部分。

## 51.2 平稳队长前两阶矩

**命题 51.3（均值及方差）。** 若 $b_2<\infty$，队长均值为

$$
 \mathbb EN=\rho+\frac{\lambda^2b_2}{2(1-\rho)}.
 \tag{51.3}
$$

若再有 $b_3<\infty$，则

$$
 \begin{aligned}
 \operatorname{Var}(W)&=\frac{\lambda b_3}{3(1-\rho)}
        +\frac{\lambda^2b_2^2}{4(1-\rho)^2},\\
 \operatorname{Var}(N)&=\mathbb EN+\lambda^2
       \left[b_2-b_1^2+\frac{\lambda b_3}{3(1-\rho)}
        +\frac{\lambda^2b_2^2}{4(1-\rho)^2}\right].
 \end{aligned}
 \tag{51.4}
$$

**证明。** 由剩余服务尾概率的积分表示，Tonelli 定理给

$$
 \mathbb ER=\frac{b_2}{2b_1},\quad
 \mathbb ER^2=\frac{b_3}{3b_1},\quad
 \mathbb E K=\frac{\rho}{1-\rho},\quad
 \operatorname{Var}(K)=\frac{\rho}{(1-\rho)^2}.
$$

对等待的独立几何和用全期望和全方差，

$$
 \mathbb EW=\frac{\rho}{1-\rho}\mathbb ER,\qquad
 \operatorname{Var}(W)=
  \frac{\rho}{1-\rho}\operatorname{Var}(R)
          +\frac{\rho}{(1-\rho)^2}(\mathbb ER)^2.
$$

将 $\rho=\lambda b_1$ 及剩余服务矩代入，再整理剩余均值平方项系数即可得到第一等待方差公式。又 $T=W+B$ 且二者独立，故 $\mathbb ET=b_1+\mathbb EW$，$\operatorname{Var}(T)=b_2-b_1^2+\operatorname{Var}(W)$。应用上一章（50.4）的分布矩关系，得到（51.3）和队长方差式。

**推论 51.4（服务矩与队长矩的关系）。** 对任意整数 $k\ge1$，若 $\lambda>0$、$\rho\in(0,1)$，则平稳队长的 $k$ 阶矩有限，当且仅当服务时间的 $k+1$ 阶矩有限。

**证明。** 平衡剩余服务分布有 $\mathbb ER^k=b_{k+1}/[(k+1)b_1]$，由尾积分和 Tonelli 证明。若 $b_{k+1}<\infty$，则 $\mathbb EB^k$ 和 $\mathbb ER^k$ 有限。由凸性，对固定 $K\ge1$，$(\sum_{i=1}^K R_i)^k\le K^{k-1}\sum_{i=1}^K R_i^k$，因此等待的 $k$ 阶矩不超过 $\mathbb E K^k\,\mathbb ER^k$，而几何变量的所有正整数矩有限。于是 $T$ 的 $k$ 阶矩有限；由（50.2）的阶乘矩等式与非负整数 $N$ 的普通幂可展开为有限个低阶阶乘幂的线性组合，知 $\mathbb EN^k$ 有限。

反过来，若 $b_{k+1}=\infty$，则 $\mathbb ER^k=\infty$。事件 $K\ge1$ 具有正概率 $\rho$，且与 $R_1$ 独立，因此 $W$ 的 $k$ 阶矩无穷，$T\ge W$ 也有无穷的 $k$ 阶矩。由上一章的阶乘矩等式（扩展实数意义下），$N$ 的 $k$ 阶阶乘矩无穷，且该项不超过 $N^k$，故普通 $k$ 阶矩无穷。

## 51.3 固定服务规律的重交通人数尺度

考虑固定服务分布 $B$，$b_2<\infty$，并令到达速率 $\lambda\uparrow1/b_1$，利用率 $\rho=\lambda b_1\uparrow1$。对每个速率取对应平稳队列的变量 $W_\lambda,T_\lambda,N_\lambda$。

**定理 51.5（重交通下缩放队长）。** 当 $\rho\uparrow1$，

$$
 (1-\rho)N_\lambda
 \Longrightarrow
 \operatorname{Exp}\left(\text{均值 }\frac{b_2}{2b_1^2}\right).
 \tag{51.5}
$$

**证明。** 令 $\epsilon=1-\rho$、$r=\mathbb ER=b_2/(2b_1)>0$。由等待的几何和变换，对于固定 $s>0$，

$$
 \mathbb Ee^{-s\epsilon W_\lambda}
 =\frac{\epsilon}{1-\rho\widetilde R(s\epsilon)}
 \longrightarrow \frac1{1+rs},
$$

其中使用 $\widetilde R(s\epsilon)=1-rs\epsilon+o(\epsilon)$，这一展开由有限均值和支配收敛得到。因此 $\epsilon W_\lambda\Longrightarrow\operatorname{Exp}(\text{均值 }r)$。自身服务时间乘 $\epsilon$ 趋零于概率，故 $\epsilon T_\lambda$ 有相同极限；同时 $\lambda\to1/b_1$，得到 $\epsilon\lambda T_\lambda$ 的极限为均值 $r/b_1=b_2/(2b_1^2)$ 的指数分布。

由分布 Little 恒等式，可在辅助概率空间上取同分布的 $T_\lambda$ 与条件于它的 Poisson 人数 $N'_\lambda$，使其边缘分布分别等于原 $T_\lambda,N_\lambda$。此时 Poisson 条件方差给

$$
 \mathbb E[(\epsilon N'_\lambda-\epsilon\lambda T_\lambda)^2]
 =\epsilon^2\lambda\mathbb ET_\lambda
 =\epsilon^2\rho+\epsilon\,\frac{\lambda^2 b_2}{2}\longrightarrow 0 .
$$

所以缩放后的人数与其混合参数之差趋零于平方均值。结合前一个分布极限及 Slutsky 定理即可得到（51.5）。

这个过程还明确说明，重交通缩放后混合 Poisson 计数自身的额外随机波动消失，主要波动来自逗留时间中的等待。如果服务二阶矩不存在，就无法引用上述有限均值展式及平方均值界。

## 51.4 指数与确定服务的比较

**例题 51.6（指数服务）。** 若服务为速率 $\mu$ 的指数分布，则 $b_1=1/\mu,b_2=2/\mu^2$，$\widetilde B(s)=\mu/(\mu+s)$。将其代入（51.1）并约分，得到

$$
 G_N(z)=\frac{1-\rho}{1-\rho z},
$$

故 $N$ 为几何变量。重交通人数系数 $b_2/(2b_1^2)=1$，与几何分布的直接缩放极限一致。

**例题 51.7（确定服务）。** 若 $B=b>0$ 恒定，$\rho=\lambda b$，平衡剩余服务 $R$ 均匀于 $[0,b]$。因而（51.1）给

$$
 G_N(z)=(1-\rho)
          \frac{(1-z)e^{-\rho(1-z)}}{e^{-\rho(1-z)}-z}.
$$

同时 $\mathbb EN=\rho+\rho^2/[2(1-\rho)]$，由（51.5）给重交通缩放人数均值为 $1/2$ 的指数极限。尽管两种服务规律具有相同的平均持续时间，确定服务具有更小的二阶矩，所以其极限尺度为指数服务的一半；这并非从平均服务率本身就能推知的性质。

## 51.5 小结：工作量波动传播到完整人数分布

M/G/1 的等待时间几何和表征可借分布 Little 恒等式转换为队长的独立混合 Poisson 计数分解。它给空系统概率、均值、方差以及所有正整数阶矩有限性的条件。重交通时队长的尺度来自等待时间的剩余服务均值，而混合计数自身的波动在相同缩放下消失；这解释了服务分布二阶矩怎样具体进入人数的极限规律。

## 习题

[查看本章题解](SOLUTIONS.md#第五十一章)

<div data-mb-exercise="ch51-ex01">

**练习 51.1。** 服务时间恒为二，到达速率 $1/4$。求利用率、空系统概率与系统平均人数。

</div>

<div data-mb-exercise="ch51-ex02">

**练习 51.2。** 在练习 51.1 的模型中，用（51.4）求等待时间方差和队长方差。

</div>

<div data-mb-exercise="ch51-ex03">

**练习 51.3。** 服务时间服从形状二、速率二的 Gamma 分布。求重交通极限（51.5）的指数均值，并与平均服务时间同为一的指数服务和确定服务比较。

</div>

<div data-mb-exercise="ch51-ex04">

**练习 51.4。** 若服务时间的二阶矩有限、三阶矩无穷，说明平稳队长的均值和方差各自是否有限，并解释原因。

</div>

<div data-mb-exercise="ch51-ex05">

**练习 51.5。** 在 M/M/1 中，直接利用几何队长生成函数，证明 $(1-\rho)N$ 的 Laplace 变换趋于 $1/(1+s)$，与定理 51.5 一致。

</div>
