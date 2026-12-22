# 第十五章　忙期下方的面积，怎样给出长期平均工作量

只知道服务台忙了多久，还不知道顾客到来时会面对几笔没做完的工作。短时间内积压很高和长时间内积压很低，可以有相同的忙期长度，却给出不同的平均等待。本章沿着工作量曲线，一面计算它什么时候回到零，一面把曲线下面的面积记下来；再用每次归零后重新开始的周期，求长期平均。

## 15.1 起点固定时，先求到空之前的面积

沿用[第十四章](14_mg1_busy_period_branching.md)的 $M/G/1$ 模型，设 $b_2=\mathbb ES^2<\infty$、$\rho<1$，工作量 $W(t)$ 在忙时以速率一减少，在到达时跳增服务时长。初始给 $W(0)=w>0$，$\tau_w$ 是首次清空的时刻。上一章的根服务换成常数 $w$ 后，
$\tau_w\overset d=w+\sum_{j=1}^{K_w}B_j$，$K_w\sim\operatorname{Pois}(\lambda w)$，所以
$$
\mathbb E\tau_w=\frac{w}{1-\rho},\qquad
\mathbb E\tau_w^2=w^2(1+\lambda\mathbb EB)^2+\lambda w\,\mathbb EB^2<\infty.
$$

**定理 15.1（到空前的平均面积）。** 有
$$
\mathbb E\int_0^{\tau_w}W(t)\,dt
=\frac{w^2+\lambda b_2 w/(1-\rho)}{2(1-\rho)} .
$$

**证明。** 在到达间，$W^2$ 的变化速度为 $-2W$；一次带来时长 $S$ 的到达，将其增加 $2W(t-)S+S^2$。将这些变化加到 $T\wedge\tau_w$。用带标记泊松补偿（服务标记与过去独立）取期望时，跳跃项的平均增量为 $(2\rho W(t-)+\lambda b_2)\,dt$；截停条件是「尚未清空」，可以用截至停时的可预测指标。与连续下降项合并，得到
$$
2(1-\rho)\mathbb E\int_0^{T\wedge\tau_w}W(t)\,dt
=w^2+\lambda b_2\,\mathbb E(T\wedge\tau_w)-\mathbb EW(T\wedge\tau_w)^2.
$$
取期望的各项可积：整段无空闲，所以初始加全部尚未清空前到达的工作量正好是 $\tau_w$，于是截停前 $W$ 也不超过 $\tau_w$，跳跃平方和被某个常数乘 $\tau_w^2$ 所支配。让 $T\to\infty$，面积单调收敛，$W(T\wedge\tau_w)^2$ 由同一支配趋于零。代入第一矩即可。 $\square$

这个平方账本只用到下降与跳跃两部分。关于一般输入下用储存过程的鞅处理类似问题，参见 [Kella 与 Whitt](https://www.cambridge.org/core/journals/journal-of-applied-probability/article/abs/useful-martingales-for-stochastic-storage-processes-with-levy-input/EE4138C58FB2F886B5A3390A9D94964C)。

## 15.2 一个周期平均多少面积、多久

以一次清空为周期起点，下一个到来之前为空闲，平均等待时间 $1/\lambda$；随后有一个由 $S$ 发起的新忙期，平均时长 $b_1/(1-\rho)$。所以周期平均长度为
$$
\mathbb EC=\frac1\lambda+\frac{b_1}{1-\rho}=\frac1{\lambda(1-\rho)} .
$$
空闲面积为零。新开忙的 $S$ 独立于之后的到达，按它平均定理 15.1，其中 $w^2$ 变成 $b_2$、$w$ 变成 $b_1$。周期平均面积为
$$
\mathbb EA=\frac{b_2}{2(1-\rho)^2}.
$$
标记泊松到达的强 Markov 性给从各次清空起的周期独立同分布。对前 $n$ 个完整周期用强大数律，面积和除以长度和趋于 $\mathbb EA/\mathbb EC$。若在两个周期之间停止，最后残余面积不超过下一个完整周期的面积；单个周期的面积除以周期数趋于零（可由相邻两个平均和作差），长度也同理。故从空系统出发的长期时间平均为
$$
\lim_{T\to\infty}\frac1T\int_0^T W(t)\,dt
=\frac{\lambda b_2}{2(1-\rho)}
\quad\text{几乎必然}.
$$
这与[第七章](07_mg1_waiting_laplace_transform.md)的平稳平均等待公式一致：先来先服务下，进门前看到的工作量就是等待它开始服务的时间；泊松到达取样的依据见[第八章](08_continuous_workload_and_pasta.md)。上面的周期推导把分子、分母分别算出，并没有拿一次忙期的平均面积除以它自己的随机长度后再求期望。

## 习题

[查看本章题解](SOLUTIONS.md#第十五章)

<div data-mb-exercise="ch15-ex01">

**练习 15.1。** $\lambda=1/2$ 且 $S=1$。先求固定初始工作量 $w=2$ 时到空的期望时长和面积；再求空系统重新开忙时的周期平均面积与长期工作量。

</div>

<div data-mb-exercise="ch15-ex02">

**练习 15.2。** 把一个周期内的「忙的时间」当作报酬，求长期运行中忙的时间比例。为什么这个比例不需要知道二阶服务矩？

</div>

<div data-mb-exercise="ch15-ex03">

**练习 15.3。** 相同到达率 $\lambda=0.7$、平均服务时长一，一种服务长度恒定，另一种为指数。算两套系统的长期平均工作量。忙的时间比例有什么不同？

</div>

<div data-mb-exercise="ch15-ex04">

**练习 15.4。** 无任何新到达时，从 $w$ 到零的面积是多少？保持服务分布及 $w$ 固定，核对定理 15.1 在 $\lambda$ 趋零时的结果。说明为何无需在 $\lambda=0$ 硬定义新的再生周期。

</div>

<div data-mb-exercise="ch15-ex05">

**练习 15.5。** 如果 $\rho<1$ 但 $b_2=\infty$，证明从空开始的周期平均长度仍有限，周期平均面积却无限。只用开忙的初始服务长度给面积下界即可。

</div>
