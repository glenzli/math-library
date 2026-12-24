# 第三十八章　随机箱子怎样生成带权集合分割

把标号独立投进固定数量的箱子，再把同箱的标号放进同一块，一般不会给出均匀分割。一个三块分割比一个一块分割更需要互异的箱号，箱子数固定时，这种差异不会消失。上一章的 Poisson 矩公式提示了一种补偿：先以适当的概率选择箱子总数，再投标号；算完之后，空箱数竟与得到的分割本身独立。

## 38.1 先抽箱子，再忘掉箱号

令 $\theta>0,n\ge1$，目标分割定律为

$$
\mathbb P(\Pi=\pi)=\frac{\theta^{|\pi|}}{B_n(\theta)},
$$

其中 $|\pi|$ 是块数；$\theta=1$ 是均匀分割。以[第三十七章](37_touchard_poisson_moments_and_block_count_roots.md)的矩公式为归一化，作以下构造：

1. 抽箱子数 $M$，取 $m\ge1$ 的概率为
   $e^{-\theta}\theta^m m^n/(m!\,B_n(\theta))$。
2. 条件于 $M=m$，让 $n$ 个有标号元素独立均匀地进入 $m$ 个有号箱子。之后忘掉箱号和空箱，保留非空原像组成的分割。

**定理 38.1（Stam 分配及空箱独立性）。** 上述构造给出目标分割定律，且空箱数 $L=M-|\Pi|$ 独立于 $\Pi$，服从 $\operatorname{Poisson}(\theta)$。

**证明。** 固定有 $k$ 块的一份分割 $\pi$。有 $m\ge k$ 个箱子时，这些块可单射进箱子，方法数为 $(m)_{\underline k}$。投放函数总数是 $m^n$，故条件概率为 $(m)_{\underline k}/m^n$；$m<k$ 时为零。令 $m=k+l$，与箱子概率相乘，恰为

$$
\mathbb P(\Pi=\pi,L=l)
=\frac{\theta^k}{B_n(\theta)}\cdot e^{-\theta}\frac{\theta^l}{l!},
\qquad l\ge0.
$$

后因子对 $l$ 求和为一，因此前因子是分割的边际概率；联合概率的乘积分解同时证明独立性。若事先把 $M$ 固定下来，$L$ 与块数的和就固定，不能误用这一独立结论。

## 38.2 总箱数与块数的矩可以互相校对

记 $K=|\Pi|$。从箱子分布可见，$\mathbb E M=B_{n+1}(\theta)/B_n(\theta)$，$\mathbb E M^2=B_{n+2}(\theta)/B_n(\theta)$。因为 $M=K+L$ 且 $K,L$ 独立，空箱数的均值和方差均为 $\theta$，所以

$$
\begin{aligned}
\mathbb E K&=\frac{B_{n+1}(\theta)}{B_n(\theta)}-\theta
=\theta\frac{B'_n(\theta)}{B_n(\theta)},\\
\operatorname{Var}K&=\frac{B_{n+2}(\theta)}{B_n(\theta)}-
\left(\frac{B_{n+1}(\theta)}{B_n(\theta)}\right)^2-\theta .
\end{aligned}
$$

第一个公式的最后等号由 Touchard 递推得到，也可直接按分割的权对参数求导。两个模型因此给同一个块数平均值，但箱子法保留了额外的空箱这一项；算方差时减去的是 $\operatorname{Var}L$，不能将其误当作第二矩的差。

## 38.3 指定块的大小和递归抽取

固定含标号 $1$ 的集合 $A\subseteq[n]$，$|A|=s$。要求 $A$ 恰是 $1$ 所在的块时，余下 $n-s$ 个标号可作任意分割。这部分权的总和为 $B_{n-s}(\theta)$，再乘上指定块的权 $\theta$，所以

$$
\mathbb P\bigl(\text{标号 }1\text{ 所在块为 }A\bigr)
=\frac{\theta B_{n-s}(\theta)}{B_n(\theta)}.
$$

这给出一种完全有限的抽取方式：先以 $\binom{n-1}{s-1}\theta B_{n-s}(\theta)/B_n(\theta)$ 为概率选大小 $s$，再在含 $1$ 的 $s$ 元集中均匀选一个给定块，最后在其余标号上递归作同参数的分割。条件于这份块，归一化只在补集上的权之间进行，因此补集的分布确是同参数的分割定律。它与箱子抽取的方式不同，但结果具有同一个目标分布。

类似的计数还给出了指定大小的块数。设 $C_j$ 是大小恰为 $j$ 的块数，对每个 $j$ 元子集记是否真的形成一块的指示函数并求和，则

$$
\mathbb E C_j=\binom nj\,\frac{\theta B_{n-j}(\theta)}{B_n(\theta)}.
$$

两个不同子集要同时作为块，首先必须不交。这正是块数有简单总生成函数，具体各块事件却不一般独立的地方。

## 练习

<div data-mb-exercise="ch38-ex01">

取 $n=2,\theta=2$。求 $K$ 的概率表和 $\mathbb P(M=1)$。再在给定 $K=1$ 的条件下求 $\mathbb P(M=2\mid K=1)$。

</div>

<div data-mb-exercise="ch38-ex02">

取 $n=4,\theta=1$。分别用块数四个概率和用箱子矩的差计算 $K$ 的均值与方差，核对两种办法一致。

</div>

<div data-mb-exercise="ch38-ex03">

取 $n=5,\theta=1$。求标号 $1$ 所在块的大小分布，并判断它的最可能大小。不要把指定块的概率当成块大小的概率。

</div>

<div data-mb-exercise="ch38-ex04">

证明指定的 $r\ge1$ 个不同标号都落在同一块的概率为 $B_{n-r+1}(\theta)/B_n(\theta)$。在 $n=4,\theta=1$ 时，检查事件 $1\sim2$ 和 $3\sim4$ 是否独立。

</div>

<div data-mb-exercise="ch38-ex05">

令 $n\ge3$，求单元素块数 $C_1$ 与双元素块数 $C_2$ 的乘积期望。再在 $n=4,\theta=1$ 时求它们的协方差，说明哪一步排除了相交的子集。

</div>
