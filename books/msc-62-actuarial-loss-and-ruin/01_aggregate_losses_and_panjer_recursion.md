# 第一章　从当期笔数算到总损失

一份虚构的台账，每隔一段时间记录发生了几笔损失，每笔再按同一种单位记成整数。有的时段没有记录，有的时段虽有记录，每笔金额却为零。只知道平均笔数和平均金额，可以相乘得到平均总损失，却还回答不了下一期总额是否为零、或至多是两个单位。要算这些概率，笔数与单笔金额需要保留各自的分布。

## 1.1　随机笔数的卷积如何合在一起

令 $\mathbb Z_{\ge0}=\{0,1,2,\ldots\}$。设 $N$ 是取值于 $\mathbb Z_{\ge0}$ 的随机笔数，$X_1,X_2,\ldots$ 是取值于同一集合的独立同分布随机变量，表示单笔损失额，且整个序列与 $N$ 独立。定义一段时间的总损失

$$
S=\sum_{i=1}^{N}X_i .
$$

在 $N=0$ 时，空和为零。对任意非负整数值随机变量 $V$，记其概率生成函数为 $G_V(z)=\mathbb E[z^V]$，其中 $z\in[0,1]$ 且 $0^0=1$。这个约定使 $G_V(0)=\mathbb P(V=0)$。写 $g(z)=G_{X_1}(z)$、$p_j=\mathbb P(X_1=j)$。

**命题 1.1（随机和的生成函数）。** 在上述独立同分布和独立笔数假设下，

$$
G_S(z)=G_N(g(z)),\qquad \mathbb P(S=0)=G_N(p_0).
$$

**证明。** 按 $N$ 的取值分解期望。固定 $N=n$ 后，独立性保证 $X_1,\ldots,X_n$ 的联合分布保持为同一单笔分布的乘积，于是

$$
\mathbb E[z^S]
=\sum_{n\ge0}\mathbb P(N=n)\,\mathbb E\!\left[\prod_{i=1}^n z^{X_i}\right]
=\sum_{n\ge0}\mathbb P(N=n)\,g(z)^n .
$$

这里 $n=0$ 的乘积为一，$0\le g(z)\le1$ 保证所有项可求和。取 $z=0$ 即得零损失概率。

当单笔损失恒为正时，$p_0=0$，零损失概率恰是 $\mathbb P(N=0)$。若允许单笔为零，还要计入有正笔数、但每笔金额都为零的记录。

## 1.2　Poisson 笔数与复合损失的矩

现在令 $N\sim\operatorname{Poisson}(\lambda)$，其中 $0\le\lambda<\infty$。当 $\lambda=0$ 时，$N=0$ 几乎必然。Poisson 质量代入生成函数即得 $G_N(z)=\exp(\lambda(z-1))$，所以

$$
F(z):=G_S(z)=\exp\bigl(\lambda(g(z)-1)\bigr),\qquad
\mathbb P(S=0)=e^{-\lambda(1-p_0)}.
$$

由此得到的 $S$ 称为复合 Poisson 总损失。

**命题 1.2（复合 Poisson 总损失的方差）。** 若 $\mathbb E X_1^2<\infty$，则

$$
\mathbb E S=\lambda\mathbb E X_1,\qquad
\operatorname{Var}(S)=\lambda\mathbb E X_1^2.
$$

**证明。** 记 $\mu_X=\mathbb E X_1$、$\sigma_X^2=\operatorname{Var}(X_1)$。给定 $N=n$，$S$ 的期望是 $n\mu_X$，方差是 $n\sigma_X^2$。Poisson 笔数的均值和方差都是 $\lambda$，可由 $G_N'(1)=\lambda$、$G_N''(1)=\lambda^2$ 计算。应用全期望与全方差公式，得到 $\mathbb E S=\lambda\mu_X$ 和 $\operatorname{Var}(S)=\lambda\sigma_X^2+\lambda\mu_X^2=\lambda\mathbb E X_1^2$。

后一式的两项分别来自同一笔数下的金额波动，以及笔数变化时条件均值的波动。即使每笔金额固定为一个单位，后者在 $\lambda>0$ 时也会使总损失有正方差。

## 1.3　从零损失出发逐格递推

逐个笔数求卷积，再按 Poisson 概率混合，原则上能给出每个总额的质量。对整数总额，可以从同一个生成函数导出更直接的逐格算法。

**定理 1.3（Poisson 情形的 Panjer 递推）。** 令 $f_j=\mathbb P(S=j)$。在复合 Poisson 模型下，

$$
f_0=e^{-\lambda(1-p_0)},\qquad
f_j=\frac{\lambda}{j}\sum_{\ell=1}^j \ell p_\ell f_{j-\ell}
\quad(j\ge1).
$$

**证明。** $g(z)=\sum_{j\ge0}p_jz^j$ 和 $F(z)=\sum_{j\ge0}f_jz^j$ 是概率生成函数。对任意 $r\in(0,1)$，两级数及各自导数级数在 $[0,r]$ 上绝对一致收敛，因为系数介于零和一之间，可用 $\sum_j r^j$、$\sum_{j\ge1}jr^{j-1}$ 控制。对 $F(z)=\exp(\lambda(g(z)-1))$ 求导，得 $zF'(z)=\lambda zg'(z)F(z)$。右端可作绝对收敛的乘积展开。比较第 $j$ 个系数，便有

$$
j f_j=\lambda\sum_{\ell=1}^j \ell p_\ell f_{j-\ell}.
$$

初值 $f_0$ 已由零损失公式给出。递推式中只用到严格较小下标的质量，故为每个 $j\ge1$ 唯一给出下一个系数。若 $\lambda=0$ 或 $p_0=1$，它直接给出 $f_j=0$（$j\ge1$）。

单笔金额可以没有有限均值，因为递推只使用小于当前总额的有限个权重。若只需计算到总额 $J$，递推中不会使用任何 $p_j$（$j>J$）。这些尾部质量仍会影响完整模型，但不会直接分配为不超过 $J$ 的正总损失。

在虚构台账中取 $\lambda=2$，且 $(p_0,p_1,p_2)=(1/2,1/4,1/4)$，其余质量为零。初值 $f_0=e^{-1}$。在递推中，正金额只有 $1$ 和 $2$ 两个取值，逐格得到

$$
f_1=\frac12e^{-1},\qquad
f_2=\frac58e^{-1},\qquad
f_3=\frac{13}{48}e^{-1}.
$$

例如 $2f_2=2((1/4)f_1+(1/2)f_0)$。因此 $\mathbb P(S\le2)=17/(8e)$。若需核对两个矩，可以先算 $\mathbb E X_1=3/4$、$\mathbb E X_1^2=5/4$，再得到 $\mathbb E S=3/2$、$\operatorname{Var}(S)=5/2$。

## 1.4　相同的平均金额能来自不同组合

设每个期间固定发生两笔损失，其中第一类固定一笔、金额为 $1$，第二类也固定一笔、金额为 $3$。两笔总额恒为 $4$。若从单笔记录汇总出「金额 $1,3$ 各占一半」，再用该分布独立地抽两笔，则总额 $2,4,6$ 的概率变成 $1/4,1/2,1/4$。这两个总额分布同有期望 $4$，但第一个方差为零，第二个方差为 $2$。

因此在按类型固定笔数时，将单笔金额汇成一个混合分布并独立抽样会改变笔数与类型的组合方式。若各类型的笔数是独立 Poisson，则可用生成函数乘积重新核对混合表示，[习题 1.4](SOLUTIONS.md#mb-solution-ar-01-04-answer)给出一组可计算的例子。

[下一章](02_discrete_reserve_and_ruin.md)把每期总损失作为一个随机增量，比较累计准备金第一次跌破零的概率。

## 习题

<div data-mb-exercise="ar-01-01">

**1.1　正笔数也会零损失。** 设 $N\sim\operatorname{Bernoulli}(3/5)$，单笔损失为 $0$ 或 $2$，概率依次为 $1/3,2/3$，且独立性如本章。求总损失的生成函数、零损失概率、均值和方差。

</div>

<div data-mb-exercise="ar-01-02">

**1.2　只能落在偶数格。** 设 $\lambda=3$，单笔损失取 $0,2$，概率分别为 $1/3,2/3$。用递推求 $f_0,\ldots,f_4$，并从生成函数判断 $S/2$ 的分布。

</div>

<div data-mb-exercise="ar-01-03">

**1.3　三个单位的总额有两条来路。** 设 $\lambda=1$，单笔损失取 $1,3$，概率各为 $1/2$。求 $f_0,\ldots,f_3$、$\mathbb P(S\le2)$ 和总损失方差。另按笔数分解来验算 $f_3$。

</div>

<div data-mb-exercise="ar-01-04">

**1.4　两个不同金额的 Poisson 来源。** 两类笔数分别是独立的 $\operatorname{Poisson}(1)$、$\operatorname{Poisson}(2)$，每笔金额分别固定为 $1,3$。求总损失的生成函数，辨认一个等价的复合 Poisson 表示并计算总额等于 $2$ 的概率。若将两类单笔金额等权混合，解释为什么组合不再等价。

</div>

<div data-mb-exercise="ar-01-05">

**1.5　笔数透露了第一笔的金额。** 设 $X_i$ 相互独立且均为 $\operatorname{Bernoulli}(1/2)$，令 $N=X_1$。求实际总损失的分布，并比较按 $G_N(g(z))$ 形式代入边缘分布得到的结果。明确原随机和公式中的哪项条件失效。

</div>
