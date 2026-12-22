# 第九章　很少的质量跑得很远，为什么还能挡住收敛

弱收敛只用有界连续的试纸去测分布。若百万分之一的质量跑到越来越远的地方，任何一张有界试纸都几乎看不到它；但搬运账单同时乘上质量和距离的幂，这笔账却可能一点也没有变小。第七章的紧空间没有这类麻烦，因为距离统一有界。本章在实线上把观察到的局部分布与远处搬运代价分开控制，再说明从一个分布中反复取样所得的经验分布，何时能在 Wasserstein 距离中追上原分布。

## 9.1 弱收敛先给公共质量刻度上的逐点比较

设 $\mu_n,\mu$ 为实线概率律，写 $\mu_n\Rightarrow\mu$ 表示对有界连续函数的积分收敛。记 $Q_n,Q$ 为相应分位数。

**引理 9.1（弱收敛推出分位数几乎处处收敛）。** 若 $\mu_n\Rightarrow\mu$，则 $Q_n(u)\to Q(u)$ 对 $Q$ 的每个连续点 $u\in(0,1)$ 成立，故对几乎每个 $u$ 成立。

**证明。** 固定连续点 $u$，写 $q=Q(u)$，任给 $\varepsilon>0$。可取连续点 $x^-\in(q-\varepsilon,q)$ 使 $F_\mu(x^-)<u$；这是分位数的定义加上分布函数的不连续点至多可数。也可以取连续点 $x^+\in(q,q+\varepsilon)$ 满足 $F_\mu(x^+)>u$：否则 $F_\mu$ 在这个右侧区间上不超过 $u$，对任意 $v>u$ 将有 $Q(v)\ge q+\varepsilon$，和 $Q$ 在 $u$ 处连续矛盾。一旦有一个大于 $u$ 的分布函数值，就可在它右边的小段内选连续点。由弱收敛的分布函数判别，$F_{\mu_n}(x^\pm)\to F_\mu(x^\pm)$；对足够大的 $n$，$F_{\mu_n}(x^-)<u<F_{\mu_n}(x^+)$，于是按式（8.2）有 $x^-<Q_n(u)\le x^+$。让 $\varepsilon$ 任意小得结论。$Q$ 单调，不连续点至多可数。碰到真的跳点时，不必要求指定的那一个 $u$ 上也收敛。

## 9.2 用一个尾部条件补足弱收敛看不见的代价

**定理 9.2（实线 $W_p$ 收敛的三个等价条件）。** 固定 $1\le p<\infty$，令 $\mu_n,\mu\in\mathcal P_p(\mathbb R)$。下列三条等价：

1. $W_p(\mu_n,\mu)\to0$；
2. $\mu_n\Rightarrow\mu$，且 $\int |x|^p\,d\mu_n\to\int |x|^p\,d\mu$；
3. $\mu_n\Rightarrow\mu$，且 $\displaystyle\lim_{R\to\infty}\sup_n\int_{\{|x|>R\}}|x|^p\,d\mu_n=0$。

**证明。** 由定理 8.3，$W_p\to0$ 等价于在共同的均匀质量轴上有 $\|Q_n-Q\|_p\to0$。因此 $Q_n(U)\to Q(U)$ 依概率，便给其分布弱收敛。Minkowski 给 $\big|\|Q_n\|_p-\|Q\|_p\big|\le\|Q_n-Q\|_p$，故其 $p$ 次幂，即两边的绝对矩，也收敛。这得 $1\Rightarrow2$。

在条件 2 下，对固定的 $R>0$，截断函数 $m_R(x)=\min(|x|^p,R^p)$ 有界连续，所以弱收敛和矩收敛合起来给
$$
\int (|x|^p-R^p)_+\,d\mu_n
\longrightarrow \int (|x|^p-R^p)_+\,d\mu .
$$
右边随 $R\to\infty$ 趋零。而当 $|x|>2R$ 时，$(|x|^p-R^p)_+\ge(1-2^{-p})|x|^p$。给定容许误差，先取 $R$ 足够大令极限积分小，再取 $n$ 充分大，便控制所有这些 $\mu_n$ 的 $2R$ 尾部；剩下有限多个 $n$ 可通过继续增大 $R$ 同时控制，因为每个有有限矩。这得 $2\Rightarrow3$。反过来，在条件 3 中同样先截断，再用统一尾界去掉截断，直接可核对条件 2 的矩收敛。

为证 $3\Rightarrow1$，令 $\Pi_R(x)=\max(-R,\min(R,x))$。引理 9.1 与支配收敛给 $\|\Pi_R(Q_n)-\Pi_R(Q)\|_p\to0$（每个固定的 $R$）。注意
$$
\|Q_n-\Pi_R(Q_n)\|_p^p
=\int (|x|-R)_+^p\,d\mu_n
\le\int_{\{|x|>R\}}|x|^p\,d\mu_n,
$$
右端随 $R\to\infty$ 一致趋零；对 $Q$ 也可用自身的有限矩作同样处理。最后用三角不等式
$\|Q_n-Q\|_p\le\|Q_n-\Pi_R(Q_n)\|_p+\|\Pi_R(Q_n)-\Pi_R(Q)\|_p+\|\Pi_R(Q)-Q\|_p$，
先控制远处，再让中间的有界部分收敛。定理 8.3 给 $W_p\to0$。

重要的是第三条的**尾部一致趋零**，不是仅仅有 $\sup_n\int|x|^p\,d\mu_n<\infty$。例如 $\mu_n=(1-n^{-p})\delta_0+n^{-p}\delta_n$，弱收敛到 $\delta_0$，矩始终等于一；远处的质量虽越来越少，却每次正好产生总搬运成本一，所以 $W_p$ 根本不趋零。

## 9.3 经验分布的搬运距离收敛只需对应阶的矩

**推论 9.3（经验分布的 $W_p$ 一致性）。** 设 $X_i$ 为独立同分布的实随机变量，律为 $\mu\in\mathcal P_p(\mathbb R)$，定义 $\hat\mu_n=n^{-1}\sum_{i=1}^n\delta_{X_i}$。则 $W_p(\hat\mu_n,\mu)\to0$ 几乎必然。

**证明。** 对每个有理数 $t$，经验分布函数 $\hat F_n(t)=n^{-1}\sum_i\mathbf1_{\{X_i\le t\}}$ 几乎必然趋于 $F_\mu(t)$，由强大数定律。所有有理数的收敛事件的可数交仍是概率一的；在这同一个事件上，通过连续点两侧的有理数夹逼，可得 $\hat F_n(x)\to F_\mu(x)$ 对每个 $F_\mu$ 的连续点成立。故经验律弱收敛。另一方面，对 $|X_i|^p$ 运用强大数定律，因为它的一阶期望有限，$\int|x|^p\,d\hat\mu_n\to\mathbb E|X_i|^p$ 也几乎必然。在这两个事件的交上，由定理 9.2 得结论。这里只证明具体路径上的收敛，没有给一个不依赖分布尾部的统一速率。

## 习题

[查看本章题解](SOLUTIONS.md#第九章)

<div data-mb-exercise="ch09-ex01">

**练习 9.1。** 对 $\mu_n=(1-n^{-p})\delta_0+n^{-p}\delta_n$（$p\ge1,n\ge2$），严格证明弱收敛到 $\delta_0$，并求 $W_q(\mu_n,\delta_0)$ 对 $1\le q<\infty$ 的值。比较 $q<p$、$q=p$、$q>p$ 三种变化。

</div>

<div data-mb-exercise="ch09-ex02">

**练习 9.2。** $\mu$ 是 $\mathcal P_p(\mathbb R)$ 中的分布，$\mu^{(R)}$ 是将它用 $\Pi_R$ 截到 $[-R,R]$ 后的分布。用单调代表证明 $W_p(\mu,\mu^{(R)})^p=\int(|x|-R)_+^p\,d\mu$。若 $\mu$ 为支撑于 $[1,\infty)$ 的 Pareto 律，$\mathbb P(X>x)=x^{-\alpha}$（$x\ge1,\alpha>p$），求 $R\ge1$ 时精确的 $R$ 幂次与积分常数。

</div>

<div data-mb-exercise="ch09-ex03">

**练习 9.3。** 令 $\mu=(\delta_0+\delta_1)/2$、$\mu_n=(1/2-1/(2n))\delta_0+(1/2+1/(2n))\delta_1$（$n\ge2$）。验证 $\mu_n\Rightarrow\mu$，给出一个分位水平 $u$ 使 $Q_n(u)$ 不趋于 $Q(u)$，并求 $W_p(\mu_n,\mu)$。

</div>

<div data-mb-exercise="ch09-ex04">

**练习 9.4。** 设 $\nu$ 支撑于 $[-1,1]$，$\mu_n=(1-a_n)\nu+a_n\delta_n$，其中 $a_n=n^{-(p+1)},\, n\ge2$。直接从耦合给 $W_p(\mu_n,\nu)$ 上下界，并确定它的 $n$ 幂次。为什么只知道 $\mu_n\Rightarrow\nu$ 还不能给出这个量级？

</div>

<div data-mb-exercise="ch09-ex05">

**练习 9.5。** 对独立 Bernoulli$(q)$ 样本，其中 $0<q<1$，令 $\hat q_n$ 为样本成功比例。由分位数公式求 $W_p(\hat\mu_n,\mu)^p$，再用 Chebyshev 给 $\mathbb P(W_p(\hat\mu_n,\mu)>\varepsilon)$ 的显式上界，并说明此处的一致性如何也从强大数定律看出。

</div>
