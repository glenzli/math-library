# 第二十四章　同样按幂次长，最后为什么还带着一个随机倍数

上一章的平均数告诉我们，记录加长后，类别数大致随着样本量的某个幂次增长。可若两份记录经历了不同的早期分组，它们后面开新类别的机会也不同；仅知道平均曲线，不能判断两份记录会不会越长越像。本章沿用相同的预测规则，找出一个除去共同增长后的鞅。它的波动可以被控制，极限却不会变成常数。更细的一步是排除“这份记录的归一化类别数最后跌到零”的可能；这要改看一个倒数，并追踪这个倒数在每次开新类别时怎样收缩。

## 24.1　哪一种归一化确实是鞅

固定 $0<\alpha<1,\ \theta>0$，沿用[第二十三章](23_discounted_partitions_and_expected_occupancies.md)的分区。记 $\mathcal F_n=\sigma(\Pi_0,\ldots,\Pi_n)$、
$$
A_n=K_n+\frac{\theta}{\alpha},\qquad
c_n=\frac{(\theta+\alpha)^{\overline n}}{(\theta)^{\overline n}},\qquad M_n=A_n/c_n .
$$
令 $B_{n+1}$ 为下一条记录独开新块的指示，$q_n=\mathbb E(B_{n+1}\mid\mathcal F_n)=\alpha A_n/(\theta+n)$。注意 $q_0=1$，第一步本来就不随机。

**定理 24.1（归一化的几乎必然极限）。** $M_n$ 是非负、$L^2$ 有界的鞅。存在有限且不为常数的随机变量 $S$，使
$$
 K_n/n^\alpha \longrightarrow S
 \quad\text{几乎必然且在 }L^2\text{ 中}.
\tag{24.1}
$$
这一极限的严格正性在下一节证明。

**证明。** $A_{n+1}=A_n+B_{n+1}$ 且 $c_{n+1}=(1+\alpha/(\theta+n))c_n$，所以
$$
M_{n+1}-M_n=\frac{B_{n+1}-q_n}{c_{n+1}} .
\tag{24.2}
$$
条件均值为零，条件方差为 $q_n(1-q_n)/c_{n+1}^2$。从 $\mathbb E A_n=(\theta/\alpha)c_n$ 得对充分大的 $n$，
$$
\mathbb E(M_{n+1}-M_n)^2
\le\frac{\theta\,c_n}{(\theta+n)c_{n+1}^2}
=O(n^{-1-\alpha}).
$$
其中用了 (23.3) 里的 $c_n\sim C n^\alpha,\ C=\Gamma(\theta)/\Gamma(\theta+\alpha)>0$。方差可求和，各鞅差正交，故 $M_n$ 在 $L^2$ 中 Cauchy，由鞅收敛定理还几乎必然收敛到 $M_\infty$。于是 $S=C M_\infty$，因为 $K_n/n^\alpha=(c_n/n^\alpha)M_n-\theta/(\alpha n^\alpha)$。第二次记录中 $0<q_1=(\theta+\alpha)/(\theta+1)<1$，所以这一步鞅差的方差严格为正；对独立与否不作要求，差分正交性已保证它不会被后来的方差抵消。故极限方差为正，$S$ 不是常数。

## 24.2　倒过来看：为什么极限不会是零

**命题 24.2（正性与一个逆矩）。** (24.1) 中的 $S>0$ 几乎必然，且
$$
\mathbb E(S^{-1})=\frac{\alpha\Gamma(\theta)}{\Gamma(\theta+1-\alpha)} .
\tag{24.3}
$$

**证明。** 对 $n\ge1$ 有 $A_n\ge A_1=1+\theta/\alpha>1$。函数 $f(a)=1/(a-1)$ 满足 $f(a+1)/f(a)=1-1/a$，所以
$$
\mathbb E[f(A_{n+1})\mid\mathcal F_n]
=\left(1-\frac{\alpha}{\theta+n}\right) f(A_n).
$$
从 $f(A_1)=\alpha/\theta$ 递推，
$$
 \mathbb E\frac1{A_n-1}
 =\frac{\alpha}{\theta}\,
 \frac{(\theta+1-\alpha)^{\overline{n-1}}}{(\theta+1)^{\overline{n-1}}}
 \sim \frac{\alpha\Gamma(\theta)}{\Gamma(\theta+1-\alpha)} n^{-\alpha}.
\tag{24.4}
$$
若 $S=0$，则 $n^\alpha/(A_n-1)\to+\infty$；由 (24.4) 与 Fatou 引理，这个事件的概率只能为零。到这里已得到正性和 (24.3) 的上界。

要把上界改成等式，取 $1<r<A_1$，令 $f_r(a)=\Gamma(a-r)/\Gamma(a)$。它满足 $f_r(a+1)/f_r(a)=1-r/a$，所以 $\mathbb E[f_r(A_{n+1})\mid\mathcal F_n]=(1-\alpha r/(\theta+n))f_r(A_n)$。因 $n\ge1$，所取 $r$ 保证乘子为正。用有限乘积和 Gamma 比值即得 $\mathbb E f_r(A_n)=O(n^{-\alpha r})$。又在 $a\ge A_1$ 上，$(a-1)^{-r}\le C_r f_r(a)$：两者之比连续且正，随 $a\to\infty$ 趋于一。因此 $\sup_n\mathbb E[n^\alpha/(A_n-1)]^r<\infty$。这给统一可积；结合由正性得到的几乎必然收敛 $n^\alpha/(A_n-1)\to S^{-1}$ 和 (24.4)，得到 (24.3)。

## 24.3　同一个递推还能读出正整数矩

**推论 24.3（正整数矩）。** 对整数 $r\ge1$，
$$
\mathbb E S^r
=\left(\frac{\theta}{\alpha}\right)^{\overline r}
 \frac{\Gamma(\theta)}{\Gamma(\theta+\alpha r)} .
\tag{24.5}
$$

**证明。** 写 $g_r(a)=a^{\overline r}$。因 $g_r(a+1)/g_r(a)=1+r/a$，使用同一 Bernoulli 更新，
$$
\mathbb E g_r(A_n)
=\left(\frac{\theta}{\alpha}\right)^{\overline r}
  \frac{(\theta+\alpha r)^{\overline n}}{(\theta)^{\overline n}}.
$$
这一式在 $r+1$ 也成立，而 $A_n^{r+1}\le g_{r+1}(A_n)$，故 $(A_n/n^\alpha)^r$ 统一可积。用 (24.1) 即得其期望趋于 $\mathbb E S^r$。另一方面，$g_r(a)-a^r$ 是次数不超过 $r-1$ 的多项式，因此其期望除以 $n^{\alpha r}$ 趋于零（用上述对应低阶矩上界；$r=1$ 时差本来是零）。Gamma 比值给出 (24.5)。

**例 24.4（平均曲线不是每份记录的曲线）。** $\theta=1,\alpha=1/2$ 时，(24.5) 给 $\mathbb E S=4/\sqrt\pi$、$\mathbb E S^2=6$。因此 $\operatorname{Var}S=6-16/\pi>0$。即使记录无限拉长，$K_n/\mathbb E K_n$ 也趋于 $S/\mathbb ES$，而不是一。这个正随机倍数称为分区的 **$\alpha$-多样性**；更一般的参数条件与分布表示见 [Pitman 的分区讲义](https://www.stat.berkeley.edu/~aldous/206-Exch/Papers/pitman_CSP.pdf)。这里没有把 $\alpha=0$ 代进这个幂次结果；零折扣的对数情形由[第二十章](20_polya_prediction_and_exchangeable_partitions.md)单独处理。

## 习题

[查看本章题解](SOLUTIONS.md#第二十四章)

<div data-mb-exercise="ch24-ex01">

**练习 24.1。** 令 $\theta=2,\alpha=1/2$。计算 $q_1,c_2$ 以及第二次记录带来的一项 $\mathbb E(M_2-M_1)^2$。为什么这就足以排除一个确定的极限？

</div>

<div data-mb-exercise="ch24-ex02">

**练习 24.2。** 在 (24.4) 中显式写出 Gamma 比值，求 $n^\alpha\mathbb E[1/(A_n-1)]$ 的极限。若只证明了 (24.1) 的几乎必然收敛，还缺什么才能把这个极限认成 $\mathbb E(1/S)$？

</div>

<div data-mb-exercise="ch24-ex03">

**练习 24.3。** 当 $\theta=1,\alpha=1/2$ 时，用 (24.5) 写出 $S$ 的前三个正整数矩，并用 (24.3) 写出 $\mathbb E S^{-1}$。为何这些量不应直接解释为 $K_1$ 的矩？

</div>

<div data-mb-exercise="ch24-ex04">

**练习 24.4。** 用 (23.3) 和 (24.1) 推导 $K_n/\mathbb E K_n$ 的几乎必然极限。说明为什么把正态大样本的一致性直觉照搬为“比值会趋于一”是错误的。

</div>

<div data-mb-exercise="ch24-ex05">

**练习 24.5。** 用逆矩给出 $\Pr(S\le\varepsilon)$ 的简单上界。若有人说“倒数有有限期望，所以 $S$ 一定不小于某个正的常数”，这比已证结论多假设了什么？

</div>
