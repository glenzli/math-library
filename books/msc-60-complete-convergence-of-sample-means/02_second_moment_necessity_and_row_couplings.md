# 第二章　从偏差次数反推二阶矩

一条观测序列里突然跳出一个绝对值大于 $2t$ 的读数，跳跃前后至少有一个部分和的绝对值超过 $t$。困难在于样本均值只报告末端，后面的读数可能把这一次跳跃抵消。若每个读数的分布关于零对称，等到第一次越线以后，剩余读数之和至少有一半的机会与越线方向同号。这个简单的对称性让末端偏差概率反过来约束单项尾部。

## 2.1　第一次越线与末端的关系

设 $D_1,\ldots,D_n$ 是相互独立的实随机变量，每个 $D_j$ 与 $-D_j$ 同分布。令 $T_0=0$，$T_k=\sum_{j=1}^k D_j$，$M_n=\max_{0\le k\le n}|T_k|$。对任意 $t>0$，

$$
\mathbb P(M_n>t)\le 2\mathbb P(|T_n|>t).
$$

**证明（Lévy 最大值不等式）。** 令 $A_k=\{|T_k|>t,\ |T_j|\le t\text{ 对所有 }0\le j<k\}$，$k=1,\ldots,n$。这些事件两两不交，其并集为 $\{M_n>t\}$。未来和 $R_k=T_n-T_k$ 独立于前 $k$ 项，且因各项独立、对称，$R_k$ 与 $-R_k$ 同分布。因而 $\mathbb P(R_k\ge0)\ge1/2$、$\mathbb P(R_k\le0)\ge1/2$，在 $k=n$ 时两者均为 $1$。

在 $A_k\cap\{T_k>t\}$ 上再要求 $R_k\ge0$，即有 $T_n>t$。在 $A_k\cap\{T_k<-t\}$ 上再要求 $R_k\le0$，即有 $T_n<-t$。分别用独立性相乘并相加，得

$$
\mathbb P(A_k\cap\{|T_n|>t\})\ge\tfrac12\,\mathbb P(A_k).
$$

对不交的 $A_k$ 求和即得结论。$\square$

若 $|D_j|>2t$，则 $|T_j|+|T_{j-1}|\ge|D_j|>2t$。所以 $\{\max_{1\le j\le n}|D_j|>2t\}\subseteq\{M_n>t\}$，从而

$$
\mathbb P\!\left(\max_{1\le j\le n}|D_j|>2t\right)
\le 2\mathbb P(|T_n|>t).
$$

## 2.2　样本均值完全收敛的充要条件

**定理（Hsu–Robbins–Erdős）。** 设 $X_1,X_2,\ldots$ 是独立同分布的实随机变量，$c\in\mathbb R$，$\bar X_n=n^{-1}\sum_{i=1}^n X_i$。则 $\bar X_n$ 完全收敛到 $c$ 当且仅当 $\mathbb EX_1^2<\infty$ 且 $\mathbb EX_1=c$。此外，只要对某一个 $\delta>0$ 有 $\sum_n\mathbb P(|\bar X_n-c|>\delta)<\infty$，就已经能推出 $\mathbb EX_1^2<\infty$。

**证明。** 先假设给定的 $\delta$ 的概率级数收敛。在独立的乘积概率空间上取一条与原序列同分布的独立拷贝 $X'_1,X'_2,\ldots$。令 $D_i=X_i-X'_i$，$T_n=\sum_{i=1}^n D_i$。交换 $X_i$ 与 $X'_i$ 保持联合分布，因而 $D_i$ 对称，各对读数的独立性给出 $D_i$ 独立同分布。两个均值若都落在闭区间 $[c-\delta,c+\delta]$ 内，则其差的绝对值至多 $2\delta$。于是

$$
\mathbb P(|T_n|>2n\delta)\le 2\mathbb P(|\bar X_n-c|>\delta).
$$

记 $p_n=\mathbb P(|D_1|>4n\delta)$。在第 2.1 节的不等式取 $t=2n\delta$，由 $D_i$ 独立，

$$
1-(1-p_n)^n
=\mathbb P\!\left(\max_{1\le i\le n}|D_i|>4n\delta\right)
\le 2\mathbb P(|T_n|>2n\delta).
$$

因此左端的级数收敛。又有 $1-(1-p_n)^n\ge 1-\exp(-np_n)$，所以 $np_n\to0$。由 $\exp(u)\ge1+u$，有 $1-\exp(-u)\ge u/(1+u)$。当 $n$ 充分大使 $np_n\le1$，左端便至少是 $np_n/2$。这给出 $\sum_n n p_n<\infty$。将[第 1 章](01_complete_convergence_and_sufficiency.md)第 1.2 节的平方尾部估计用于 $Y=|D_1|$、$a=4\delta$，得到 $\mathbb E D_1^2<\infty$。

为把这个结论传回 $X_1$，取 $b>0$ 使 $q=\mathbb P(|X'_1|\le b)>0$。这样的 $b$ 存在，因为 $X'_1$ 几乎必然为有限实数。在 $\{|X_1|>2b,\ |X'_1|\le b\}$ 上，$|D_1|\ge |X_1|/2$。因此独立性与非负积分给出

$$
\mathbb E D_1^2\ge
\frac14\,\mathbb E\!\left[X_1^2\mathbf 1_{\{|X_1|>2b,\ |X'_1|\le b\}}\right]
=\frac q4\,\mathbb E\!\left[X_1^2\mathbf 1_{\{|X_1|>2b\}}\right].
$$

$|X_1|\le2b$ 的部分有有限二阶矩，由此 $\mathbb E X_1^2<\infty$。

若原假设是到 $c$ 的完全收敛，第 1 章的充分性又给出到 $\mu=\mathbb EX_1$ 的完全收敛。两种收敛都推出相应的超差概率趋于零。若 $c\ne\mu$，以 $\eta=|c-\mu|/3$ 为半径的两个闭区间不交，每一个 $\bar X_n$ 至少离开其中一个区间，两种超差概率之和因而至少为 $1$，矛盾。所以 $c=\mu$。反过来，若 $\mathbb E X_1^2<\infty$ 且 $\mathbb E X_1=c$，直接使用第 1 章的充分性。$\square$

## 2.3　嵌套样本收敛时，独立重抽仍可能反复越线

给定一个实数分布，设每一行 $X_{n,1},\ldots,X_{n,n}$ 内是按该分布抽取的独立样本。不同的行可以分享读数，例如 $X_{n,i}=X_i$，也可以整行重新独立抽样。令 $Z_n=n^{-1}\sum_{i=1}^n X_{n,i}$。每条误差线的 $\mathbb P(|Z_n-c|>\varepsilon)$ 只由一行的联合分布决定，因而上一节的完全收敛定理适用于这两种安排。

若各行相互独立，$Z_n\to c$ 几乎必然也等价于完全收敛。充分性已经由第 1 章的并集上界证明。若某一 $\varepsilon>0$ 的越线概率级数发散，独立性给出

$$
\mathbb P(\forall n\in\{m,\ldots,M\},\ |Z_n-c|\le\varepsilon)
\le \exp\!\left(-\sum_{n=m}^M\mathbb P(|Z_n-c|>\varepsilon)\right).
$$

令 $M\to\infty$，每个 $m$ 之后永不越线的概率都是零。再对 $m$ 取可数并集，得到几乎必然无穷多次越线。独立重抽时，几乎必然收敛到指定常数的精确条件因此是有限二阶矩和正确的中心。

这里有一组能手算的两种安排。令 $Z_3=\sum_{m\ge1}m^{-3}$，单个观测 $X$ 取 $\pm m$，各以概率 $1/(2 Z_3m^3)$，$m=1,2,\ldots$。则 $\mathbb E|X|<\infty$、$\mathbb EX=0$、$\mathbb E X^2=\infty$。对一条独立同分布、随 $n$ 延长的样本序列，使用可积独立同分布强大数律，得出 $\bar X_n\to0$ 几乎必然。本例在此调用该定理，完整的陈述和证明见 [《概率论与数理统计》第 46 章](https://github.com/glenzli/math-library/blob/e69a9ade6e2e063fe84e0c6da1f3728bf6aed549/books/probability-and-statistics/46_integrable_iid_strong_law_by_truncation_and_maximal_control.md)。

即便如此，一道固定的误差线已经有发散的越线概率级数。记 $p_n=\mathbb P(|X|>2n)$。因 $\sum_{m>2n}m^{-3}\ge\int_{2n+1}^\infty t^{-3}\,dt$，对 $n\ge1$ 有 $p_n\ge1/(18Z_3 n^2)$。在对称的原始读数上直接使用第 2.1 节的最大值估计，得到

$$
\begin{aligned}
\mathbb P(|\bar X_n|>1)
&\ge \tfrac12\bigl[1-(1-p_n)^n\bigr]\\
&\ge \tfrac12\left[1-\exp\!\left(-\frac{1}{18 Z_3 n}\right)\right]
\ge \frac{1}{72Z_3 n}.
\end{aligned}
$$

最后一步使用 $1-\exp(-u)\ge u/2$ 对 $0\le u\le1$ 成立。于是嵌套样本几乎必然只有限次越过 $1$，但越线次数的期望为无穷。在独立重抽的安排下，越过同一道线的次数几乎必然为无穷。

## 习题

<div data-mb-exercise="complete-ch02-ex01">

**习题 2.1（常数 $2$ 从何而来）**　令 $D_1,D_2$ 独立，各以一半概率取 $1$ 与 $-1$。计算 $t=1/2$ 和 $t=1$ 时 $\mathbb P(M_2>t)$ 与 $\mathbb P(|T_2|>t)$。据此判断第 2.1 节不等式中的普遍常数 $2$ 能否减小。

</div>

<div data-mb-exercise="complete-ch02-ex02">

**习题 2.2（独立拷贝的差）**　令 $\mathbb P(X=0)=3/4$、$\mathbb P(X=4)=1/4$，令 $X'$ 是独立拷贝。列出 $D=X-X'$ 的分布并求 $\mathbb E D^2$。取四个独立的 $D$ 的拷贝，求最大绝对值超过 $3$ 的概率。若改用原来的 $X'=X$，指出上述计算的哪一处发生改变。

</div>

<div data-mb-exercise="complete-ch02-ex03">

**习题 2.3（幂律尾部的三个区间）**　设 $\mathbb P(R>t)=t^{-p}$ 对 $t\ge1$ 成立，$R\ge1$，$p>0$。令 $X=UR$，$U$ 独立于 $R$ 且以相同概率取 $\pm1$。设 $\bar X_n$ 为一条按 $X$ 分布采样的独立同分布序列的平均。求使 $\bar X_n$ 完全收敛到零的 $p$ 的范围。对其余 $p$，从最大值估计给出 $\mathbb P(|\bar X_n|>1)$ 的具体下界，并分别判断 $p\le1$ 时是否依概率趋于零、$1<p\le2$ 时是否几乎必然趋于零。

</div>

<div data-mb-exercise="complete-ch02-ex04">

**习题 2.4（一条误差线与正确中心）**　令 $X_i$ 独立且以相同概率取 $\pm1$，选中心 $c=1/2$。证明在 $\delta=3/4$ 时越线概率可和，在 $\delta=1/4$ 时越线概率趋于 $1$。为什么这与第 2.2 节定理相容？

</div>

<div data-mb-exercise="complete-ch02-ex05">

**习题 2.5（只需两两独立的反向判断）**　设 $A_n$ 是两两独立的事件，且 $\sum_n\mathbb P(A_n)=\infty$。对固定 $m$ 和 $N\ge m$，考虑 $K_{m,N}=\sum_{n=m}^N\mathbf 1_{A_n}$。用方差证明 $\mathbb P(K_{m,N}=0)\to0$，由此得到 $A_n$ 几乎必然发生无穷多次。将结果应用到第 2.3 节的离散重尾分布，但只假设各行的 $\sigma$-代数两两独立。

</div>
