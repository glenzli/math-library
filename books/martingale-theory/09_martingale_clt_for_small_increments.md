# 第九章　每步都小，条件方差累积成正态

逐轮抛硬币时，未来的硬币可以和过去完全独立；实际实验却往往根据已得到的记录来改变下一次的测量规则。只要每一步的误差在当时仍然中心化，和就构成鞅。困难在于，不能再把每一项的特征函数当成独立因子相乘。本章把二阶项放进一个逐轮更新的补偿指数，检验误差是否真的比方差累积更小。这样能看清两个条件各管什么：单次扰动必须轻，而可预测方差的总和决定最后的正态宽度。

## 9.1 每一行都是一场新实验

对每个 $n$ 给定一个有限长度 $m_n$ 的鞅差列 $d_{n,1},\ldots,d_{n,m_n}$，过滤族为 $\mathcal F_{n,0}\subseteq\cdots\subseteq\mathcal F_{n,m_n}$。假设 $d_{n,k}$ 对 $\mathcal F_{n,k}$ 可测且
$$
\mathbb E[d_{n,k}\mid\mathcal F_{n,k-1}]=0,\qquad
|d_{n,k}|\le b_n,\qquad b_n\to0 ,
$$
其中 $b_n$ 是确定常数。定义
$$
v_{n,k}=\mathbb E[d_{n,k}^2\mid\mathcal F_{n,k-1}],\quad
V_{n,k}=\sum_{j\le k}v_{n,j},\quad S_{n,k}=\sum_{j\le k}d_{n,j},
\qquad V_n=V_{n,m_n},\quad S_n=S_{n,m_n}.
$$
$V_n$ 是[第五章](05_square_integrable_martingales.md)的可预测二次变差。在第 $k$ 步观测之前，$V_{n,k}$ 已经可知；这让下一节可以预先决定是否收下这一步，而不破坏中心化。

## 9.2 把补偿指数的误差限制在同一个方差预算

先固定预算 $C>0$，令 $I_{n,k}=\mathbf 1_{\{V_{n,k}\le C\}}$，把差值改为 $\widetilde d_{n,k}=I_{n,k}d_{n,k}$。由于 $V_{n,k}$ 不减，超过预算的那步和之后各步都不收下。$\widetilde v_{n,k}=I_{n,k}v_{n,k}$，故 $\widetilde V_{n,m_n}\le C$；而事件 $\{V_n\le C\}$ 上全程没有改变。波浪号的 $S,V$ 都按改后的差值定义。

**引理 9.1（补偿后的条件误差可求和）。** 对每个固定实数 $u$，令 $c=u^2/2$。若 $Z_n$ 对 $\mathcal F_{n,0}$ 可测且 $|Z_n|\le1$，则
$$
\left|\mathbb E\big[Z_n(e^{iu\widetilde S_{n,m_n}+c\widetilde V_{n,m_n}}-1)\big]\right|
\le K_{u,C}(b_n+b_n^2)
$$
对所有 $b_n\le1$ 成立。

**证明。** 在单步条件期望中，把 $e^{iu\widetilde d}$ 展开到二阶，其余项的绝对值不超过 $|u|^3\mathbb E[|\widetilde d|^3\mid\mathcal F_{n,k-1}]/6\le (|u|^3/6)b_n\widetilde v$。一阶项条件均值为零，所以
$$
\mathbb E[e^{iu\widetilde d}\mid\mathcal F_{n,k-1}]=1-c\widetilde v+r,\qquad
|r|\le (|u|^3/6)b_n\widetilde v .
$$
乘以已知的 $e^{c\widetilde v}$；函数 $e^{cx}(1-cx)-1$ 在 $x=0$ 的值和一阶导数均为零，而 $0\le\widetilde v\le b_n^2\le1$，所以误差绝对值至多 $K_u(b_n+b_n^2)\widetilde v$。令 $M_k=e^{iu\widetilde S_{n,k}+c\widetilde V_{n,k}}$。逐步取条件期望，$\mathbb E[Z_n(M_k-M_{k-1})]$ 的绝对值至多 $e^{cC}K_u(b_n+b_n^2)\mathbb E\widetilde v_{n,k}$。求和利用 $\sum_k\widetilde v_{n,k}\le C$ 得结论。 $\square$

这里的补偿指数不必恰好是鞅。我们只估计它离保持期望还有多少误差；预算是用来让这段误差估计在整行上不失控的。

## 9.3 确定的方差极限给普通正态

**定理 9.2（有界小跳的鞅中心极限定理）。** 在 9.1 节的条件下，若 $V_n\to\sigma^2$ 依概率，其中 $\sigma^2\ge0$ 为有限常数，则 $S_n\Rightarrow N(0,\sigma^2)$。$\sigma^2=0$ 时右侧为零点的质量。

**证明。** 取 $C>\sigma^2$。$\mathbb P(V_n>C)\to0$，所以 $S_n$ 与停下的 $\widetilde S_{n,m_n}$ 的特征函数之差趋于零，且 $\widetilde V_{n,m_n}\to\sigma^2$ 依概率。因为 $\widetilde V_{n,m_n}\le C$，$e^{c\widetilde V_{n,m_n}}$ 也在 $L^1$ 中收敛到 $e^{c\sigma^2}$。用引理 9.1 取 $Z_n=1$ 得
$$
e^{c\sigma^2}\mathbb E[e^{iu\widetilde S_{n,m_n}}]\longrightarrow 1.
$$
所以 $S_n$ 的特征函数收敛到 $e^{-u^2\sigma^2/2}$。由特征函数的连续性定理得到所求弱收敛。 $\square$

**例 9.3（根据上一笔记录改变下一步规则）。** 设 $B_{n,k}$ 取值于 $\{0,1\}$，已知过去后成功概率 $p_{n,k}$ 可为 $1/4$ 或 $3/4$，并由过去决定。取 $m_n=n$、$d_{n,k}=(B_{n,k}-p_{n,k})/\sqrt n$。每一步条件方差都是 $3/(16n)$，尽管条件分布可以变化，且 $b_n\le1/\sqrt n$。因此 $S_n\Rightarrow N(0,3/16)$。不能因为方差相同就认为条件分布相同：例如 $p_{n,k}$ 由上次成功与否决定时，鞅差的取值集合可能跟着改变。

本章使用确定的统一跳幅界；它比一般的条件 Lindeberg 假设更强。更一般的中心极限定理和过程极限可参阅 [Brown 的论文](https://doi.org/10.1214/aoms/1177693494)及 [Hall 与 Heyde 的专著](https://www.sciencedirect.com/book/monograph/9780123193506/martingale-limit-theory-and-its-application)。

## 习题

[查看本章题解](SOLUTIONS.md#第九章)

<div data-mb-exercise="ch09-ex01">

**练习 9.1。** 对独立同分布的 Bernoulli$(p)$ 变量（$0<p<1$），用本章定理推出样本比例的正态极限，写出标准化公式。

</div>

<div data-mb-exercise="ch09-ex02">

**练习 9.2。** 在长度 $n$ 的一行中，前 $\lfloor n/2\rfloor$ 个差值是独立等概率符号除以 $\sqrt n$，后面的差值是独立等概率符号乘以 $2/\sqrt n$。求极限方差。

</div>

<div data-mb-exercise="ch09-ex03">

**练习 9.3。** 在例 9.3 中，规定第一次成功概率为 $1/4$，之后在上一笔成功时用 $3/4$，否则用 $1/4$。严格说明相邻两个差值通常不独立，并确认正态极限。

</div>

<div data-mb-exercise="ch09-ex04">

**练习 9.4。** 每行第一个差值是独立等概率符号，其余差值全为零。求可预测方差和极限律，并指出定理的哪一个条件不能删去而不作替代。

</div>

<div data-mb-exercise="ch09-ex05">

**练习 9.5。** 第 $n$ 行在开局掷一次已知结果的硬币，稀有结果的概率是 $1/n$。普通结果时收下前 $n$ 个独立等概率符号，其余置零；稀有结果时收下全部 $n^3$ 个符号；每次幅度都为 $1/\sqrt n$。求 $V_n$ 的依概率极限和它的期望，检验中心极限定理还能否使用。

</div>
