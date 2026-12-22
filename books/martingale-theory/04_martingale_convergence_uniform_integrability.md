# 第四章　路径已经收敛，为什么均值还会跑掉

连续掷硬币，第一次反面一出，账上的余额就变成零；只要一直是正面，余额每轮翻倍。对一枚公平硬币，下一轮的条件期望等于现有余额。可是从一元起步，几乎每个人最后都会清零，每一轮的平均余额却还是一元。上一章用上穿次数来判断路径会不会稳定；要解释这本账，还得分清路径的极限与极限的均值。

## 4.1 只约束平均正部也能阻止无穷折返

设 $(\Omega,\mathcal F,\mathbb P)$ 是概率空间，$(\mathcal F_n)_{n\ge0}$ 是递增的信息流。实值过程 $(X_n)_{n\ge0}$ 对它适应且逐项可积。若每个 $n\ge0$ 都有 $\mathbb E[X_{n+1}\mid\mathcal F_n]\ge X_n$ 几乎必然，就称它为次鞅，各步都几乎必然取等号时称为鞅。这里没有要求每一时刻共享同一个确定的取值上界。

**定理 4.1（次鞅的几乎必然收敛）。** 若上述次鞅满足
$$
C=\sup_{n\ge0}\mathbb E X_n^+<\infty,\qquad X_n^+=\max(X_n,0),
$$
则存在可积实值变量 $X_\infty$，使 $X_n\to X_\infty$ 几乎必然。

**证明。** 对任意有理数 $a<b$，由[第三章](03_martingale_upcrossing_finite.md)命题 3.8，截至时刻 $N$ 的上穿次数满足
$$
(b-a)\mathbb E U_N(a,b)
 \le \mathbb E[(X_N-a)^+]-\mathbb E[(X_0-a)^+]\le C+|a|.
$$
$U_N$ 随 $N$ 不减，由单调收敛，$U_\infty(a,b)$ 的期望有限，所以几乎必然不取无穷。同时检查全部可数个有理区间，得到一个满概率事件。若一条这样的路径在扩展实数中的下、上极限不相等，甚至其中一个是无穷，仍能在二者之间插入两个不同的有理数 $a,b$。其路径会在任意晚的时刻之后再次低于 $a$、再次高于 $b$，交替选择就得到无穷上穿，矛盾。故上下极限相等。

还要排除共同极限是无穷。因为 $\mathbb E X_n\ge\mathbb E X_0$，有 $\mathbb E|X_n|=2\mathbb E X_n^+-\mathbb E X_n\le2C-\mathbb E X_0$。对 $|X_n|$ 用 Fatou 引理，极限绝对值的期望有限，所以极限既不取正无穷也不取负无穷（忽略零概率事件）。在剩余零概率事件上赋值零，就得到可积的 $X_\infty$。

尤其是，任何非负鞅都有有限的几乎必然极限，因为 $\mathbb E X_n^+=\mathbb E X_n=\mathbb E X_0$。这条结论不对 $\mathbb E X_\infty$ 给出等号。由 Fatou，若 $X_n$ 非负，只能先得 $\mathbb E X_\infty\le\mathbb E X_0$。

**例题 4.2（在越来越少的账本上集中）。** 令 $A_n$ 表示前 $n$ 次公平、独立的掷币均为正面，令 $X_n=2^n\mathbf1_{A_n}$、$A_0=\Omega$，信息为截至第 $n$ 次的全部结果。给定 $A_n$，下一次有一半概率翻倍、一半概率清零；在补事件上余额一直为零。因此这是非负鞅，每一步 $\mathbb E X_n=1$。由于 $\mathbb P(\bigcap_n A_n)=\lim_n2^{-n}=0$，有 $X_\infty=0$ 几乎必然。眼下仍然存活的少数账本，每一份都足够大，合计贡献了全部均值；不能把取极限和取期望交换。

## 4.2 不能从每个有限截面各丢一点尾部

对一列可积变量，「每个变量自己的尾部很小」不够。例题 4.2 中，不论把阈值 $K$ 取多大，选足够晚的 $n$，所有非零余额都超过它，而这些大值的期望贡献始终为一。

**定义 4.3（一致可积）。** 一族实值可积变量 $(Y_i)_{i\in I}$ 称为一致可积，如果
$$
\lim_{K\to\infty}\sup_{i\in I}\mathbb E\!\left[|Y_i|\mathbf1_{\{|Y_i|>K\}}\right]=0.
$$
特别地，若一致可积，取一个足够大的 $K$ 使上确界不超过 $1$，把期望分在阈值两侧，得 $\sup_i\mathbb E|Y_i|\le K+1$。反方向被例题 4.2 排除。

**命题 4.4（收敛的路径与大值尾巴）。** 设 $(Y_n)$ 为实值可积变量，$Y_n\to Y$ 几乎必然且 $Y$ 几乎必然有限。则 $(Y_n)$ 一致可积当且仅当 $Y$ 可积且 $\mathbb E|Y_n-Y|\to0$。

**证明。** 若一致可积，前面的估计给出统一的 $L^1$ 界，Fatou 引理使 $Y$ 可积。令 $C_K(y)=\max(-K,\min(y,K))$。因 $C_K$ 连续且有界，$\mathbb E|C_K(Y_n)-C_K(Y)|\to0$ 对每个固定 $K$ 成立；而
$$
\begin{aligned}
\mathbb E|Y_n-Y|
 &\le \mathbb E|C_K(Y_n)-C_K(Y)|\\
 &\quad+\mathbb E[|Y_n|\mathbf1_{\{|Y_n|>K\}}]
              +\mathbb E[|Y|\mathbf1_{\{|Y|>K\}}].
\end{aligned}
$$
先取 $n\to\infty$ 的上极限，再取 $K\to\infty$，就得到均值误差趋零。

反过来，若 $Y_n\to Y$ 在 $L^1$ 中成立，则
$$
\mathbb E[|Y_n|\mathbf1_{\{|Y_n|>K\}}]
\le 2\mathbb E|Y_n-Y|+\mathbb E[|Y|\mathbf1_{\{|Y|>K/2\}}].
\tag{4.1}
$$
确实，在 $|Y_n|>K, |Y|\le K/2$ 上有 $|Y_n|\le2|Y_n-Y|$；在 $|Y|>K/2$ 上用 $|Y_n|\le|Y_n-Y|+|Y|$。给定误差目标，先选定 $n_0$ 使所有 $n\ge n_0$ 的 $L^1$ 误差足够小，再令 $K$ 大到足以控制 $Y$ 的尾部。剩下的 $n<n_0$ 只有有限多个，各自可积，再加大 $K$ 即可同时控制，得到一致可积。

对于非负鞅，这个条件还可以只查最终均值。若 $X_n\to X_\infty$ 几乎必然，且 $\mathbb E X_\infty=\mathbb E X_0$，由
$$
\mathbb E|X_n-X_\infty|
=\mathbb E X_n+\mathbb E X_\infty-2\mathbb E\min(X_n,X_\infty)
$$
及 $0\le\min(X_n,X_\infty)\le X_\infty$，支配收敛给出 $L^1$ 收敛。反过来 $L^1$ 收敛保留均值。配合定理 4.1 和命题 4.4，这就把「均值没有流失」与一致可积联系起来。

## 4.3 哪些鞅真的是同一笔终值的逐步估计

有时一开始就知道一项最终付款的随机变量 $Y$，只是还没看到全部记录。在时刻 $n$ 的估计自然写作 $\mathbb E[Y\mid\mathcal F_n]$。如果反过来只看到一列鞅，是否总能说它在估计某个可积终值？例题 4.2 已经暗示，答案要看极限能否把大值的贡献留住。

**定理 4.5（终值表示）。** 对与本章信息流相容的实值可积鞅 $(X_n)$，下列三件事等价：
1. $(X_n)$ 一致可积。
2. 存在可积实值变量 $X_\infty$，使 $X_n\to X_\infty$ 几乎必然且在 $L^1$ 中收敛。
3. 存在可积的 $\mathcal F$-可测实值变量 $Y$，使每个 $n$ 都有 $X_n=\mathbb E[Y\mid\mathcal F_n]$ 几乎必然。

若条件成立，可以在第 3 条中取 $Y=X_\infty$。

**证明。** 由第 1 条得 $\sup_n\mathbb E|X_n|<\infty$，依次用定理 4.1 和命题 4.4，得到第 2 条。由第 2 条出发，任取固定 $n$ 和 $A\in\mathcal F_n$。对 $m\ge n$ 重复使用条件期望的塔式法则，得 $\mathbb E[X_m\mathbf1_A]=\mathbb E[X_n\mathbf1_A]$。令 $m\to\infty$，$L^1$ 收敛保证左边趋于 $\mathbb E[X_\infty\mathbf1_A]$，故 $X_n$ 是 $\mathbb E[X_\infty\mid\mathcal F_n]$ 的一个版本，得到第 3 条。

最后由第 3 条证明第 1 条。记 $A_{n,K}=\{|X_n|>K\}\in\mathcal F_n$。由条件期望的保序性，有 $|X_n|\le\mathbb E[|Y|\mid\mathcal F_n]$，故
$$
\mathbb E[|X_n|\mathbf1_{A_{n,K}}]
 \le \mathbb E[|Y|\mathbf1_{A_{n,K}}]
 \le \mathbb E[|Y|\mathbf1_{\{|Y|>R\}}]+R\frac{\mathbb E|Y|}K
 \qquad(R,K>0).
$$
最后一步用 $\mathbb P(A_{n,K})\le\mathbb E|X_n|/K\le\mathbb E|Y|/K$。由 $Y$ 可积，先取 $R$ 使第一项任意小，再让 $K\to\infty$；右边的选择与 $n$ 无关，所以 $(X_n)$ 一致可积。

这里的终值表示实际需要的是所有时刻的同一项 $Y$。若只能为每个截止时刻找到一个不同的终值，例如 $X_n=\mathbb E[X_m\mid\mathcal F_n]$ 对每个固定 $m\ge n$ 成立，不能从中断定取 $m\to\infty$ 后仍有终值表示。

## 习题

[查看本章题解](SOLUTIONS.md#第四章)

<div data-mb-exercise="ch04-ex01">

**练习 4.1**　设某个 $p>1$ 满足 $\sup_n\mathbb E|X_n|^p<\infty$，其中 $(X_n)$ 为鞅。证明它一致可积。应用于 $X_n=\sum_{j=1}^n \epsilon_j/j$，其中相互独立的 $\epsilon_j$ 以相等概率取 $-1,1$，信息为已经揭晓的符号，初值取零。

</div>

<div data-mb-exercise="ch04-ex02">

**练习 4.2**　每轮独立，令第 $j$ 轮成功概率为 $1-(j+1)^{-2}$（$j\ge1$），$A_n$ 表示前 $n$ 轮全部成功。令 $X_n=\mathbf1_{A_n}/\mathbb P(A_n)$，初值为一。求 $X_\infty$ 的分布，判断是否有 $L^1$ 收敛，并与例题 4.2 对比。

</div>

<div data-mb-exercise="ch04-ex03">

**练习 4.3**　设 $(X_n)$ 是非负超鞅，即适应、可积，且 $\mathbb E[X_{n+1}\mid\mathcal F_n]\le X_n$。证明它几乎必然收敛到某个可积非负变量，且 $\mathbb E X_\infty\le\mathbb E X_0$。给一个在 $L^1$ 中收敛但不保留均值的例子。

</div>

<div data-mb-exercise="ch04-ex04">

**练习 4.4**　设 $(X_n)$ 是一致可积鞅，$\tau$ 是相对于该信息流的几乎必然有限停时。应用终值表示，证明 $X_{\tau\wedge n}\to X_\tau$ 在 $L^1$ 中成立，因而 $\mathbb E X_\tau=\mathbb E X_0$。不要假定 $\mathbb E\tau$ 有限。

</div>

<div data-mb-exercise="ch04-ex05">

**练习 4.5**　令 $A,B$ 为独立的公平伯努利变量，$\mathcal F_0$ 为平凡信息，而每个 $n\ge1$ 都取 $\mathcal F_n=\sigma(A)$。令 $Y=2A+B$、$X_n=\mathbb E[Y\mid\mathcal F_n]$。求 $X_0,X_\infty$，说明「可以由终值 $Y$ 表示」为何不保证最后看到了 $Y$ 本身。

</div>
