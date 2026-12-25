# 第四十六章　平均值怎样沿每一条路径稳定：强大数律只需一阶矩

知道样本平均“在某个大样本量时很可能接近期望”，还不能保证同一份越来越长的数据最终一直稳定。对独立同分布、绝对一阶矩有限的变量，即使方差不存在，也能得到这种逐路径的结论。做法是先把过大的单个观测暂时切掉，再用最大不等式把整个后续尾段一起控制住，最后证明这些临时截断不会改变任何典型路径的极限。

## 46.1　可积性先让坏掉的观测只出现有限次

设 $X_1,X_2,\ldots$ 独立同分布，$\mathbb E|X_1|<\infty$。取随位置变化的截断 $Y_n=X_n\mathbf1_{\{|X_n|\le n\}}$。尾积分公式及单调性给

$$
\sum_{n\ge1}\Pr(|X_n|>n)
=\sum_{n\ge1}\Pr(|X_1|>n)
\le\int_0^\infty\Pr(|X_1|>t)\,dt=\mathbb E|X_1|.
$$

由[上一章](45_borel_cantelli_and_second_moment_recurrence.md)的第一条 Borel–Cantelli 引理，几乎处处只有有限个 $X_n$ 与 $Y_n$ 不同。这些不同值的总和沿每条这样的路径最终固定，除以 $n$ 后趋零。同时 $\mathbb EY_n\to\mathbb EX_1$，因为截断后的共同代表 $X_1\mathbf1_{\{|X_1|\le n\}}$ 被可积的 $|X_1|$ 支配。余下只需控制截断数据围绕其非恒定均值的波动。

## 46.2　不必给所有截断方差求一个统一上界

把截断误差按序号除一遍，并先使用二阶矩代替方差。用非负项换序，

$$
\sum_{n\ge1}\frac{\operatorname{Var}(Y_n)}{n^2}
\le\mathbb E\left[X_1^2\sum_{n\ge\max(1,\lceil|X_1|\rceil)}\frac1{n^2}\right].
$$

对 $|X_1|\le1$，方括号里可用 $C|X_1|$ 支配。对 $|X_1|>1$，内和至多 $2/\lceil|X_1|\rceil$，乘 $X_1^2$ 后仍至多 $2|X_1|$。所以右侧有限。真正可求和的是这些增长中的方差除以序号平方，不是说截断变量现在都有同一个有限的二阶矩界。

## 46.3　最大不等式把一整段波动变成一个二阶概率界

用到一个有限段事实：若独立中心变量 $U_j$ 具有有限方差，则对部分和 $S_k=\sum_{j=1}^kU_j$、$x>0$，

$$
\Pr\!\left(\max_{1\le k\le N}|S_k|\ge x\right)
\le \frac{\sum_{j=1}^N\operatorname{Var}(U_j)}{x^2}.
$$

证明是在首次越过 $x$ 的不同步数 $k$ 上分事件。给定到 $k$ 的信息，后续增量仍独立、均值零，故在该事件上取期望时，$S_N^2$ 的交叉项为零，而其中的 $S_k^2$ 已至少为 $x^2$。对所有首次步数求和，并用 $\mathbb E S_N^2=\sum_j\operatorname{Var}(U_j)$，得结论。这比逐个时刻套切比雪夫再求并集紧得多。

现在令 $U_n=(Y_n-\mathbb EY_n)/n$，它们独立中心且方差和有限。挑递增序号 $m_j$ 使从 $m_j$ 开始的方差尾和至多 $2^{-3j}$。将最大不等式施于从 $m_j$ 起的有限段，随后令末端趋无穷，得从 $m_j$ 开始的任一部分和超过 $2^{-j}$ 的概率至多 $2^{-j}$。再次由 Borel–Cantelli，几乎处处从充分大的 $j$ 起整个这样的尾段都被压住。任意两个更晚的普通部分和之差至多是两条尾段和的和，故 $\sum_n U_n$ 几乎处处收敛。

## 46.4　从带权级数退回原来的平均，并检查可积性不可删

若 $s_n=\sum_{j\le n}z_j/j$ 收敛，分部求和给

$$
\frac1n\sum_{j=1}^n z_j=s_n-\frac1n\sum_{j=1}^{n-1}s_j\longrightarrow0.
$$

这称为 Kronecker 引理在权重 $n$ 时的形式。用 $z_j=Y_j-\mathbb EY_j$，再加回截断差与均值，由 Cesàro 平均，得到强大数律

$$
\frac1n\sum_{j=1}^n X_j\longrightarrow\mathbb EX_1\qquad\text{几乎处处}.
$$

可积性还给出精确边界。若相同独立模型里 $\mathbb E|X_1|=\infty$，尾积分的另一侧比较说明 $\sum_{n\ge1}\Pr(|X_1|>n)=\infty$，独立事件 $\{|X_n|>n\}$ 因第二引理几乎必然无穷多次发生。另一方面，任何路径上若原平均有有限极限，则 $X_n/n$ 是相邻两个平均的适当差，必趋零。矛盾说明无绝对一阶矩时，平均具有有限路径极限的概率为零，而不只是不能证明它等于某个期望。

## 习题

<div data-mb-exercise="ch46-ex01">

对有限个独立中心变量，详细写出第 46.3 节最大不等式中首次越过 $x$ 的事件 $E_k$，并证明 $\mathbb E[S_k(S_N-S_k)\mathbf1_{E_k}]=0$。

</div>

<div data-mb-exercise="ch46-ex02">

设独立同分布的非负变量满足 $\Pr(X>x)=x^{-\alpha}$（$x\ge1$），其中 $1<\alpha<2$。求均值、说明二阶矩不存在，并说明样本平均是否有几乎处处极限。

</div>

<div data-mb-exercise="ch46-ex03">

若 iid 的 $X_n\ge0$ 而 $\mathbb EX_1=\infty$，用固定水平截断 $X_n\wedge M$ 的强大数律证明原平均几乎处处趋向正无穷，而不只是没有有限极限。

</div>

<div data-mb-exercise="ch46-ex04">

令 $r=|x|$，证明
$x^2\sum_{n\ge\max(1,\lceil r\rceil)}n^{-2}\le 2r$。
用这一点复核第 46.2 节的比较是否需要 $\mathbb EX_1^2<\infty$。

</div>

<div data-mb-exercise="ch46-ex05">

一般地，若 $a_n>0$ 单调不减且趋无穷，$\sum_n z_n/a_n$ 收敛，证明 $a_n^{-1}\sum_{j\le n}z_j\to0$。分部求和以后，应如何处理新出现的不等权平均？

</div>
