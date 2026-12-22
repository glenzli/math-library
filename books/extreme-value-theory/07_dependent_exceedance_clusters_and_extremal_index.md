# 第七章　越界会成簇：极值指数能告诉我们什么

连续几次观测同时偏高，可能是同一次高值被多次记录。把这些观测当成独立样本，会把高值来过多少次与它停留了多久混为一谈。本章计算两种平稳模型：一场高值会在滑动窗口里停留固定步数，也会在随机更新前停留随机步数。两种模型可以有相同的块最大值极限，却有不同的越界次数。

## 7.1 同一个边际尾概率，不决定整块是否越界

设 $(X_t)$ 是平稳序列，边际分布函数为 $F$，取门槛 $u_n$ 满足
$$
p_n=1-F(u_n),\qquad n p_n\longrightarrow\tau,\quad 0<\tau<\infty.
\tag{7.1}
$$
记 $M_n=\max_{1\le t\le n}X_t$、$C_n=\sum_{t=1}^n\mathbf1_{\{X_t>u_n\}}$。无论有无依赖，都有 $\mathbb E C_n=n p_n$。但在独立情形才可直接写成
$\mathbb P(M_n\le u_n)=(1-p_n)^n\to e^{-\tau}$。

若存在同一常数 $\theta\in[0,1]$，对每个可由门槛实现的 $\tau>0$ 和每列满足式（7.1）的门槛都有
$$
\mathbb P(M_n\le u_n)\longrightarrow e^{-\theta\tau},
\tag{7.2}
$$
便把 $\theta$ 称为**极值指数**。至少需要一组满足式（7.1）的门槛，才能从式（7.2）识别这个指数。$\theta$ 只约束 $\mathbb P(C_n=0)$ 的极限；不能仅凭它写出 $C_n$ 的分布。下面两个模型分别计算这两件事。

## 7.2 滑动最大值：一个高创新留下固定长度的簇

给定整数 $m\ge1$，令 $(Z_t)_{t\in\mathbb Z}$ 为双边独立同分布序列，分布函数 $F_Z$。定义
$$
X_t=\max_{0\le j<m}Z_{t-j}.
$$
这是平稳序列，且 $F=F_Z^m$。记 $s_n=\mathbb P(Z_0>u_n)$。对式（7.1）的门槛，
$$
p_n=1-(1-s_n)^m,\qquad n s_n\longrightarrow\tau/m.
$$
后一式来自 $s_n\to0$ 与 $[1-(1-s_n)^m]/s_n\to m$；对充分大的 $n$，$p_n>0$，可做这一除法。

**定理 7.1（固定簇长的极限）。** 滑动最大值模型的极值指数为 $1/m$；在式（7.1）下，
$$
C_n\ \Rightarrow\ mK,\qquad K\sim\operatorname{Pois}(\tau/m).
\tag{7.3}
$$

**证明。** 在观测块内被任何窗口使用的创新索引是 $2-m,\ldots,n$，所以
$$
\mathbb P(M_n\le u_n)=(1-s_n)^{n+m-1}\longrightarrow e^{-\tau/m}.
$$
再看计数。对 $n\ge m$，索引 $1,\ldots,n-m+1$ 的每个高创新，在块内覆盖完整的 $m$ 次观测。两端其余 $2(m-1)$ 个创新若有一个越界，概率至多 $2(m-1)s_n$。若两个相距小于 $m$ 的创新同时越界，其观测窗口可能重叠；由独立性与并集界，任意一对出现这一情况的总概率至多 $(n+m-1)(m-1)s_n^2$。两个界都趋于零。

在没有上述两种事情发生时，块内计数就是 $m$ 乘以 $1,\ldots,n-m+1$ 中的高创新个数。后者是 $\operatorname{Bin}(n-m+1,s_n)$，趋于 $\operatorname{Pois}(\tau/m)$。一列变量与另一列变量不相等的概率趋于零时，两者有相同的分布极限，得式（7.3）。证毕。

## 7.3 随机更新：簇数量仍近似 Poisson，时长却在变

取 $0<q\le1$，从 $X_1\sim F$ 起步。对 $t\ge2$，以概率 $q$ 独立更新为一个新的 $F$ 样本，以概率 $1-q$ 保留旧值；每次更新的值彼此独立，也独立于更新时刻。转移规则保持 $F$ 不变，且规则没有随时刻改变，所以从 $F$ 起步得到严格平稳序列。对当前未越界的状态，下一步仍不越界的概率为 $1-qp_n$。因此
$$
\mathbb P(M_n\le u_n)=(1-p_n)(1-qp_n)^{n-1}
\longrightarrow e^{-q\tau},
\tag{7.4}
$$
极值指数为 $q$。

从观测 $1$ 开始按更新切出一个个时段。一段的第一个值称为该段的标签 $V_j$，整段长度记为 $L_j$，此长度允许延伸到观测终点之外。$(V_j)$ 是独立的 $F$ 样本，独立于整个更新序列。更新由独立 Bernoulli 试验产生，相邻成功间距（包括从观测 $1$ 等待首次更新的时长）使 $(L_j)$ 独立且有
$$
\mathbb P(L_j=\ell)=q(1-q)^{\ell-1},\qquad \ell=1,2,\ldots .
$$
例如，要得到一串给定的长度，只需让每段先有 $\ell-1$ 次不更新、然后更新，所求概率就是这些因子的乘积。即使两次更新碰巧得到同一数值，也仍用更新时刻切段。

**定理 7.2（随机簇长的极限）。** 在随机更新模型中，
$$
C_n\ \Rightarrow\ \sum_{j=1}^{K}G_j,\qquad
K\sim\operatorname{Pois}(q\tau),\quad
\mathbb P(G_j=\ell)=q(1-q)^{\ell-1},
\tag{7.5}
$$
其中 $G_j$ 独立同分布，也独立于 $K$；空和为零。

**证明。** 设 $K_n$ 为块 $1,\ldots,n$ 内已经开始的段数。它是 $1$ 加上后 $n-1$ 步的成功更新个数，故 $K_n/n\to q$ 于概率。最后一段可能截断。给定所有更新时刻，最后一段的标签仍有 $F$ 分布，因而删去这段所造成的计数变化的概率至多 $p_n$。其余完整段的越界计数是
$$
\sum_{j=1}^{K_n-1}L_j\mathbf1_{\{V_j>u_n\}}.
$$
把 $K_n-1$ 换成 $r_n=\lfloor qn\rfloor$，得到 $D_n=\sum_{j=1}^{r_n}L_j\mathbf1_{\{V_j>u_n\}}$。若两个索引相差不超过 $\varepsilon n$，它们只可能在 $r_n$ 左右一个共有至多 $2\lceil\varepsilon n\rceil+2$ 个正整数的确定区间内相异。区间内有任意一个越界标签的概率至多 $(2\lceil\varepsilon n\rceil+2)p_n$；索引相差超过 $\varepsilon n$ 的概率趋于零。先令 $n\to\infty$ 再令 $\varepsilon\downarrow0$，便有 $\mathbb P(C_n\ne D_n)\to0$。这里没有把随机段数误当成与长度独立。

在 $D_n$ 里段数已确定。越界标签数 $J_n$ 是 $\operatorname{Bin}(r_n,p_n)$，趋于 $\operatorname{Pois}(q\tau)$。给定任意一组越界标签索引，选中的长度仍独立且有上述几何分布，故给定 $J_n=k$ 时 $D_n$ 的分布就是 $k$ 个独立几何变量的和。混合分布的收敛可以先在 $k\le k_0$ 上逐项取极限，再用 $J_n$ 均值有界控制 $k>k_0$ 的尾项。结合 $\mathbb P(C_n\ne D_n)\to0$ 得式（7.5）。证毕。

## 7.4 同一极值指数，两个不同的簇

**例 7.3（同一块最大值，不同的次数）。** 取 $m=2$ 与 $q=1/2$。两模型的边际分布也能取成同一个 $F$：滑动模型用创新分布函数 $\sqrt F$，更新模型直接使用 $F$。此时两者的块内无越界概率都趋于 $e^{-\tau/2}$。但滑动模型的极限次数只取偶数，更新模型却以正概率恰好越界一次。

若 $K\sim\operatorname{Pois}(\lambda)$，记 $W=\sum_{j=1}^K G_j$，各 $G_j$ 独立同分布且和 $K$ 独立。由给定 $K$ 的均值与方差，
$$
\mathbb E W=\lambda\,\mathbb E G_1,\qquad
\operatorname{Var}(W)=\lambda\,\mathbb E G_1^2
$$
（此处二阶矩有限）。固定长度 $2$ 的极限方差是 $2\tau$；对 $q=1/2$，几何变量二阶矩为 $(2-q)/q^2=6$，于是随机更新的极限方差是 $3\tau$。这些是极限变量本身的方差；仅有分布收敛不能据此推得原计数方差收敛。

这两种模型都能解释为何单次边际概率不能照搬第五章的独立块公式。一般平稳序列并不自动有这类簇极限；要把结论推广，需另加并验证关于远距离依赖与簇的条件。可进一步读 Hsing、Hüsler、Leadbetter 的原文 [On the exceedance point process for a stationary sequence](https://doi.org/10.1007/BF00718038)。

## 习题

[查看本章题解](SOLUTIONS.md#第七章)

<div data-mb-exercise="ch07-ex01">

**练习 7.1。** 想把 $m=3$ 的滑动最大值变成 $[0,1]$ 上的均匀边际，创新分布应如何选择？取 $u_n=1-\tau/n$，求精确的 $\mathbb P(M_n\le u_n)$（$n>\tau$）、其极限以及计数 $C_n$ 的极限分布。

</div>

<div data-mb-exercise="ch07-ex02">

**练习 7.2。** 对滑动模型取固定整数 $k\ge0$，记 $s=\mathbb P(Z_0>u)>0$。求 $\mathbb P(X_t\le u,X_{t+k}\le u)$，并算 $s\downarrow0$ 时 $\mathbb P(X_{t+k}>u\mid X_t>u)$ 的极限。说清楚 $k\ge m$ 时为何无须取极限即可判定独立。

</div>

<div data-mb-exercise="ch07-ex03">

**练习 7.3。** 随机更新模型中取固定门槛 $u$，记 $p=1-F(u)>0$，令 $W=\min\{t\ge1:X_t>u\}$。算从平稳初值开始的 $\mathbb E W$，并与独立模型的 $1/p$ 比较。为何两模型在同样的 $p$ 下都满足 $\mathbb E C_n=np$？

</div>

<div data-mb-exercise="ch07-ex04">

**练习 7.4。** 令 $m\ge2$、$q=1/m$，且两个模型的边际一致。分别求 $\mathbb P(C_n=1)$ 的极限。为何这并不与二者拥有同一个块最大值极限矛盾？

</div>

<div data-mb-exercise="ch07-ex05">

**练习 7.5。** 假设边际尾部恰为 $\mathbb P(X_t>x)=x^{-\alpha}$（$x\ge1,\alpha>0$），而某一模型的极值指数已知为 $0<\theta<1$。要求块至少有一次超越的极限概率等于 $r\in(0,1)$，给出相应的 $u_n$。如果直接使用独立假设给出的门槛，实际极限概率是什么？

</div>
