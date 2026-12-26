# 第一章　给所有样本量的偏差概率求和

给定误差容许量 $\varepsilon>0$，每多收集一个观测，就可以再问一次样本均值有没有越过误差线。若越线概率的级数收敛，整条观测记录上的越线次数就是一个可积的随机变量。切比雪夫不等式对第 $n$ 次读数给出 $1/n$ 级别的上界，这个级别刚好落在调和级数的发散一侧。要越过这道界，可以把一次异常大的观测与一批普通读数的集体波动分开计数。

## 1.1　把越线次数当作随机变量

设 $(\Omega,\mathcal F,\mathbb P)$ 是概率空间，$(Z_n)_{n\ge1}$ 是其上的实随机变量，$c\in\mathbb R$。对 $\varepsilon>0$，记 $A_n(\varepsilon)=\{|Z_n-c|>\varepsilon\}$，定义越线次数 $N_\varepsilon=\sum_{n\ge1}\mathbf 1_{A_n(\varepsilon)}$，允许值 $+\infty$。称 $Z_n$ **完全收敛**到 $c$，如果对每个 $\varepsilon>0$ 都有

$$
\sum_{n\ge1}\mathbb P(A_n(\varepsilon))<\infty.
$$

单调收敛给出 $\mathbb EN_\varepsilon=\sum_{n\ge1}\mathbb P(A_n(\varepsilon))$。所以完全收敛要求每一道固定误差线的越线次数都有有限期望。对任意 $m\ge1$，并集上界给出

$$
\mathbb P\bigl(\exists n\ge m:\,|Z_n-c|>\varepsilon\bigr)
\le \sum_{n\ge m}\mathbb P(A_n(\varepsilon)).
$$

右端趋于零，故 $N_\varepsilon$ 几乎必然有限。对 $\varepsilon=1/j$、$j\ge1$ 取可数交集，得到 $Z_n\to c$ 几乎必然。这是第一 Borel–Cantelli 引理在此处的证明，允许各时刻任意相关。

取在 $(0,1)$ 上均匀的 $U$，令 $Z_n=\mathbf 1_{\{U\le1/n\}}$。一旦 $n>1/U$，就有 $Z_n=0$，所以 $Z_n\to0$ 几乎必然。但当 $\varepsilon=1/2$ 时，$\mathbb EN_{1/2}=\sum_n 1/n=\infty$。现在为每个 $n$ 换成独立的均匀变量 $U_n$。每个 $Z_n$ 的单时刻分布保持相同，而新序列在任意第 $m$ 次之后都没有越线的概率，由独立性等于

$$
\lim_{M\to\infty}\prod_{n=m}^{M}(1-1/n)=0.
$$

等式来自有限积上界 $\exp(-\sum_{n=m}^{M}1/n)$。对 $m$ 取可数并集得出新序列几乎必然越线无穷多次。对常数目标而言，完全收敛由每一项的分布决定，几乎必然收敛还取决于这些读数怎样放在同一个概率空间上。

## 1.2　一次大跳和截断四阶矩的两项账

以下两个求和估计把不同偏差机制连接到同一个二阶矩。设 $Y\ge0$ 是有限值随机变量，$a>0$。则

$$
\sum_{n\ge1}n\,\mathbb P(Y>an)\le a^{-2}\mathbb E Y^2,\qquad
\mathbb E Y^2\le 4a^2+32a^2\sum_{n\ge1}n\,\mathbb P(Y>an).
$$

**证明。** 对 $u\ge0$，记 $F(u)=\sum_{n\ge1}n\mathbf 1_{\{u>n\}}$。$u\le1$ 时此和为零。若 $u>1$，令 $m$ 为严格小于 $u$ 的最大整数，则 $F(u)=m(m+1)/2\le u^2$。当 $u\ge2$ 时，前 $\lfloor u/2\rfloor$ 项都被计入，且 $\lfloor u/2\rfloor\ge u/4$，所以 $F(u)\ge u^2/32$。于是 $u^2\le4+32 F(u)$ 对所有 $u\ge0$ 成立。对 $u=Y/a$ 取期望，逐项交换由单调收敛保证。$\square$

另一项估计逐个使用有限的截断四阶矩，允许原来的四阶矩为无穷。这个估计为

$$
\sum_{n\ge1}n^{-3}\mathbb E\!\bigl[Y^4\mathbf 1_{\{Y\le n\}}\bigr]
\le \frac32\,\mathbb E Y^2.
$$

**证明。** 固定 $u\ge0$，令 $m=\max\{1,\lceil u\rceil\}$。积分比较给出

$$
\sum_{n\ge m}n^{-3}\le m^{-3}+\int_m^\infty t^{-3}\,dt
\le \frac{3}{2m^2}.
$$

乘上 $u^4$ 后，因 $u\le m$，上界至多为 $3u^2/2$。对 $u=Y$ 用单调收敛交换期望与求和即得不等式。$\square$

第一项里，$n$ 是第 $n$ 次计算均值时可能出现异常读数的位置数。第二项里，一笔绝对值为 $u$ 的观测只有从 $n\ge u$ 起才进入截断四阶矩。它在后续项里的总权重至多为常数乘 $u^{-2}$，正好把点态的 $u^4$ 降为 $u^2$。

## 1.3　有限方差保证偏差概率可和

**定理（Hsu–Robbins 的充分性）。** 设 $X_1,X_2,\ldots$ 是独立同分布的实随机变量，$\mathbb EX_1^2<\infty$，$\mu=\mathbb EX_1$。令 $\bar X_n=n^{-1}\sum_{i=1}^n X_i$。对每个 $\varepsilon>0$，

$$
\sum_{n\ge1}\mathbb P(|\bar X_n-\mu|>\varepsilon)<\infty.
$$

**证明。** 置 $\xi_i=X_i-\mu$，$v=\mathbb E\xi_1^2$。在第 $n$ 行统一以 $n$ 截断，记 $Y_{n,i}=\xi_i\mathbf 1_{\{|\xi_i|\le n\}}$，$m_n=\mathbb E Y_{n,1}$，$W_{n,i}=Y_{n,i}-m_n$。每一行内 $W_{n,1},\ldots,W_{n,n}$ 独立同分布、均值为零。利用 $\mathbb E\xi_1=0$，有

$$
|m_n|\le \mathbb E\!\left[|\xi_1|\mathbf 1_{\{|\xi_1|>n\}}\right]\le v/n.
$$

若前 $n$ 项均未超出截断线，则 $\sum_{i=1}^n \xi_i=\sum_{i=1}^n W_{n,i}+nm_n$。取 $n$ 充分大使 $|m_n|\le\varepsilon/2$，并集上界给出

$$
\mathbb P(|\bar X_n-\mu|>\varepsilon)
\le n\mathbb P(|\xi_1|>n)
  +\mathbb P\!\left(\left|\sum_{i=1}^n W_{n,i}\right|>\frac{n\varepsilon}{2}\right).
$$

展开四次幂时，只要某个下标出现恰好一次，对应项的期望就因独立和零均值而消失。剩下一个下标出现四次，或者两个不同下标各出现两次。每对不同下标的排列数是 $6$，因此

$$
\mathbb E\!\left(\sum_{i=1}^n W_{n,i}\right)^4
=n\,\mathbb E W_{n,1}^4+3n(n-1)(\mathbb E W_{n,1}^2)^2.
$$

其中 $\mathbb E W_{n,1}^2\le\mathbb E Y_{n,1}^2\le v$。由 $|r-s|^4\le8(|r|^4+|s|^4)$ 与 Jensen 不等式，$\mathbb E W_{n,1}^4\le16\mathbb E Y_{n,1}^4$。对中心化和的四次幂使用 Markov 不等式，得到

$$
\mathbb P(|\bar X_n-\mu|>\varepsilon)
\le n\,\mathbb P(|\xi_1|>n)
+\frac{256}{\varepsilon^4 n^3}\,
  \mathbb E\!\left[\xi_1^4\mathbf 1_{\{|\xi_1|\le n\}}\right]
+\frac{48v^2}{\varepsilon^4 n^2}.
$$

前两项的级数由上一节分别控制，最后一项是收敛的平方倒数级数。排除的有限个 $n$ 只贡献有限和，定理得证。$\square$

## 1.4　原四阶矩发散的样本

令 $Z_4=\sum_{m\ge1}m^{-4}$，取 $\mathbb P(X_1=m)=\mathbb P(X_1=-m)=1/(2Z_4m^4)$，$m=1,2,\ldots$。这个对称分布有均值零、方差 $v=\sum_{m\ge1}m^{-2}/Z_4$，而 $\mathbb EX_1^4=\sum_{m\ge1}1/Z_4=\infty$。

对独立同分布的样本，取 $\varepsilon=1/2$。截断变量仍对称，因而 $m_n=0$。异常读数项满足 $n\mathbb P(|X_1|>n)\le 1/(3Z_4 n^2)$，这是对 $\sum_{m>n}m^{-4}$ 作积分比较的结果。原始四阶矩虽发散，截断后的值恰为 $n/Z_4$。直接用 $n/2$ 作中心化和的门槛，四次幂展开给出

$$
\mathbb P(|\bar X_n|>1/2)
\le \frac{1}{n^2}\left(\frac{1}{3Z_4}+\frac{16}{Z_4}+48v^2\right).
$$

这个例子把两种概率界都落实成了 $n^{-2}$。下一章反过来从越线级数恢复二阶矩，关键是让一个很大的观测无法在概率估计中被后续项的抵消遮住。

## 习题

<div data-mb-exercise="complete-ch01-ex01">

**习题 1.1（最后一次越线的上界）**　设固定误差线的越线事件为 $A_n$，且 $\mathbb P(A_n)\le3n^{-3/2}$。求越线次数的有限期望上界。对整数 $m\ge2$，求 $\mathbb P(\exists n\ge m:A_n)$ 的上界，并给出使它不超过 $1/10$ 的一个 $m$。

</div>

<div data-mb-exercise="complete-ch01-ex02">

**习题 1.2（整块共享与逐项重抽）**　对 $k\ge0$，令 $\mathbb P(B_k=1)=(k+1)^{-2}$，$B_k$ 取值于 $\{0,1\}$。在整块 $2^k\le n<2^{k+1}$ 上令 $Z_n=B_k$。证明 $Z_n\to0$ 几乎必然，而误差线 $1/2$ 的越线概率级数发散。若改成独立的 $\widetilde Z_n$ 且保持各项相同的边际分布，证明新序列几乎必然越线无穷多次。

</div>

<div data-mb-exercise="complete-ch01-ex03">

**习题 1.3（只在二进尺度检查尾部）**　设 $Y\ge0$ 是有限值随机变量。证明 $\mathbb E Y^2<\infty$ 当且仅当 $\sum_{k\ge0}4^k\mathbb P(Y>2^k)<\infty$。给出两个方向的显式比较，并处理 $Y$ 可能等于某个 $2^k$ 的情形。

</div>

<div data-mb-exercise="complete-ch01-ex04">

**习题 1.4（带偏斜的第四次幂）**　令独立同分布的 $X_i$ 以概率 $1/3$ 取 $2$，以概率 $2/3$ 取 $-1$。求 $\mathbb E(\sum_{i=1}^n X_i)^4$，用它给出 $\mathbb P(|\bar X_n|>1/2)$ 的上界，并精确计算 $n=4$ 时的概率。

</div>

<div data-mb-exercise="complete-ch01-ex05">

**习题 1.5（改变截断线）**　在第 1.3 节的记号下，以 $an$ 截断中心化读数，$a>0$。证明对任意 $\varepsilon>0$，有

$$
\sum_{n\ge1}\mathbb P(|\bar X_n-\mu|>\varepsilon)
\le \left\lceil\frac{2v}{a\varepsilon}\right\rceil
   +\frac{v}{a^2}
   +\frac{384a^2v+96v^2}{\varepsilon^4}.
$$

说明前两项各由哪种事件或步骤产生。

</div>
