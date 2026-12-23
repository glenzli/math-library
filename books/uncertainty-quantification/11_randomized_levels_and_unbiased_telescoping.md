# 第十一章　不用预先截断，随机抽一层能不能保持无偏

上一章总要选一个最高层：即使粗细配对做得好，估计的仍是那个最高分辨率的平均值。现在试着不直接删掉尾部，而给每个层编号一个被抽到的机会。偶尔会抽中很贵的一层，但若它出现时给的权重恰当，平均起来仍能把所有修正项拼齐。麻烦是稀有层的权重很大，所以「无偏」还不够；必须同时让平均成本和输出平方的平均值收得住。

## 11.1 一次只抽到一个层编号

沿用上一章的 $\Delta_\ell$，假设 $\sum_{\ell\ge0}\mathbb E|\Delta_\ell|<\infty$ 且 $\mathbb E Q_\ell\to\mu$。记 $a_\ell=\mathbb E(\Delta_\ell^2)$（允许无穷）。对非零层选概率 $p_\ell>0$，总和一；若某层确定为零，则可直接略去。抽 $K$ 服从 $p_\ell$，然后**在给定 $K=\ell$ 时**生成一份正确边缘耦合的差样本，输出
$$
Z=\Delta_K/p_K.
\tag{11.1}
$$
如果所有层确定为零，可以直接输出零，无需正概率假设。

**命题 11.1（期望、二阶矩与成本）。** 若第 $\ell$ 层条件平均成本为 $c_\ell\ge1$，则
$$
\mathbb E|Z|=\sum_\ell\mathbb E|\Delta_\ell|,\qquad \mathbb EZ=\mu,\qquad
\mathbb E Z^2=\sum_\ell a_\ell/p_\ell,\qquad
\mathbb E[\mathrm{cost}]=\sum_\ell p_\ell c_\ell .
\tag{11.2}
$$

**证明。** 给定层编号时对 $1/p_K$、$1/p_K^2$ 直接求条件期望，乘上该层概率后求和，得到绝对值、平方和成本的表达式。这些项均非负，允许平方或成本和为无穷。绝对值期望有限后，再交换带符号的求和，得到 $\mathbb EZ=\sum_\ell\mathbb E\Delta_\ell=\lim_\ell\mathbb E Q_\ell=\mu$。证毕。

这里用的是二阶矩 $a_\ell$，不是上一章的差值方差。即便每层差都是各自确定的非零常数，只抽一层所做的随机取舍仍可能产生方差。要求成本下界 $1$ 只是固定成本单位；真正关注的是高层成本的增长。

## 11.2 何时能同时控制一份估计的平方与成本

**定理 11.2（必要且充分的平方根条件）。** 排除全零情形，若每个所需层成本 $1\le c_\ell<\infty$，则存在覆盖所有非零层的概率，使 (11.2) 的二阶矩和平均成本都有限，当且仅当
$$
S=\sum_\ell\sqrt{a_\ell c_\ell}<\infty.
\tag{11.3}
$$
满足时，
$$
p_\ell=\frac{\sqrt{a_\ell/c_\ell}}{\sum_j\sqrt{a_j/c_j}}
\tag{11.4}
$$
达到最小乘积 $\mathbb E[Z^2]\,\mathbb E[\mathrm{cost}]=S^2$。它优化的是**二阶矩乘平均成本**，不是扣掉 $\mu^2$ 以后那一个乘积。

**证明。** 对任一有限范围，Cauchy–Schwarz 给
$(\sum\sqrt{a_\ell c_\ell})^2\le(\sum a_\ell/p_\ell)(\sum p_\ell c_\ell)$，逐步扩大范围，双有限性迫使 (11.3)。反过来，因 $c_\ell\ge1$，有 $\sqrt{a_\ell/c_\ell}\le\sqrt{a_\ell c_\ell}$，故 (11.4) 分母 $A$ 有限且正。代入，得到二阶矩 $AS$、平均成本 $S/A$；两者均有限且乘积等于上述下界。由 $\mathbb E|\Delta_\ell|\le\sqrt{a_\ell}\le\sqrt{a_\ell c_\ell}$，这个条件本身也保证上一节所需的绝对可和性。证毕。

只要选得二阶矩和成本都有限，对独立重复输出取平均就无偏，均方根误差以样本数的平方根倒数缩小，而期望成本按次数线性增加。实际每单次成本可能非常大；这里保证的是期望，不是确定的运行时上限。单项随机化的背景可对读 [Rhee 与 Glynn 的论文](https://web.stanford.edu/~glynn/papers/2015/RheeG15.html)。

## 11.3 几何层分布怎样留出共同区间

若 $a_\ell\le A_0 2^{-\beta\ell}, c_\ell\le C_0 2^{\gamma\ell}$ 且 $\beta>\gamma>0$，则可任选 $r\in(\gamma,\beta)$，令 $p_\ell\propto2^{-r\ell}$（零层也可以保留概率、抽到就输出零）。这两个严格不等式分别保证：$\sum p_\ell c_\ell$ 的几何比率小于一，$\sum a_\ell/p_\ell$ 的几何比率也小于一。反过来，若还知道对应的同阶正下界而 $\beta\le\gamma$，则 (11.3) 的项不趋零，不存在双有限的单项法。只有上界不满足 $\beta>\gamma$，不能武断地淘汰单项法，因为真实衰减可能比给出的上界快。

因此有限多层法的方差速率和无限随机层法的二阶矩速率需要分别核对。比如 $\Delta_\ell$ 的均值衰减慢却几乎没有噪声时，有限法能用很少样本估每层，随机层法的权重仍要对这些非零均值负责。

## 习题

[本章习题解答](SOLUTIONS.md#第十一章)。

<div data-mb-exercise="ch11-ex01">

**练习 11.1。** 设 $a_\ell=2^{-3\ell},c_\ell=2^\ell$，从 $\ell=0$ 开始。对几何概率 $p_\ell=(1-r)r^\ell$，求双有限的准确 $r$ 区间。取 $r=1/4$ 时算二阶矩、平均成本及乘积。

</div>

<div data-mb-exercise="ch11-ex02">

**练习 11.2。** 若 $a_\ell=2^{-\ell},c_\ell=2^\ell$，各层数值都有限。为何仍不存在任何概率分布能让单项法同时有有限二阶矩和有限平均成本？

</div>

<div data-mb-exercise="ch11-ex03">

**练习 11.3。** 每个差都是常数 $\Delta_\ell=3^{-\ell}$，成本 $c_\ell=2^\ell$。算最小二阶矩成本乘积的概率分布，证明由此得到的估计仍有正方差。

</div>

<div data-mb-exercise="ch11-ex04">

**练习 11.4。** 每个差都是常数 $\Delta_\ell=(-1)^\ell2^{-\ell}$，成本都为一。对 (11.4) 的概率求 $\mathbb EZ$、$\mathbb E Z^2$ 和 $\operatorname{Var}Z$。

</div>

<div data-mb-exercise="ch11-ex05">

**练习 11.5。** 只有三个可能相关的差项，$\Delta_0=1,\Delta_1=0,\Delta_2=1/4$（其余皆零）。为何可不抽层一，却不能只抽层零还声称估计原目标无偏？给出一个保留非零层的无偏抽法，并算输出。

</div>
