# 第七章　一起检查很多个统计量，要为挑选付多少代价

同一份气象记录可以报雨天比例，也可以报“雨天且大风”、或者“一周内最热的一天落在哪个时段”的比例。如果读完数据再挑出最反常的一项，单独为那一项算出的误差就不够了：这一项赢过了许多竞争者。我们想控制一组事先列好的查询在同一份样本上的最大偏差。一个办法是想象再抽一份独立记录，让两份记录中同一位置的观测以抛硬币的方式互换。这样，复杂的偏差比较先化成一组能直接算指数矩的随机符号和。

## 7.1　用第二份记录替代看不到的总体平均

设 $X_1,\ldots,X_n$ 独立同分布，分布为 $P$，$n\ge1$。令 $\mathcal F$ 为非空、有限或可数的可测函数类，所有 $f$ 都取值于 $[0,1]$，且函数类在抽样前确定。记
$$
Pf=\mathbb E f(X_1),\qquad P_n f=\frac1n\sum_{i=1}^n f(X_i),\qquad
D_n=\sup_{f\in\mathcal F}|P_nf-Pf|.
$$
可数性使上确界可测。设 $\varepsilon_1,\ldots,\varepsilon_n$ 独立、各以一半概率取 $1$ 与 $-1$，与数据独立。对固定样值 $\mathbf x=(x_1,\ldots,x_n)$，定义
$$
\widehat{\mathcal R}_n(\mathbf x)
=\mathbb E_\varepsilon\sup_{f\in\mathcal F}
\left|\frac1n\sum_{i=1}^n\varepsilon_i f(x_i)\right|.
\tag{7.1}
$$
有些文献用不取绝对值的定义；本章始终使用 (7.1) 的双侧版本。

**定理 7.1（对称化）。** 有
$$
\mathbb E D_n\le 2\,\mathbb E\widehat{\mathcal R}_n(X_1,\ldots,X_n).
\tag{7.2}
$$

**证明。** 独立取 $X'_1,\ldots,X'_n$ 同分布，写其经验平均为 $P'_n$。对固定原样本，$Pf=\mathbb E[P'_nf\mid X_1,\ldots,X_n]$，故三角不等式给
$$
D_n\le
\mathbb E\!\left[\sup_{f\in\mathcal F}|P_nf-P'_nf|\ \middle|\ X_1,\ldots,X_n\right].
$$
取总期望后，因为每组配对 $(X_i,X'_i)$ 都可独立交换而保持联合分布，$\sum_i(f(X_i)-f(X'_i))$ 可以同时对所有 $f$ 换成 $\sum_i\varepsilon_i(f(X_i)-f(X'_i))$ 来算这个期望。再用三角不等式，原样本项与副样本项的期望相同，各自是 $\mathbb E\widehat{\mathcal R}_n$，所以得倍数 $2$。证毕。

这里乘号不是假定不同查询的误差相互独立。交换的是两份独立样本同一位置的观测，对于所有查询使用同一个符号。对固定样本，(7.1) 只看每个查询给出的向量 $(f(x_i))_{i=1}^n$；两个查询若给出同一向量，放进去再多次也不改变这项复杂度。

## 7.2　固定样本之后，只剩有限组向量

**命题 7.2（有限向量的符号平均）。** 设 $V\subset\mathbb R^n$ 为 $m\ge1$ 个向量的集合，且 $\max_{v\in V}\|v\|_2\le L$。则
$$
\mathbb E_\varepsilon\max_{v\in V}|\varepsilon\cdot v|
\le L\sqrt{2\log(2m)}.
\tag{7.3}
$$

**证明。** 若 $L=0$ 无需估计。对 $\lambda>0$，独立性给
$\mathbb E e^{\lambda\varepsilon\cdot v}=\prod_i \cosh(\lambda v_i)
\le \exp(\lambda^2\|v\|_2^2/2)$。最后一步可从幂级数的 $(2j)!\ge2^j j!$ 得到。把 $V$ 与 $-V$ 一起用，指数化最大值后不超过各项指数之和，再用 Jensen 不等式，得到
$$
\lambda\mathbb E\max_{v\in V}|\varepsilon\cdot v|
\le\log(2m)+\lambda^2 L^2/2.
$$
最小化除以 $\lambda$ 后的右边，即得 (7.3)。证毕。

如果 $|\mathcal F|\le m$，那么对任一样本最多有 $m$ 个不同向量，且各范数至多 $\sqrt n$，所以
$\widehat{\mathcal R}_n\le \sqrt{2\log(2m)/n}$。对于无限函数类，这个计算仍可用于给定样本后实际只剩有限个向量的场合。下一章把“对每组点能剩多少种”变成一个可组合计数的量。更广的此类方法可参看 [Bartlett 与 Mendelson 的论文](https://jmlr.csail.mit.edu/papers/v3/bartlett02a.html)。

## 7.3　从平均误差走到一次抽样的误差

**定理 7.3（有界差分尾界）。** 设 $G(X_1,\ldots,X_n)$ 是独立输入的有界可测函数。若只替换第 $i$ 个输入（其他都不变）时，$G$ 的变化绝对值至多 $c_i\ge0$，则当 $\sum_i c_i^2>0$ 时，
$$
\Pr\{G-\mathbb EG>t\}\le\exp\!\left(-\frac{2t^2}{\sum_i c_i^2}\right)
\qquad(t>0).
\tag{7.4}
$$
若所有 $c_i=0$，则 $G$ 不随输入改变。

**证明。** 用到一个短的指数矩事实：若随机量 $Z$ 取值在长度 $c$ 的区间，令 $K(s)=\log\mathbb E e^{sZ}$。则 $K''(s)$ 是用 $e^{sZ}$ 加权归一化所得分布下的方差，至多 $c^2/4$，因为用区间中点作中心时平方偏差不超过 $c^2/4$，换成实际均值不会使期望平方变大。于是由 $K(0)=0,K'(0)=\mathbb EZ$ 得
$\mathbb E e^{s(Z-\mathbb EZ)}\le e^{s^2 c^2/8}$ 对任意实 $s$ 成立。

现在依次揭开 $X_1,\ldots,X_n$，写 $M_i=\mathbb E[G\mid X_1,\ldots,X_i]$、$M_0=\mathbb EG$。给定前 $i-1$ 项后，独立性让 $M_i$ 随 $X_i$ 的取值变化时只是在同一个未来输入分布下取平均。替换一个输入的假设于是保证其取值范围宽度至多 $c_i$。又 $M_{i-1}$ 是这个条件均值，故刚证明的指数矩界逐步给
$$
\mathbb E e^{s(G-\mathbb EG)}
\le e^{s^2\sum_i c_i^2/8}.
$$
对 $s>0$ 采用指数 Markov 不等式并优化 $s$，得到 (7.4)。证毕。

对 $G=D_n$，替换单个输入只使每个查询的经验平均变动至多 $1/n$；取绝对值和上确界仍服从同一个差分界。结合 (7.2)，以概率至少 $1-\delta$ 有
$$
D_n\le 2\,\mathbb E\widehat{\mathcal R}_n+
\sqrt{\frac{\log(1/\delta)}{2n}}.
\tag{7.5}
$$
因此“查询数很多”主要进入复杂度项，有限样本的一次波动用另一个尾界处理。对 $D_n$ 本身也始终有 $D_n\le1$，样本少或类太宽时不要把超过 $1$ 的上界误解成额外信息。

## 习题

[查看本章题解](SOLUTIONS.md#第七章)

<div data-mb-exercise="ch07-ex01">

**练习 7.1（确实只有二十个查询时）。** 直接使用定理 7.3 证明中的单变量指数矩事实及独立性，证明有限类 $|\mathcal F|=m$ 满足 $\Pr(D_n>t)\le2m e^{-2nt^2}$。取 $n=200,m=20$，给出覆盖概率至少 $0.95$ 的一个误差门槛。

</div>

<div data-mb-exercise="ch07-ex02">

**练习 7.2（不必真的有两个不同函数）。** 某两个观测点上，全部不同的查询向量只有 $(1,0)$ 与 $(1,1)$。列出四组符号下的最大绝对内积，求 (7.1) 的精确值。若又加入一千个只在样本之外不同的查询，但样本上仍只出现这两个向量，(7.1) 会变吗？

</div>

<div data-mb-exercise="ch07-ex03">

**练习 7.3（对称化不是等式）。** 令 $\mathcal F=\{f_0,f_1\}$，其中 $f_0\equiv0,f_1\equiv1$。求 $D_n$，并在 $n=3$ 时直接求 $\widehat{\mathcal R}_3$。

</div>

<div data-mb-exercise="ch07-ex04">

**练习 7.4（两组数据的大小不同）。** 两组 $[0,1]$ 观测都相互独立，样本量分别为 $r,s\ge1$。记 $G$ 为两组样本均值的最大值。给 $G-\mathbb EG$ 写出有界差分尾界，并说明一条来自小组的观测为何影响更大。

</div>

<div data-mb-exercise="ch07-ex05">

**练习 7.5（把平均复杂度换成手头样本的复杂度）。** 证明替换一个输入时，(7.1) 的 $\widehat{\mathcal R}_n$ 变化不超过 $1/n$。对 $-\widehat{\mathcal R}_n$ 用 (7.4)，并与 (7.5) 合起来，证明以概率至少 $1-\delta$ 有
$$
D_n\le 2\widehat{\mathcal R}_n
+3\sqrt{\frac{\log(2/\delta)}{2n}} .
$$

</div>
