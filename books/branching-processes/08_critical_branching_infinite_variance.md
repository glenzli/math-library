# 第八章　偶尔出现极大的分枝，临界存活怎样改尺度

在一棵随机生成的树里，每个节点平均只留一个下一级节点。这和第三章的临界条件相同，不过现在允许偶尔生成很大的一簇，以至于节点次数的方差根本不存在。不能再用方差写出存活概率的二阶展开，但生成函数在靠近一的地方仍能提供信息。本章选一个可直接验证的纯幂模型：把原来的平方漂移替换成非整数幂，再分别问树能撑到这一层的概率，以及只看撑到这一层的树时，层宽应当怎样归一化。

## 8.1 先核对纯幂公式确实给出一个分布

对 $0<\alpha\le1$、$0<c\le1/(1+\alpha)$，令
$$
f(s)=s+c(1-s)^{1+\alpha},\qquad 0\le s\le1.
$$
它是一个取非负整数的随机变量的概率生成函数。若 $\alpha<1$，在 $|s|<1$ 作二项展开，常数系数为 $c$，一次系数为 $1-c(1+\alpha)$。对 $k\ge2$，$\binom{1+\alpha}{k}$ 的前两个分子因子为正，之后的 $k-2$ 个为负，故乘上 $(-1)^k$ 总为正。所有系数非负；$s\uparrow1$ 时由单调收敛知系数和是 $f(1)=1$。同理从导数的非负级数取极限，$f'(1-)=1$，而
$$
f''(s)=c(1+\alpha)\alpha(1-s)^{\alpha-1}
$$
在 $\alpha<1$ 时发散，所以二阶矩无穷。若 $\alpha=1$，直接展开得到 $c,1-2c,c$ 分配给 $0,1,2$，此时方差是 $2c$。

## 8.2 倒数不起作用时，用幂倒数

设 $Z_n$ 为从一个根出发的第 $n$ 层节点数，$u_n=\mathbb P(Z_n>0)$。沿用[第三章](03_critical_branching_survival_limit.md)的 $g(u)=1-f(1-u)$，得到
$$
u_0=1,\qquad u_{n+1}=g(u_n),\qquad g(u)=u-cu^{1+\alpha}.
$$

**定理 8.1（纯幂临界族的存活率）。** 在上述模型中，$Z_n$ 最终几乎必然为零，而且
$$
u_n\sim(\alpha c\,n)^{-1/\alpha}.
$$

**证明。** 对 $0<u\le1$，有 $0<g(u)<u$；故 $u_n$ 单调降到极限 $u_\infty$。连续性和不动点等式 $u_\infty=g(u_\infty)$ 迫使极限等于零，证明几乎必然灭绝。把 $u$ 换成 $u^{-\alpha}$，一步变化变成
$$
g(u)^{-\alpha}-u^{-\alpha}
=u^{-\alpha}[(1-cu^\alpha)^{-\alpha}-1]\longrightarrow \alpha c
\qquad(u\downarrow0),
$$
由 $(1-v)^{-\alpha}$ 在 $v=0$ 的一阶导数得到极限。累加这些增量并对 $n$ 取平均，得 $u_n^{-\alpha}/n\to\alpha c$，于是结论成立。 $\square$

## 8.3 只留下这一层还非空的树

**定理 8.2（存活条件下的归一化层宽）。** 给定 $Z_n>0$，$u_n Z_n$ 弱收敛到非负随机变量 $W_\alpha$，其 Laplace 变换为
$$
\mathbb E e^{-tW_\alpha}=1-(1+t^{-\alpha})^{-1/\alpha}\quad(t>0).
$$
它在零处无原子，均值为 $1$；若 $\alpha<1$，它的二阶矩无穷。$\alpha=1$ 时为均值 $1$ 的指数分布。

**证明。** 记 $F_n(s)=\mathbb E[s^{Z_n}]$，由生成函数复合得 $1-F_n(s)=g^{\circ n}(1-s)$。对固定 $t>0$，令 $v_{0,n}=1-e^{-t u_n}$、$v_{k+1,n}=g(v_{k,n})$。因为所有 $0<v_{k,n}\le v_{0,n}\to0$，定理 8.1 证明里的一步幂倒数差趋于 $\alpha c$ 在这一整行上均匀成立。故
$$
\frac{v_{n,n}^{-\alpha}}{u_n^{-\alpha}}
=\left(\frac{v_{0,n}}{u_n}\right)^{-\alpha}
+\frac{n}{u_n^{-\alpha}}\frac1n\sum_{k<n}
       (v_{k+1,n}^{-\alpha}-v_{k,n}^{-\alpha})
\longrightarrow t^{-\alpha}+1 .
$$
而给定存活的 Laplace 变换为
$[F_n(e^{-t u_n})-F_n(0)]/u_n=1-v_{n,n}/u_n$。在临界模型中 $\mathbb E Z_n=1$，故条件均值 $\mathbb E[u_n Z_n\mid Z_n>0]=1$，Markov 不等式给条件分布紧。任何弱收敛子列都具有上面求出的 Laplace 变换，非负分布由它唯一确定，所以整列收敛，且公式确实对应一个概率律。

令 $t\to\infty$，变换趋于 $0$，说明在零无原子。令 $t\downarrow0$，
$$
1-\mathbb E e^{-tW_\alpha}
=t(1+t^\alpha)^{-1/\alpha}
=t-\frac1\alpha t^{1+\alpha}+o(t^{1+\alpha}).
$$
由 $(1-e^{-tx})/t\uparrow x$ 当 $t\downarrow0$，知均值为 $1$。若 $0<\alpha<1$ 但有有限二阶矩，$0\le e^{-tx}-1+tx\le t^2x^2/2$ 会使 $(\mathbb E e^{-tW_\alpha}-1+t)/t^2$ 有界，与展开给出的发散矛盾。最后 $\alpha=1$ 时变换是 $(1+t)^{-1}$，识别为所说的指数分布。 $\square$

因此较小的 $\alpha$ 会同时带来更快的存活率衰减和更大的存活者典型尺度。这里用的是纯幂例族，不把含任意慢变因子的普遍结论当成已证；后者可见 [Slack 的原始论文](https://doi.org/10.1007/BF01851004)。

## 习题

[查看本章题解](SOLUTIONS.md#第八章)

<div data-mb-exercise="ch08-ex01">

**练习 8.1。** 取 $\alpha=c=1/2$，求生成函数前三项的概率系数，写出存活率的渐近式，并判断节点的子节点数方差是否有限。

</div>

<div data-mb-exercise="ch08-ex02">

**练习 8.2。** 取 $\alpha=1$、$c=2/5$，求生成分布和方差。比较本章结果与第三章有限方差结论，分别给出用 $Z_n/n$ 和用 $u_n Z_n$ 归一化的条件极限。

</div>

<div data-mb-exercise="ch08-ex03">

**练习 8.3。** 取 $\alpha=1/2$。求 $W_\alpha$ 在 $t=4$ 处的 Laplace 变换，并通过 $t\downarrow0$ 的展开复核归一化后的均值。

</div>

<div data-mb-exercise="ch08-ex04">

**练习 8.4。** 若 $0<\alpha<1$，证明对于每个固定 $n\ge1$，$\mathbb E Z_n^2=\infty$。说明即使给定 $Z_n>0$，二阶矩依然无穷。

</div>

<div data-mb-exercise="ch08-ex05">

**练习 8.5。** 第 $n$ 层有来自 $k_n$ 个独立根的分枝树，且 $k_n u_n\to\lambda\in(0,\infty)$。求仍有非空第 $n$ 层的树数的极限分布，以及总层宽乘以 $u_n$ 的极限 Laplace 变换。指出这与第三章的线性规模有什么区别。

</div>
