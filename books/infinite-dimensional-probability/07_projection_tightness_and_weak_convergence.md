# 第七章　坐标都收敛了，随机向量为何还能逃走

用前十个坐标去看标准基向量 $e_n$，当 $n>10$ 时什么也看不到；用前一百个坐标去看，结局仍一样。可是每个 $e_n$ 的长度都是一，它们没有趋于零。对无限维随机向量，同样的危险发生在整列概率律上。本章把遗漏的条件写成“高坐标尾部不会逃走”，再用它把有限维分布极限拼回整个空间。

## 7.1 紧集里的尾部是一致小的

设 $H$ 是实可分 Hilbert 空间，固定一组正交归一基 $(e_j)$。记 $P_m$ 为前 $m$ 个基方向的正交投影、$Q_m=I-P_m$。有限维时，$m$ 达到维数后就取全空间投影。沿用通常的**弱收敛**约定：$X_n\Rightarrow X$ 是指 $\mathbb E f(X_n)\to\mathbb E f(X)$ 对每个有界连续 $f:H\to\mathbb R$ 成立。这是概率律在 $H$ 的范数拓扑下收敛，不是样本向量在 Hilbert 空间的弱拓扑下收敛。

**命题 7.1（Hilbert 紧集的投影判据）。** 有界闭集 $K\subset H$ 是紧集，当且仅当
$$
\lim_{m\to\infty}\sup_{x\in K}\|Q_m x\|=0.
\tag{7.1}
$$

**证明。** 若 $K$ 紧，对固定的 $\varepsilon>0$ 取有限 $\varepsilon$ 网。在每个网点 $x$，Parseval 等式给 $\|Q_m x\|\to0$，由网点有限可同时取一个大的 $m$。任意点离某个网点不超过 $\varepsilon$，而 $Q_m$ 的算子范数至多一，所以得到对全体点的一致上界 $2\varepsilon$。

反之，对任意 $\varepsilon>0$ 选择 $m$ 使 $\sup_K\|Q_mx\|<\varepsilon$。有限维的有界集合 $P_mK$ 有有限 $\varepsilon$ 网。将同一组网点放在 $H$ 中，每个 $x\in K$ 离其中一点至多 $2\varepsilon$。因此 $K$ 全有界；它又是完备空间的闭子集，故紧。证毕。

闭单位球在无限维不满足式（7.1）：每个 $m$ 之后总还有长度一的基向量。无论怎样统一控制长度，“都在同一个闭球里”都不能代替紧性。

## 7.2 把尾部概率做成一只共同的紧集

概率律族 $(\mu_n)$ **一致紧**，指对每个 $\varepsilon>0$ 都存在一个共用的紧集 $K$，使 $\inf_n\mu_n(K)\ge1-\varepsilon$。

**定理 7.2（Hilbert 概率律的一致紧性）。** 随机向量族 $(X_n)$ 的律一致紧，当且仅当同时满足：

1. 对每个固定 $m$，有限维律 $\mathcal L(P_mX_n)$ 一致紧；
2. 对每个 $a>0$，
   $$
   \lim_{m\to\infty}\sup_n\mathbb P(\|Q_mX_n\|>a)=0 .
   \tag{7.2}
   $$

**证明。** 若有共同紧集，其连续投影仍紧，给第一条。对给定 $a,\varepsilon>0$，取漏掉质量不超过 $\varepsilon$ 的共同紧集；由式（7.1），够大的 $m$ 使该集上的尾部不超过 $a$。于是尾部超过 $a$ 的概率至多 $\varepsilon$，给第二条。

反之，取 $0<\varepsilon<1$。选递增的 $m_j$，使
$\sup_n\mathbb P(\|Q_{m_j}X_n\|>2^{-j})\le\varepsilon\,2^{-j-1}$，这是式（7.2）的逐个应用。再用第一个有限维投影的一致紧性取 $R<\infty$，使 $\sup_n\mathbb P(\|P_{m_1}X_n\|>R)\le\varepsilon/2$。定义
$$
K=\{x\in H:\|P_{m_1}x\|\le R,\
                 \|Q_{m_j}x\|\le2^{-j}\ \text{对每个 }j\ge1\}.
$$
$K$ 闭且范数有界，因为第一个投影及其余部都已有上界；在 $m\ge m_j$ 时 $\sup_{x\in K}\|Q_mx\|\le2^{-j}$，故命题 7.1 给出紧性。并集界使任何一个律落在 $K$ 外的概率不超过 $\varepsilon/2+\sum_j\varepsilon 2^{-j-1}=\varepsilon$，所求共同紧集已经构造出来。证毕。

**推论 7.3（有权矩给出紧性）。** 若 $a_j>0$、$a_j\to\infty$ 且
$$
\sup_n\mathbb E\sum_{j\ge1}a_j|\langle X_n,e_j\rangle|^2<\infty,
\tag{7.3}
$$
则律族一致紧。

**证明。** 权重平方和不超过 $R$ 的点集由有限部分和的闭水平集作交得到，满足 $\|x\|^2\le R/\inf_j a_j$，且尾部平方至多 $R/\inf_{j>m}a_j$；所以该点集紧，式（7.3）与 Markov 不等式保证它可同时罩住各律的大部分质量。证毕。

这不同于只控制 $\mathbb E\|X_n\|^2$。

## 7.3 给定一个候选极限，有限投影怎样拼起来

**定理 7.4（有限投影与尾部的弱收敛判据）。** 设 $X$ 已是 $H$ 值随机向量。那么 $X_n\Rightarrow X$ 当且仅当每个固定 $m$ 都有 $P_mX_n\Rightarrow P_mX$，且 $(X_n)$ 满足式（7.2）。不要求这些变量定义在同一概率空间。

**证明。** 若 $X_n\Rightarrow X$，连续投影显然给有限维极限。对任意固定 $m$，集合 $\{x:\|Q_mx\|\ge a\}$ 闭。用函数 $\max(1-k\,\operatorname{dist}(x,F),0)$ 从上逼近闭集 $F$ 的指标，可由弱收敛得到闭集概率的 $\limsup$ 上界。故
$$
\limsup_{n\to\infty}\mathbb P(\|Q_m X_n\|>a)
\le \mathbb P(\|Q_mX\|\ge a).
$$
后者随 $m\to\infty$ 趋零。先选一个大的 $m$ 控制所有充分大的 $n$，再增大 $m$ 控制剩余有限多个 $X_n$，就得式（7.2）。

反之，有限维弱收敛给各投影律一致紧：对有限维的闭球外区域用同样的闭集概率上界，先控制足够大的 $n$，再为有限多个初项加宽半径。由定理 7.2，取共同紧集 $K$，使 $X_n$ 与 $X$ 各自落在 $K$ 外的概率都小于给定 $\varepsilon$。这里 $X$ 自己的律也紧，因为单个 $X$ 的有限投影紧、投影尾逐点消失；将两只紧集取并即可。

任取有界连续 $f$。在 $K$ 上，$f(P_mx)$ 一致趋于 $f(x)$：若不然，取 $m_j\to\infty$ 及反例点 $x_j\in K$，利用紧性令一条子列 $x_j\to x\in K$；而 $\|P_{m_j}x_j-x_j\|\to0$，两部分函数值必同趋于 $f(x)$，矛盾。因此选好大的 $m$ 后，以 $f(P_m\cdot)$ 替换原测试函数，在每个律下的期望误差不超过 $\sup_K|f(P_mx)-f(x)|+2\|f\|_\infty\varepsilon$。对固定的 $m$，替代后的期望由有限投影的弱收敛而收敛。最后令误差与 $\varepsilon$ 一起趋零。证毕。

**例 7.5（范数有界的逃逸）。** 令 $X_n$ 在 $e_n$ 与 $-e_n$ 间各取一半。每个固定投影最终都为零，且 $\|X_n\|=1$；但是对每个 $m$，当 $n>m$ 时 $\mathbb P(\|Q_mX_n\|>1/2)=1$。所以它的律并不趋于零点质量。测试函数 $f(x)=\min(1,\|x\|)$ 直接给出同样的否定。一般无限维概率律的背景可参看 Da Prato 与 Zabczyk 的 [Stochastic Equations in Infinite Dimensions](https://www.cambridge.org/core/books/stochastic-equations-in-infinite-dimensions/6218FF6506BE364F82E3CF534FAC2FC5)。

## 习题

[查看本章题解](SOLUTIONS.md#第七章)

<div data-mb-exercise="ch07-ex01">

**练习 7.1。** 在 $\ell^2$ 上，取 $K=\{x:\sum_{j\ge1}j^2x_j^2\le4\}$。验证闭性，给出 $\sup_{x\in K}\|Q_mx\|$ 的精确值并证明 $K$ 紧。哪个坐标向量能取到这个上界？

</div>

<div data-mb-exercise="ch07-ex02">

**练习 7.2。** 令 $X_n=e_n$ 或 $-e_n$，两种概率可以随 $n$ 变化。判断所有有限投影的分布极限；再证明 $(X_n)$ 的律不但不趋于零点质量，而且不存在任何弱收敛子列。

</div>

<div data-mb-exercise="ch07-ex03">

**练习 7.3。** 设实变量 $Z$ 有某个固定概率律，$X_n=Ze_1+\xi_n e_{n+1}/n$，其中 $\sup_n\mathbb E|\xi_n|^2<\infty$，不假设 $\xi_n$ 与 $Z$ 独立。用定理 7.4 证明 $X_n\Rightarrow Ze_1$。如果改成 $\xi_n=n$，结论在哪一步失效？

</div>

<div data-mb-exercise="ch07-ex04">

**练习 7.4。** 在 $\ell^2$ 上令 $X_n$ 取 $e_j$（$1\le j\le n$）的概率为 $2^{-j}/(1-2^{-n})$。验证式（7.2），给出该列的弱极限律。为什么这次即便所有样本仍长为一，也没有发生例 7.5 那样的逃逸？

</div>

<div data-mb-exercise="ch07-ex05">

**练习 7.5。** 在 $\ell^2$ 取确定向量 $X_n=ne_1$。说明为什么式（7.2）成立却没有一致紧性；同时指出定理 7.2 的哪个假设失败。

</div>
