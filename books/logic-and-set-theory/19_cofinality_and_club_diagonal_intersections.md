# 第十九章　走到序数尽头需要多少步：共尾性与闭无界集

逐个枚举自然数当然要走无穷多步。可 $\omega^2$ 装着无穷排完整的 $\omega$，要逼近它却仍只须走过逐排终点；按序数乘法写，这些终点是 $\omega\cdot1,\omega\cdot2,\ldots$。相反，如果想逼近第一个不可数序数 $\omega_1$，任何可数清单都不够：它们都是可数序数，取完清单的上确界仍然可数。

第十三、十四章给了序数的顺序和基数的大小。本章问另一件事，一个序数能否被某条较短的清单从下逼近。这个问题决定了下面两个操作是否安全：连续安排有限或可数次逼近，或者同时满足许多个闭条件。我们在 ZFC 内讨论，不要求集合属于前两章构造的内模型 $L$。

## 19.1 序数有多大，与逼近其尽头要多少项不同

对序数 $\alpha$，称 $S\subseteq\alpha$ **共尾**，若对每个 $\beta<\alpha$ 都有 $s\in S$ 使 $\beta\le s$。定义 $\operatorname{cf}(\alpha)$ 为共尾子集的最小基数，称共尾性。这里采用 $\le$，因此 $\operatorname{cf}(0)=0$，非零后继序数的共尾性为一；对非零极限序数，等价于 $\sup S=\alpha$。无限基数 $\kappa$ 若 $\operatorname{cf}(\kappa)=\kappa$，称为**正则**；否则称为奇异。特别是正则性恰断言所有大小小于 $\kappa$ 的子集有界于 $\kappa$ 内。

**命题 19.1（极限序数的共尾性是正则基数）。** 对任意非零极限序数 $\alpha$，$\operatorname{cf}(\alpha)$ 是一个无限正则基数。按 ZFC，任一无限基数 $\lambda$ 的后继基数 $\lambda^+$ 是正则的。

**证明。** 有限集在极限序数中总有界，所以 $\nu=\operatorname{cf}(\alpha)$ 无限。取共尾枚举 $(s_i)_{i<\nu}$。对每个 $i<\nu$，$\{s_j:j\le i\}$ 基数小于 $\nu$，不能共尾；因此 $b_i=\sup_{j\le i}(s_j+1)$ 仍小于 $\alpha$。这是非减且共尾的 $\nu$ 项序列。若 $\nu$ 有更小的共尾指标集 $I$，则由非减性，$\{b_i:i\in I\}$ 也在 $\alpha$ 中共尾，与 $\nu$ 的最小性冲突。对后继基数，若 $\lambda^+$ 中有共尾序列长至多 $\lambda$，则由这些序数取并得到 $\lambda^+$；但每一个小序数的基数至多 $\lambda$，在 ZFC 中至多 $\lambda$ 份这类集合的并基数仍至多 $\lambda$，矛盾。

比如 $\omega_1+\omega$ 包含一个不可数初段，但有共尾的可数尾部 $\omega_1+n$，所以共尾性是 $\omega$。正则性谈的是整个基数的界，而不是任一含这么多元素的序数的界。

## 19.2 闭无界条件可以少于基数地叠加

以下固定正则不可数基数 $\kappa$。$C\subseteq\kappa$ 称**无界**，若对每个 $\beta<\kappa$ 总有 $\alpha\in C$ 使 $\alpha>\beta$。称它在 $\kappa$ 中**闭**，若 $\delta<\kappa$ 为非零极限序数且 $\sup(C\cap\delta)=\delta$，就有 $\delta\in C$。同时闭且无界的集合叫闭无界集，常缩写为 club。闭性只要求补回 $\kappa$ 里面的极限点，不要求把 $\kappa$ 本身当作成员。

**定理 19.2（少于 $\kappa$ 个 club 的交）。** 若 $I$ 的基数小于 $\kappa$，且每个 $C_i\subseteq\kappa$（$i\in I$）闭无界，那么 $\bigcap_{i\in I}C_i$ 也闭无界。空族的交按全空间 $\kappa$ 理解。

**证明。** 闭性由每个 $C_i$ 的闭性逐项继承。若 $I$ 非空，给定 $\beta<\kappa$，从 $\beta_0>\beta$ 开始，逐轮对每个 $i$ 取 $c_{i,n}\in C_i$ 且 $c_{i,n}>\beta_n$，令 $\beta_{n+1}=\sup_{i\in I}c_{i,n}+1$。因 $|I|<\kappa$ 与正则性，每一步都仍小于 $\kappa$。又因 $\kappa$ 不可数且正则，$\delta=\sup_{n<\omega}\beta_n<\kappa$。对每个固定 $i$，有 $\beta_n<c_{i,n}<\beta_{n+1}$，故这些 $c_{i,n}$ 在 $\delta$ 下共尾，由 $C_i$ 的闭性得 $\delta\in C_i$。于是任意给定的 $\beta$ 都能在交集中找到更大点。

不能把 $|I|<\kappa$ 随意删掉。例如全部尾段 $C_i=\{\alpha<\kappa:i<\alpha\}$（$i<\kappa$）各自闭无界，而普通交为空：没有一个 $\alpha<\kappa$ 大于所有 $i$。

## 19.3 用一个对角交处理恰好 $\kappa$ 个条件

对 $\kappa$ 个 club 定义
$$
\Delta_{i<\kappa}C_i
=\{\alpha<\kappa:\ \forall i<\alpha,\ \alpha\in C_i\}.
$$
每个 $\alpha$ 只必须满足在自己之前编号的条件。等到 $\alpha$ 增长，受检查的条件也一起增加；这就是它与普通交的根本差别。

**定理 19.3（对角交仍是 club）。** 在上述设定中，$\Delta_{i<\kappa}C_i$ 闭无界。

**证明。** 设非零极限 $\delta<\kappa$ 是对角交的极限点，给定 $i<\delta$。对角交在 $(i,\delta)$ 中共尾，且其中每个 $\alpha>i$ 都属于 $C_i$，所以 $\delta\in C_i$。对每个 $i<\delta$ 都成立即得闭性。为证无界，给定下界开始严格递增序列 $\beta_n$；按定理 19.2，每次可取 $\beta_{n+1}>\beta_n$ 在所有 $C_i$（$i\le\beta_n$）中。令 $\delta=\sup_n\beta_n<\kappa$。对每个 $i<\delta$，从某轮起 $i\le\beta_n$，所有后面的 $\beta_{n+1}$ 都在 $C_i$，且在 $\delta$ 下共尾。闭性给 $\delta\in C_i$，所以 $\delta$ 在对角交并超过所给下界。

同是「一组条件都成立」，普通交要求每个点服从每条条件，对角交只让点负责其下方的条件。这一差别在下一章刚好够用，因为所谓压低函数在点 $\alpha$ 给出的标号严格小于 $\alpha$。

## 习题

<div data-mb-exercise="ch19-ex01">

**练习 19.1。** 求 $\omega,\omega^2,\omega_1,\omega_1+\omega,\omega_1+1$ 的共尾性，给出相应的共尾集或为什么不能更小。

</div>

<div data-mb-exercise="ch19-ex02">

**练习 19.2。** 在 $\omega_1$ 上令 $C_n$ 是大于等于 $\omega\cdot n$ 的非零极限序数。证明每个 $C_n$ 闭无界，算它们的普通交。再对所有 $i<\omega_1$ 的尾段 $T_i=\{\alpha<\omega_1:i<\alpha\}$ 分别算普通交和对角交。

</div>

<div data-mb-exercise="ch19-ex03">

**练习 19.3。** 证明 $C=\{\omega\cdot\xi:\xi<\omega_1\}$ 在 $\omega_1$ 中是 club。指出序数乘法对右侧极限的连续性在哪里用到。

</div>

<div data-mb-exercise="ch19-ex04">

**练习 19.4。** 在 $\kappa=\aleph_\omega$ 中，找一对没有交点的闭无界集。为何定理 19.2 不能应用？

</div>

<div data-mb-exercise="ch19-ex05">

**练习 19.5。** 在 $\omega_1$ 中令 $C_i=\{\alpha<\omega_1:\alpha\ge i+\omega\}$。算 $\Delta_{i<\omega_1}C_i$，注意检查零、后继以及非零极限三种情形。

</div>

[本章习题解答](SOLUTIONS.md#第十九章)
