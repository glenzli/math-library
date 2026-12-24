# 第三十七章　有限 Heyting 代数的蕴涵：从一个反例点追到上方所有点

在集合代数中，蕴涵可以写成「前件的补集并后件」。但在有限偏序的下集格里，普通补集往往不是下集：一个较小的点被排除以后，它上面的点也无法保留。于是一个违反蕴涵的反例，会连带排除所有能走到它的上方点。用这一点可以直接从偏序画出蕴涵、否定和双重否定，不用先记任何逻辑演算。本章从「最大能留下哪一个下集」出发，再解释双重否定为什么只记住底层的最小点，以及为什么它并不等于把整个格都变成布尔代数。

## 37.1 最宽的许可条件就是蕴涵

**定义。** 一个 Heyting 代数是在有界分配格上配操作 $\Rightarrow$，使

$$
 c\le(a\Rightarrow b)\quad\Longleftrightarrow\quad c\wedge a\le b.
$$

因此 $a\Rightarrow b$ 是满足右侧条件的最大 $c$。这种最大者若存在，永远是唯一的；有限分配格都会有它。以下用[下集表示](31_finite_distributive_lattices_join_irreducibles_and_ideals.md)直接构造。

对有限偏序 $P$，任意子集 $D\subseteq P$ 的向上闭包记作 $\uparrow D$。对下集 $I,J$，定义

$$
 I\Rightarrow J=P\setminus\uparrow(I\setminus J).
$$

这是下集。若另一个下集 $K$ 满足 $K\cap I\subseteq J$，则 $K$ 不能含 $I\setminus J$ 中的任何点；也不能含这样的点的任何上方点，否则向下闭性会把反例带进来。因此 $K\subseteq I\Rightarrow J$。反过来，若 $K$ 在这个范围内，它肯定不含反例，对应条件成立。这证明了伴随关系，也给等价算法：

$$
 x\in(I\Rightarrow J)\quad\Longleftrightarrow\quad
 \downarrow x\cap I\subseteq J.
$$

若 $P$ 为反链，各点没有更低的不同点，向上闭包不改变差集，因而此时才立即恢复经典形式 $(P\setminus I)\cup J$。一般情况下，反例不仅影响自己，还影响和它可比的上方点。

## 37.2 否定不是逐点取补

写 $\neg I=I\Rightarrow\varnothing=P\setminus\uparrow I$。等式 $I\cap\neg I=\varnothing$ 总成立；但 $I\cup\neg I$ 不一定是全体。在两点链 $a<b$ 上，$\mathcal I(P)$ 有 $\varnothing,\{a\},P$。取 $I=\{a\}$，它的向上闭包是 $P$，所以 $\neg I=\varnothing$，$I\cup\neg I=\{a\}\ne P$，而 $\neg\neg I=P\ne I$。逐点补 $\{b\}$ 不是一个下集，根本不属于这个代数。

为清楚描述双重否定，记偏序的最小点集合为 $M$。对每个 $x$，记 $M_x=M\cap\downarrow x$。

**命题。** 对每个下集 $I$，

$$
 \neg\neg I=\{x\in P:M_x\subseteq I\}.
$$

**证明。** 如果 $x$ 下方有最小点 $m$ 不在 $I$，则 $\downarrow m=\{m\}$ 与 $I$ 不相交，故 $m\in\neg I$。于是 $x$ 有一个下方点属于 $\neg I$，所以 $x\notin\neg\neg I$。反过来，若 $x$ 下方的最小点全属于 $I$，则每个 $y\le x$ 都有某个最小点 $m\le y$（由有限性沿偏序向下找到）。这个 $m$ 已在 $I$，故 $y\in\uparrow I$、不属于 $\neg I$。所以 $x$ 不在 $\uparrow(\neg I)$，即 $x\in\neg\neg I$。

## 37.3 双重否定保交，但不保证保原来的并

设 $j(I)=\neg\neg I$。公式表明 $I\subseteq j(I)$，且 $j(I)\cap M=I\cap M$。因此 $j$ 保序并满足 $j(j(I))=j(I)$：它只按最小点信息补齐一个下集，却不改变这份信息本身。它还保交，因为 $M_x\subseteq I\cap J$ 就等价于两个条件 $M_x\subseteq I$、$M_x\subseteq J$ 同时成立。

并则不同。取 $P$ 有两个最小点 $a,b$，两者上方共同有一个 $c$，且无其他点。取 $I=\{a\},J=\{b\}$，则 $j(I)=I$、$j(J)=J$；然而 $j(I\cup J)=P$，多出了 $c$。若只在 $j$ 的不动点之间工作，可以定义新并 $j(I\cup J)$，此时最小点记录把它变成集合并。不加这一额外步骤，就不能说 $j$ 是从原格到自身的格同态。

## 习题

<div data-mb-exercise="ch37-ex01">

在三点链 $a<b<c$ 上，取 $I=\{a,b\},J=\{a\}$，分别计算 $I\Rightarrow J$ 与 $J\Rightarrow I$，说明它们为何不同。

</div>

<div data-mb-exercise="ch37-ex02">

令 $P$ 是一个有限反链。对任意下集 $I,J$ 算出蕴涵和否定，验证此时 $\neg\neg I=I$ 且排中律成立。

</div>

<div data-mb-exercise="ch37-ex03">

设 $P$ 有两个最小点 $a,b$ 和同时在其上方的 $c$。列出所有下集，并逐个写出双重否定的值。用这张表直接显示双重否定不能保并。

</div>

<div data-mb-exercise="ch37-ex04">

用伴随关系证明 $I\cap(I\Rightarrow J)=I\cap J$，再用下集公式解释为什么即使有反例的上方点被排除，等式也不会少掉一个属于 $I\cap J$ 的点。

</div>

<div data-mb-exercise="ch37-ex05">

非空有限偏序中，证明 $j(I)=P$ 等价于 $I$ 含全体最小点，也等价于 $\neg I=\varnothing$。当偏序只有一个最小点时，哪些下集满足这些条件？

</div>
