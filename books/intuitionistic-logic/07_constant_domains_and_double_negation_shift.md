# 第七章　固定了对象的名单，还能交换哪些逻辑符号

如果以后不会再增加对象，那么「每个对象都有 $A$ 或 $P$」有时可以分成「$A$ 已经成立，或者每个对象都有 $P$」。不过固定名单并不代表已经知道名单上每个人的性质，也不代表可以在同一个时刻结束所有验证。为了分开这两件事，本章考察一个全称量词与析取的公式，再考察一个全称量词与双重否定的公式。两组小模型会说明，对象是否增加、名单是否有限以及未来能否等到最后一步，是三个不同的条件。

## 7.1 一个公式检测上方还会不会加入对象

沿用第六章的扩域模型。若所有世界共享同一个论域，称为**固定域模型**。有时不需要全模型的论域相同，只需对指定点 $w$，其上锥中的所有域均等于 $D_w$。

**定义 7.1（固定域模式）。** 对公式 $A,B$，若 $x$ 不在 $A$ 中自由出现，令
$$
\mathrm{CD}(A,B,x)=\forall x(A\vee B)\ \to\ (A\vee\forall x B).
\tag{7.1}
$$
本节说这个模式在给定框架和给定论域族的点 $w$ 有效，意思是：对所有满足持久性的关系解释、所有当前赋值和所有这类公式实例，$w$ 都迫真这条蕴涵。

**定理 7.2（固定域模式的局部对应）。** 模式（7.1）在点 $w$ 有效，当且仅当 $D_v=D_w$ 对每个 $v\ge w$ 成立。

**证明。** 先设 $w$ 的上锥不再增加对象。为判断蕴涵，任取 $v\ge w$，并设 $v\Vdash_\eta\forall x(A\vee B)$。若 $v\Vdash_\eta A$，则结论的析取已成立。否则，对于任意 $a\in D_v$，在当前世界 $v$ 用全称前件得到 $v\Vdash_{\eta[x\mapsto a]} A\vee B$。因 $A$ 不依赖 $x$，第一项仍不迫真，故 $v\Vdash_{\eta[x\mapsto a]}B$。再任取 $z\ge v$、$a\in D_z$；由于 $D_z=D_v$，已经在 $v$ 检查过该对象，持久性使 $B$ 在 $z$ 也迫真。于是 $v\Vdash_\eta\forall x B$，得所需结论。

反过来，若某个 $z\ge w$ 有 $D_z\supsetneq D_w$，使用一个零元关系符号 $Q$ 与一个一元关系符号 $P$。在整个框架中令
$$
Q_v\text{ 迫真 }\Longleftrightarrow D_v\setminus D_w\ne\varnothing,\qquad
P_v=D_v\cap D_w.
$$
两条解释均持久：新对象不会消失，已在 $P$ 中的旧对象会保留。对任意 $v\ge w$，若 $D_v=D_w$，则每个 $a\in D_v$ 在 $v$ 迫真 $P$；否则 $v$ 迫真 $Q$。所以 $w\Vdash\forall x(Q\vee P(x))$。但 $w\nVdash Q$，而在 $z$ 拿一个新对象即可见 $w\nVdash\forall x P(x)$。根自身已否证蕴涵，模式不有效。

反向分配 $\bigl(A\vee\forall x B\bigr)\to\forall x(A\vee B)$ 对任意扩域都有效：一旦 $A$ 迫真，在未来各对象处仍迫真，且 $x$ 不自由于 $A$；另一种情形则已承诺各未来对象的 $B$。真正用到固定域的只是式（7.1）这个方向。这一公式族也称常域公理；相关逻辑的更一般语义背景可参阅 [*A logic stronger than intuitionism*](https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/abs/logic-stronger-than-intuitionism1/9114EF7E8D13A1C4FD2CF7030527DF66)。这里证明的是给定论域框架上的有效性对应，而不是某个额外公理系统的完备性。

## 7.2 双重否定表示可以再等一等

由 $\neg A=A\to\bot$，在任意固定赋值下有
$$
w\Vdash_\eta\neg A\ \Longleftrightarrow\
  \text{没有 }v\ge w\text{ 迫真 }A,\qquad
w\Vdash_\eta\neg\neg A\ \Longleftrightarrow\
  \text{每个 }v\ge w\text{ 都有某个 }z\ge v\text{ 迫真 }A .
\tag{7.2}
$$
第二式只是把第一式应用于 $\neg A$：要求没有后续世界阻断 $A$ 在更后世界迫真的可能。它不是对当前世界按两次二值取反。

讨论**双重否定移位**（DNS）公式
$$
\mathrm{DNS}(A,x)=(\forall x\,\neg\neg A)\to\neg\neg\forall x A .
\tag{7.3}
$$
其反向蕴涵在任意扩域模型都有效。实际地，若 $u\Vdash_\eta\neg\neg\forall x A$，对任意 $v\ge u$、$a\in D_v$，还须证明 $v\Vdash_{\eta[x\mapsto a]}\neg\neg A$。从任意 $y\ge v$ 继续，已知有某个 $z\ge y$ 迫真 $\forall x A$；$a$ 在 $D_z$，所以那里也迫真该 $A$ 实例。用式（7.2）和全称从句便得到反向结论。正向需要在等待以后，让全部对象的检查一起通过，不能只给每个对象各自找一个不同的时刻。

**命题 7.3（有限共同域上的 DNS）。** 若 $w$ 的上锥共享同一个有限非空域 $D$，则在 $w$ 有效地迫真式（7.3）。

**证明。** 任取 $u\ge w$，使 $u\Vdash_\eta\forall x\,\neg\neg A$。要证 $u\Vdash_\eta\neg\neg\forall x A$，从任意 $v_0\ge u$ 出发。列出 $D=\{a_1,\ldots,a_m\}$。对 $a_1$，由式（7.2）可找到 $v_1\ge v_0$ 迫真 $A$ 在 $x=a_1$ 的实例。取 $a_2$ 时从 $v_1$ 开始，同样取 $v_2\ge v_1$，且由持久性 $a_1$ 的实例仍迫真。依次做完有限步，在 $v_m$ 处所有 $a_j$ 的实例都迫真。此后没有新对象，且已迫真的实例会保留，因此 $v_m\Vdash_\eta\forall x A$。任意 $v_0$ 都有这样的延长，所求由式（7.2）成立。

## 7.3 两个不能一直等下去的模型

**例题 7.4（无限固定域仍会失败）。** 取按通常次序排列的世界 $n\in\mathbb N$，各点域均为 $\mathbb N$，令 $P_n=\{0,1,\ldots,n-1\}$（$n=0$ 时为空）。对任意对象 $a$ 与世界 $n$，从 $n$ 开始总能走到大于 $a$ 的世界，使 $P(a)$ 迫真。因此每个世界都迫真 $\forall x\neg\neg P(x)$。但在每个 $n$，对象 $n$ 尚不满足 $P$，因此没有一个世界迫真 $\forall xP(x)$。每个点都迫真它的否定，且不迫真它的双重否定，故 DNS 在根失败。反之 CD 在这个模型的框架和域上有效，因为域从未改变。

把同样的世界和谓词保留，只将域改为 $D_n=\{0,\ldots,n\}$。解释仍有效：每处的 $P_n$ 是其域的子集，并向后保留。每个当前或未来对象仍能在再后一个世界满足 $P$，故根依旧迫真 $\forall x\neg\neg P(x)$；然而任一世界的最新对象 $n$ 尚不满足 $P$，根仍不迫真 $\neg\neg\forall xP(x)$。这次各点的域都是**有限**的，失败来自沿链不断增加新对象。命题 7.3 要的是共享同一有限域，不是每个点各自有限。

还有另一条足够条件，不需要域固定或有限：

**命题 7.5（能走到极大世界时）。** 假设 $w$ 上方的每个点都有一个极大扩张，即对每个 $v\ge w$，有 $z\ge v$ 且 $z$ 没有严格后续。则式（7.3）在 $w$ 有效，不论各点的论域如何扩张。

**证明。** 任取 $u\ge w$ 并设 $u\Vdash_\eta\forall x\,\neg\neg A$。对于任意 $v\ge u$，按假设取极大扩张 $z\ge v$。对每个 $a\in D_z$，全称前件给 $z\Vdash_{\eta[x\mapsto a]}\neg\neg A$；因为 $z$ 只有自己作为后续，式（7.2）使它等同于 $z\Vdash_{\eta[x\mapsto a]}A$。因而 $z\Vdash_\eta\forall x A$。对任意 $v$ 可找到这样一个 $z$，式（7.2）就给出 $u\Vdash_\eta\neg\neg\forall x A$。每个有限偏序都满足这里的极大扩张条件，但有限框架中的扩域仍可能让 CD 无效。

所以 CD 检查的是对象集合是否增加，DNS 的上述两种正面结果则分别利用可依次检查的有限名单，或能让局部双重否定当场兑现的极大世界。这些是显示语义差异的条件和反例，并未把任意扩域框架的 DNS 有效性全部分类。

## 习题

[查看本章题解](SOLUTIONS.md#第七章)

<div data-mb-exercise="ch07-ex01">

**练习 7.1**　在二点链 $w<v$ 上取 $D_w=\{a\},D_v=\{a,b\}$，$P_w=P_v=\{a\}$，零元 $Q$ 只在 $v$ 迫真。逐点计算 $\forall x(Q\vee P(x))$、$Q$、$\forall xP(x)$ 和 $\mathrm{CD}(Q,P(x),x)$，并简要说明同时适用哪个 DNS 正面结论。

</div>

<div data-mb-exercise="ch07-ex02">

**练习 7.2**　把可比的两个不同世界连一条无向边。证明 CD 在整个有域框架中有效，当且仅当论域在这个无向图的每个连通分量上恒定。给出全框架论域不全一样而 CD 仍有效的例子；再解释一个所有世界都有其作前驱的根会改变什么。

</div>

<div data-mb-exercise="ch07-ex03">

**练习 7.3**　用语义证明 $\exists x\,\neg\neg A\to\neg\neg\exists x A$ 在扩域模型中有效。再用固定二元素域和二分叉证明，反向蕴涵仍可能失败。

</div>

<div data-mb-exercise="ch07-ex04">

**练习 7.4**　证明在固定有限域模型，若 $w\Vdash_\eta\forall x\,\neg\neg A$，则任意后续都有一个再后续，同时迫真这一有限域内各对象的 $A$ 实例。为什么这并不意味着这个再后续可以预先选定、独立于从哪个后续世界出发？

</div>

<div data-mb-exercise="ch07-ex05">

**练习 7.5**　在例题 7.4 的无限固定域模型中，证明每个固定对象的 $P(a)\vee\neg P(a)$ 都有一个之后永久迫真的阶段，但每个世界都不迫真 $\forall x(P(x)\vee\neg P(x))$，甚至都迫真这个全称句的否定。

</div>
