# 第十一章　逼近关系与 Scott 拓扑

一批有限名单逐步补全，可能没有任何一份等于最终名单。但要查“甲、乙两人是否都在”，只要两人最终在名单上，就会有某一阶段已经同时写上两人；查“全体是否到齐”就未必。第九章用紧元描述第一类情况。本章把问题从“这个元素能否及时出现”推广到“为了接近 $x$，哪项较弱的信息 $a$ 一定能提前出现”，再把这样的检查条件变成拓扑。

## 11.1　怎样量化“某一步已经够了”

**定义 11.1（有向完备与逼近关系）。** 仍约定有向集非空，任意两项在集合中有共同上界。每个有向子集都有上确界的偏序集称为**有向完备偏序集**，简称 dcpo。不要求任意两个元素可并，也不要求有底元。对 dcpo $D$ 中的 $a,x$，定义
$$
a\ll x
\quad\Longleftrightarrow\quad
\forall E\subseteq D\text{ 有向},\
x\le\bigvee E\ \Longrightarrow\ \exists e\in E,\ a\le e .
$$
读作“$a$ 远小于 $x$”，也称 $a$ 是 $x$ 的一个逼近元。若 $a\ll a$，称 $a$ 为紧元，与第九章在完备格中的定义一致。

取 $E=\{x\}$ 可知 $a\ll x$ 蕴含 $a\le x$。若 $a'\le a\ll x\le x'$，则 $a'\ll x'$：对覆盖 $x'$ 的有向上确界，原条件找出的那项也盖住 $a'$。特别地，若有底元，则它远小于每个元素；这里用到了有向集非空。

**例题 11.2（实区间里的余量）。** 对通常序排列的 $[0,1]$，
$$
a\ll x\quad\Longleftrightarrow\quad a=0\text{ 或 }a<x.
$$
$0$ 的情况由底元性质得到。若 $a<x\le\sup E$ 而每个 $e\in E$ 都小于 $a$，则 $a$ 是 $E$ 的上界，矛盾。反之若 $a=x>0$，递增列 $a(1-1/n)$（$n\ge 1$）的上确界为 $a$，却无一项达到 $a$。$a>x$ 则已由单点检验排除。

**定义 11.3（连续与代数）。** 写 $B_x=\{a:a\ll x\}$。若对每个 $x$，$B_x$ 都有向且 $\bigvee B_x=x$，称 $D$ 为**连续 dcpo**。若每个 $x$ 下方的紧元构成有向集且以上确界恢复 $x$，称 $D$ 为**代数 dcpo**。相应地，满足连续性条件的完备格称为连续格。完备格里的代数性与定义 9.2 一致。

**命题 11.4（代数情形只需检查紧元）。** 若 $D$ 代数，则它连续，并且
$$
a\ll x\quad\Longleftrightarrow\quad
\text{存在紧元 }k\text{ 满足 }a\le k\le x.
$$

**证明。** 以 $x$ 下方的紧元族作为 $a\ll x$ 的测试有向集，得到所需的 $k$；逆向由 $a\le k\ll k\le x$ 得到。因而 $B_x$ 包含全部这些紧元，且每项都被其中一项从上方控制。给定 $B_x$ 中的两项，找对应紧元并在紧元族中找共同上界，就得 $B_x$ 有向。$B_x$ 被 $x$ 控制，却已含一个以上确界恢复 $x$ 的子族，故 $\bigvee B_x=x$。$\square$

反向不成立：$[0,1]$ 对 $x>0$ 有 $B_x=[0,x)$，其上确界为 $x$；$B_0=\{0\}$。但由例题 11.2，只有 $0$ 紧。连续性允许有进度的近似，而不要求有“做完就算完成”的非零紧元。

## 11.2　在两个逼近层次之间再插一层

**定理 11.5（插值）。** 在连续 dcpo 中，若 $a\ll x$，则存在 $b$ 满足 $a\ll b\ll x$。

**证明。** 固定 $x$ 并令 $E=\bigcup_{t\in B_x}B_t$。它非空，因为 $B_x$ 非空，每个 $B_t$ 也非空。若 $u\in B_s$、$v\in B_t$ 且 $s,t\in B_x$，先取 $r\in B_x$ 盖住 $s,t$；由逼近关系的单调性，$u,v\in B_r$。再取 $B_r$ 中的共同上界，证明 $E$ 有向。$E$ 的每项都不超过 $x$；而 $E$ 的任何上界都至少是每个 $B_t$ 的上界，因此至少是每个 $t=\bigvee B_t$ 的上界，最后不小于 $x=\bigvee B_x$。所以 $\bigvee E=x$。由 $a\ll x$，有 $e\in E$ 满足 $a\le e$。按 $E$ 的定义，存在 $b\ll x$ 使 $e\ll b$，从而 $a\ll b\ll x$。$\square$

这个证明不依赖可数序列，也不能以“取中点”替代。连续性同时用在顶层 $x$ 和每个中间逼近元；正是这样才在两层逼近元的并里保持有向性。

## 11.3　在有限阶段就能发现的开条件

**定义 11.6（Scott 开集）。** 对 dcpo $D$，若 $U\subseteq D$ 上闭，且每当有向集 $E$ 满足 $\bigvee E\in U$ 时已有 $E\cap U\ne\varnothing$，则称 $U$ 为 Scott 开集。这些集合形成 Scott 拓扑：空集、全空间和任意并满足条件；对两个开集的交，若分别找到 $E$ 中命中它们的点，由有向性再找一个盖住两者的点，它同时命中两个上集。反复取交得到有限交。

在任意 dcpo 中，$\downarrow y=\{z:z\le y\}$ 是 Scott 闭集：它下闭，而且 $E\subseteq\downarrow y$ 时有 $\bigvee E\le y$。等价地，其补集上闭且总能在有向族中及时发现。于是
$$
x\le y
\quad\Longleftrightarrow\quad
\text{每个含 }x\text{ 的 Scott 开集也含 }y.
$$
正向来自上闭性，逆向用 $D\setminus\downarrow y$ 见证。这写出了 Scott 拓扑的特化序，也说明它能区分不同的点；它通常不是 Hausdorff，例如当 $x<y$ 时，$x$ 的任何开邻域都含 $y$。

**定理 11.7（连续情形的开基）。** 若 $D$ 连续，则
$$
U_a=\{x:a\ll x\},\qquad a\in D,
$$
都是 Scott 开的，并构成一组开基。

**证明。** 上闭性由逼近关系的单调性得到。若 $a\ll\bigvee E$，由插值取 $a\ll b\ll\bigvee E$，再取 $e\in E$ 满足 $b\le e$，得 $a\ll e$，因此 $U_a$ 开。现在令 $U$ 为 Scott 开、$x\in U$。用有向集 $B_x$ 检验，因 $\bigvee B_x=x$，存在 $b\in U\cap B_x$。于是 $x\in U_b\subseteq\uparrow b\subseteq U$。这正是开基的要求。$\square$

对 $\mathcal P(S)$ 的包含序，$A\ll B$ 当且仅当 $A$ 是 $B$ 的有限子集。若 $A$ 有限且 $A\subseteq B\subseteq\bigcup E$，逐点找到 $E$ 中容纳它的项，再用有向性合成一项；空集直接任选一项。反向用 $B$ 的全体有限子集作为测试族，其并集为 $B$。因此一个开基条件是“结果中已经包含指定的有限集合”。若 $s\in S$，“结果不含 $s$”不随信息增加而保持；若 $K\subseteq S$ 无限，“结果含有整个 $K$”又不能在 $K$ 的有限子集构成的有向族中提前发现。两种条件都不是 Scott 开的。

## 11.4　连续映射为何必须保留有向上确界

**定理 11.8（Scott 连续性的两种判据）。** 设 $D,E$ 为 dcpo，给它们 Scott 拓扑。函数 $f:D\to E$ 连续，当且仅当 $f$ 保序且对每个有向集 $A\subseteq D$，
$$
f(\bigvee A)=\bigvee f[A].
$$
这里的结论不要求 $D,E$ 是连续 dcpo。

**证明。** 若满足右侧条件，保序保证 $f[A]$ 有向，也保证开集的原像上闭。若 $f(\bigvee A)$ 属于一个 Scott 开集 $V$，由等式和 $V$ 的开性，$f[A]$ 有一项在 $V$ 中；即 $A$ 命中 $f^{-1}(V)$。所以原像开。

反过来，设 $f$ 连续。若 $x\le y$，任何含 $f(x)$ 的 Scott 开集，其原像含 $x$，故也含 $y$。由特化序公式，$f(x)\le f(y)$。对有向集 $A$，令 $s=\bigvee A$、$t=\bigvee f[A]$；由保序得 $t\le f(s)$。若 $f(s)\nleq t$，则 $E\setminus\downarrow t$ 是含 $f(s)$ 的开集，但不含任何 $f(a)$，$a\in A$。其原像会含 $s$ 却不命中 $A$，矛盾。故 $f(s)=t$。$\square$

例如在 $\mathcal P(\mathbb N)$ 上，令 $f(A)=1$ 当且仅当 $A=\mathbb N$，否则为 $0$。它保序，但每个有限首段判为 $0$，首段的有向并却判为 $1$，并不连续。在二点链上，$\{1\}$ 是 Scott 开集；它的原像 $\{\mathbb N\}$ 恰好缺少可提前检查的有限条件。关于逼近与 Scott 拓扑的经典处理，可参阅 [Abramsky 与 Jung 的《Domain Theory》](https://www.cs.bham.ac.uk/~axj/pub/papers/handy1.pdf) 第 2 章。

## 习题

[查看本章题解](SOLUTIONS.md#第十一章)

<div data-mb-exercise="ch11-ex01">

**练习 11.1。** 证明有限偏序集都是代数 dcpo，并且它们的 Scott 开集恰是全部上集。判断有限偏序集的 Scott 拓扑何时为 Hausdorff，并给出理由。

</div>

<div data-mb-exercise="ch11-ex02">

**练习 11.2。** 写出通常序 $[0,1]$ 的所有 Scott 开集。对 $0<t\le 1$，分别判断 $x\mapsto\mathbf 1_{\{x>t\}}$ 与 $x\mapsto\mathbf 1_{\{x\ge t\}}$ 到二点链的 Scott 连续性。包含 $t=1$ 的边界。

</div>

<div data-mb-exercise="ch11-ex03">

**练习 11.3。** 取两条互不可比的递增链 $a_1<a_2<\cdots$ 与 $b_1<b_2<\cdots$，另放共同底元 $0$、顶元 $1$；除这些及传递得到的比较外没有别的。证明它是完备格，却不是连续格，并判定哪些 $u$ 满足 $u\ll 1$。

</div>

<div data-mb-exercise="ch11-ex04">

**练习 11.4。** 给两个 dcpo $D,E$ 的乘积逐坐标排序，证明它是 dcpo，并且
$$
(a,b)\ll(x,y)\quad\Longleftrightarrow\quad a\ll x\text{ 且 }b\ll y.
$$
若两因子都连续，说明乘积连续，且乘积上的 Scott 拓扑等于两因子 Scott 拓扑的乘积。

</div>

<div data-mb-exercise="ch11-ex05">

**练习 11.5。** 给定任意集合 $S,T$，证明 Scott 连续的 $f:\mathcal P(S)\to\mathcal P(T)$ 与保序的 $\phi:\operatorname{Fin}(S)\to\mathcal P(T)$ 一一对应，关系为
$$
f(A)=\bigcup_{\substack{F\subseteq A\\F\text{ 有限}}}\phi(F).
$$
说明是否要求 $\phi(\varnothing)=\varnothing$；再构造一个 Scott 连续却不保持二元并的 $f$。

</div>
