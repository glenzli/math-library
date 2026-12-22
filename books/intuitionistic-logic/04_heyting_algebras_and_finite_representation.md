# 第四章　Heyting 代数与有限偏序表示

在两个世界 $r<t$ 中，命题的迫真集合只有三种可能：$\varnothing$、$\{t\}$、$\{r,t\}$。把 $\{t\}$ 当成中间值，则合取取较小者，析取取较大者。但把这一中间值取普通集合补，得到的是 $\{r\}$，它并不是可用的迫真集合。本章要找的是一种在这些真值之间运算的方式：保留原来关于蕴涵的计算，又不把否定误作集合补。

## 4.1 用不等式确定蕴涵

**定义 4.1（Heyting 代数）。** 有界格是一个偏序集，其中任意两个元素都有最大下界 $a\wedge b$ 和最小上界 $a\vee b$，并且整个格有最小元 $0$ 和最大元 $1$。它称为 Heyting 代数，如果对任意 $a,b$，使 $z\wedge a\le b$ 成立的 $z$ 有最大元，记作 $a\Rightarrow b$。等价地，这个元满足
$$
z\le a\Rightarrow b\quad\Longleftrightarrow\quad z\wedge a\le b
\quad\text{对每个 }z\text{ 成立}.
$$
从最大元性质向右得到蕴涵，使用的是 $\wedge$ 对每一变元单调；从右向左直接用最大元性质。称 $a\Rightarrow0$ 为 $a$ 的伪补，记作 $\neg a$。允许只有一个元素的格，此时 $0=1$。

若 $a$ 表示一个前提、$b$ 表示结论，那么 $a\Rightarrow b$ 是最大的、可以和 $a$ 一起保证 $b$ 的真值。它由不等式确定，而不由补集确定。

**命题 4.2（基本恒等式与分配律）。** 在 Heyting 代数中，$a\Rightarrow b=1$ 当且仅当 $a\le b$。并且 $a\wedge\neg a=0$、$a\le\neg\neg a$，以及
$$
a\wedge(b\vee c)=(a\wedge b)\vee(a\wedge c).
$$

**证明。** 在定义 4.1 的等价式中取 $z=1$，利用 $1\wedge a=a$ 即得第一结论。取 $b=0$ 且 $z=\neg a$ 得 $a\wedge\neg a\le0$，所以相等；把这个等式代回定义，便有 $a\le(\neg a)\Rightarrow0=\neg\neg a$。

令 $d=(a\wedge b)\vee(a\wedge c)$。由 $a\wedge b\le d$ 和 $a\wedge c\le d$ 得 $b,c\le a\Rightarrow d$，所以 $b\vee c\le a\Rightarrow d$，即 $a\wedge(b\vee c)\le d$。反向由 $b,c\le b\vee c$ 与合取的单调性，再取并得到。由这一分配律也可推出对偶形式：将 $(a\vee b)\wedge(a\vee c)$ 用上式沿两边拆开并用吸收律化简，即为 $a\vee(b\wedge c)$。$\square$

**例题 4.3（全序上的蕴涵）。** 若有界格是全序，则 $\wedge$、$\vee$ 分别是最小值与最大值；其蕴涵必为
$$
a\Rightarrow b=
\begin{cases}
1,& a\le b,\\
b,& b<a.
\end{cases}
$$
当 $a\le b$ 时每个 $z$ 都使 $z\wedge a\le b$。当 $b<a$ 时，所有 $z\le b$ 都可用，所有 $z>b$ 都使 $\min(z,a)>b$，所以最大可用值就是 $b$。这也证明任意有界全序都给出 Heyting 代数，不需要全序有限。

在三元链 $0<c<1$ 中，$\neg c=0$，$\neg\neg c=1$。于是 $c\vee\neg c=c<1$，而 $(\neg\neg c)\Rightarrow c=c<1$。不满足排中和双重否定消去并不妨碍定义 4.1 的运算存在。

## 4.2 迫真集合就是代数真值

对偏序 $P$，记 $\operatorname{Up}(P)$ 为所有向上闭子集组成的集合，按包含关系排序。于是 $U\wedge V=U\cap V$、$U\vee V=U\cup V$，$0=\varnothing$、$1=P$。写 $\uparrow w=\{v\in P:w\le v\}$。

**命题 4.4（向上闭集的蕴涵）。** 对 $U,V\in\operatorname{Up}(P)$ 定义
$$
U\Rightarrow V=\{w\in P:\uparrow w\cap U\subseteq V\}.
$$
这使 $\operatorname{Up}(P)$ 成为 Heyting 代数。若 $P$ 是一个 Kripke 模型的世界偏序，用同样的原子赋值在该代数中计算，则任意公式 $C$ 的值恰是迫真 $C$ 的世界集合。

**证明。** 若 $w\le v$，则 $\uparrow v\subseteq\uparrow w$，所以右边定义的集合向上闭。若 $T\subseteq U\Rightarrow V$，且 $w\in T\cap U$，由于 $w\in\uparrow w$，定义给出 $w\in V$。反过来，设 $T\cap U\subseteq V$ 且 $w\in T$。每个在 $\uparrow w\cap U$ 中的点，由 $T$ 向上闭，也在 $T$ 中，因而在 $V$ 中。于是 $T\subseteq U\Rightarrow V$。这正是定义 4.1 的等价式。

给每个原子一个 $\operatorname{Up}(P)$ 中的元素后，每个公式的值由递归计算：$\bot$ 为 $0$，$\wedge,\vee$ 用交与并，$\to$ 用刚写出的 $\Rightarrow$。按公式结构归纳：原子赋值是同一份，$\bot$ 对应空集，交、并对应合取和析取的迫真；对蕴涵，结果属于该真值集合的条件正是所有后续若迫真前件便迫真后件。因而整个递归与定义 1.2 的迫真计算逐项一致。$\square$

**定理 4.5（代数可靠性与有限反例）。** 对可数命题语言中的有限公式集 $\Gamma$，以下条件等价：

1. $\Gamma\vdash C$；
2. 每个 Heyting 代数、每个赋值 $\nu$ 都满足 $\bigwedge_{A\in\Gamma}\nu(A)\le\nu(C)$；
3. 条件 2 只对有限 Heyting 代数要求成立。

赋值从命题字母开始，按命题 4.4 所用的运算延伸到公式；空合取为 $1$。

**证明。** 从 1 到 2，按定义 2.1 的推导树对有限上下文归纳。记 $h=\bigwedge_{A\in\Gamma}\nu(A)$，$a,b,c$ 分别为待考察公式 $A,B,C$ 的值。在假设规则中，$h$ 低于每个取交的项。合取引入和消去用最大下界性质；析取引入用 $a,b\le a\vee b$；$\bot$ 消去用 $0\le c$。蕴涵引入把 $h\wedge a\le b$ 改写为 $h\le a\Rightarrow b$。蕴涵消去中，若 $h\le a$ 且 $h\le a\Rightarrow b$，则 $h\wedge a=h$ 而 $h\wedge a\le b$。对析取消去，三个前提给出
$$
h\le a\vee b,\qquad h\wedge a\le c,\qquad h\wedge b\le c .
$$
于是 $h=h\wedge(a\vee b)=(h\wedge a)\vee(h\wedge b)\le c$，其中等式用命题 4.2。临时假设已经在 $\Gamma$ 中时，重新取交不改变 $h$，因而也包括这个情形。由规则形式，从有限结论上下文向前到达的各个上下文也有限，以上归纳有效。

从 2 到 3 是限制代数范围。为证 3 到 1，若 $\Gamma\not\vdash C$，推论 3.9 给出某个有限 Kripke 反模型，在某处迫真每个 $A\in\Gamma$ 却不迫真 $C$。命题 4.4 的向上闭集代数是有限的；该世界属于假设取交得到的集合，却不属于结论集合，所以所需不等式不成立。$\square$

## 4.3 从有限代数追溯世界偏序

上面的构造从世界得到真值。对有限 Heyting 代数，可以反过来把真值拆为一些基本元素，从而恢复一套世界。这里不把任意真值当作世界，因为某个复合真值可能是更小真值的并。

**定义 4.6（并不可约元）。** 格中的 $j$ 称为并不可约元，若 $j\ne0$，且 $j=x\vee y$ 必推出 $j=x$ 或 $j=y$。记所有此类元素的集合为 $J(H)$。

**定理 4.7（有限 Heyting 代数的偏序表示）。** 设 $H$ 为有限 Heyting 代数。用与 $H$ 相反的次序给 $J(H)$ 排序，即定义 $j\preceq k$ 当且仅当 $k\le_H j$，所得偏序记为 $P$。则
$$
\Phi(h)=\{j\in J(H):j\le_H h\}
$$
给出 $H$ 到 $\operatorname{Up}(P)$ 的同构，保持 $0,1,\wedge,\vee,\Rightarrow$。

**证明。** 首先，若 $j\in J(H)$ 且 $j\le x\vee y$，分配律给
$$
j=j\wedge(x\vee y)=(j\wedge x)\vee(j\wedge y).
$$
由并不可约性，$j=j\wedge x$ 或 $j=j\wedge y$，所以 $j\le x$ 或 $j\le y$。归纳可得：若 $j$ 低于一个有限并，它就低于并中的至少一项；空并为 $0$，没有非零 $j$ 低于它。

其次，每个 $h$ 是它下方所有并不可约元的并。对严格低于 $h$ 的元素数作归纳。$h=0$ 用空并；$h$ 不可约时并中含有自身。否则 $h=x\vee y$ 且 $x,y<h$，先分别分解 $x,y$，再合并；每个所得不可约元都低于 $h$，而所有低于 $h$ 的不可约元的并也不会超过 $h$。这里用到有限性，保证归纳参数严格减小。

$\Phi(h)$ 在 $H$ 的原次序下向下闭，所以在 $P$ 中向上闭。$\Phi$ 保序，且若 $\Phi(h)\subseteq\Phi(k)$，由上述分解可知 $h\le k$，所以也反映次序。对 $U\in\operatorname{Up}(P)$，取 $h=\bigvee U$（在 $H$ 中取并）。每个 $j\in U$ 都满足 $j\le h$。若 $j\in\Phi(h)$，则 $j$ 低于某个 $u\in U$，由 $U$ 在原次序下向下闭可知 $j\in U$；若 $U$ 为空则 $h=0$，双方都空。这证明 $\Phi$ 满射。由次序同构，$\Phi$ 保持最小元、最大元和二元最大下界、最小上界。它也保持蕴涵，因为保持次序和 $\wedge$ 就保持使 $z\wedge a\le b$ 的条件，且最大元唯一。$\square$

若 $H$ 只有一个元素，$J(H)$ 为空，而空偏序的向上闭集代数仍有一个元素。这只用于代数表示；取 Kripke 反模型时世界集仍非空。更一般的代数与 Kripke 语义的比较见 [Melvin Fitting，《Intuitionistic Logic, Model Theory and Forcing》第 1 章 §§5–6](https://www.cs.cornell.edu/courses/cs4860/2018fa/lectures/Fitting_CH1.pdf#page=5)。下一章将让偏序满足额外形状条件，考察究竟新增了哪些可证公式。

## 习题

[查看本章题解](SOLUTIONS.md#第四章)

<div data-mb-exercise="ch04-ex01">

**练习 4.1。** 在四元链 $0<a<b<1$ 中，令 $p,q$ 的值分别为 $b,a$。计算 $p\to q$、$(p\to q)\to q$、$q\to p$、$\neg\neg q$ 和 $\neg\neg q\to q$ 的值。哪些达到 $1$？比较这次计算中的后件 $q$ 与最大的容许真值。

</div>

<div data-mb-exercise="ch04-ex02">

**练习 4.2。** 令 $P=\{r,a,b\}$，仅有严格比较 $r<a,r<b$。取 $U=\{a\}$、$V=\{b\}$。求 $\neg U$、$\neg V$、$\neg\neg U$、$U\Rightarrow V$。据此比较 $\neg(U\cap V)$ 与 $(\neg U)\cup(\neg V)$，指出普通补集公式在哪一点不再成立。

</div>

<div data-mb-exercise="ch04-ex03">

**练习 4.3。** 仅使用定义 4.1 的等价式和格运算，证明
$$
(a\wedge b)\Rightarrow c=a\Rightarrow(b\Rightarrow c).
$$
再证明蕴涵的第一变元反单调、第二变元单调，并举一个二元链中的例子说明第一变元并不单调。

</div>

<div data-mb-exercise="ch04-ex04">

**练习 4.4。** 证明任一有限有界分配格可赋予唯一的 Heyting 蕴涵：考虑所有满足 $z\wedge a\le b$ 的 $z$ 的并。再取五元格 $\{0,a,b,c,1\}$，其中 $a,b,c$ 两两不可比且都严格在 $0,1$ 之间，证明在该格中 $a\Rightarrow0$ 不存在。

</div>

<div data-mb-exercise="ch04-ex05">

**练习 4.5。** 令 $H=\{0,1\}\times\{0,c,1\}$（$0<c<1$），按逐坐标次序排列。说明逐坐标运算使它成为 Heyting 代数。找出所有并不可约元，画出其反序偏序，并将 $(1,0)\Rightarrow(0,c)$ 在代数和向上闭集两种表示中各算一次。

</div>
