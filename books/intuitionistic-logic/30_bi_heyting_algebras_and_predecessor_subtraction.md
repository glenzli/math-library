# 第三十章　蕴涵问将来，余蕴涵问已经发生过什么

在 Kripke 框架的一个世界里检查 $A\to B$，要巡视它之上的所有世界，看以后会不会出现 $A$ 成立而 $B$ 不成立的见证。反过来，如果真想表达「有一个此前的世界满足 $A$ 而不满足 $B$」，直接用集合差还不够，因为真值必须随世界向上持续。本章先把这个过去见证写成新的格运算，再指出为什么有限性有用，以及它在什么情况下与通常的集合差重合。

## 30.1 两个不同方向的最优解

在有界分配格 $H$ 中，Heyting 蕴涵 $a\to b$ 是使 $a\wedge x\le b$ 成立的最大 $x$。这里再定义**余蕴涵**（也叫 Heyting 减法）$a\mathbin{\backslash_{\mathrm c}}b$：它是使 $a\le b\vee y$ 成立的最小 $y$。两个伴随关系分别为
$$
 x\le a\to b\quad\Longleftrightarrow\quad a\wedge x\le b,\qquad
 a\mathbin{\backslash_{\mathrm c}}b\le y\quad\Longleftrightarrow\quad a\le b\vee y.
 \tag{30.1}
$$
同时拥有两种运算的有界分配格称为双 Heyting 代数。右侧约束中固定的是 $a,b$；随 $x,y$ 变化的是所求的界，约束的方向不一样。

**命题 30.1。** 每个有限分配格都有这两种运算。若底层是布尔代数，则 $a\mathbin{\backslash_{\mathrm c}}b=a\wedge\neg b$。

**证明。** 固定 $a,b$。令 $S=\{x:a\wedge x\le b\}$，包含 $0$ 且有限。由分配律，$a\wedge\bigvee S=\bigvee_{x\in S}(a\wedge x)\le b$，故 $\bigvee S$ 就是最大解。令 $T=\{y:a\le b\vee y\}$，包含 $1$ 且有限；对偶分配律给 $b\vee\bigwedge T=\bigwedge_{y\in T}(b\vee y)\ge a$，故 $\bigwedge T$ 是最小解。若有布尔补元，则 $a\le b\vee y$ 蕴涵 $a\wedge\neg b\le y$；反向用 $a=(a\wedge b)\vee(a\wedge\neg b)$ 即可。$\square$

有限性不是可随意去掉的细节。实数轴的全部开集按包含是 Heyting 代数：对开集 $U,V$，蕴涵可取 $\operatorname{int}((\mathbb R\setminus U)\cup V)$。但不是每个余蕴涵都存在。例如 $a=\mathbb R$、$b=\mathbb R\setminus\{0\}$，要让 $a\subseteq b\cup y$，只需 $y$ 是包含 $0$ 的开集。这些开集没有一个最小的：所有 $(-1/n,1/n)$ 的交只剩 $\{0\}$，而它并不开。

## 30.2 在上集真值中读两种世界见证

令 $P$ 为有限偏序，真值取为它的上集，交并取集合交并。对任意子集 $S\subseteq P$，令 $\uparrow S=\{x\in P:\exists s\in S,\ s\le x\}$、$\downarrow S=\{x\in P:\exists s\in S,\ x\le s\}$。对两个上集 $U,V$ 有
$$
 U\to V=P\setminus\downarrow(U\setminus V),\qquad
 U\mathbin{\backslash_{\mathrm c}}V=\uparrow(U\setminus V).
 \tag{30.2}
$$

**证明。** 上集 $W$ 若满足 $U\cap W\subseteq V$，那么它与 $U\setminus V$ 不交；因此它与 $\downarrow(U\setminus V)$ 也不交，因为否则 $W$ 向上封闭会把某个坏点包含进来。反过来，避开 $\downarrow(U\setminus V)$ 的上集当然满足要求，所以补集本身是最大选择。余蕴涵的条件 $U\subseteq V\cup W$ 等价于 $U\setminus V\subseteq W$；最小的此类上集就是其向上闭包。$\square$

于是固定当前世界 $w\in P$，逻辑式 $\alpha\to\beta$ 的真值要检查**每个** $v\ge w$ 是否在 $\alpha$ 真时也在 $\beta$ 真；$\alpha\mathbin{\backslash_{\mathrm c}}\beta$ 则只需要**一个** $v\le w$，让 $\alpha$ 真且 $\beta$ 假。两者都把 $w$ 本身算进搜索范围，却不能把 $\le$、$\ge$ 或存在、全称互换。

例如三点链 $0<1<2$ 中取 $U=\{1,2\}$、$V=\{2\}$。普通差 $U\setminus V=\{1\}$ 不是上集。它的向上闭包是 $\{1,2\}$，故余蕴涵在最上面的世界 $2$ 仍为真；那里虽然 $V$ 已经为真，但此前的世界 $1$ 仍是见证。通常蕴涵却只在 $\{2\}$ 上为真。

## 30.3 当前皆假与过去曾假不是同一否定

在上集代数中，通常的否定是 $\neg U=U\to\varnothing$，余否定记为 $\neg_{\mathrm c}U=P\mathbin{\backslash_{\mathrm c}}U$。由 (30.2)，两者分别是
$$
 \neg U=P\setminus\downarrow U,\qquad
 \neg_{\mathrm c} U=\uparrow(P\setminus U).
 \tag{30.3}
$$
前者在 $w$ 成立，是说没有后继世界使 $U$ 成立；后者在 $w$ 成立，是说至少有一个前驱世界不使 $U$ 成立。前者与 $U$ 的交为空，却未必并到全体；后者与 $U$ 的并为全体，却未必交为空。

**命题 30.2。** 对有限偏序 $P$，余否定在每个上集上等于布尔式补集，当且仅当 $P$ 没有两个不同的可比较点。

**证明。** 若没有这样的点，所有子集都是上集，向上闭包不改变集合，(30.3) 即普通补。若有 $x<y$，取 $U=\uparrow\{y\}$。则 $x\notin U$ 而 $x\le y$，所以 $y\in\neg_{\mathrm c}U$，同时 $y\in U$。这说明余否定与集合补不相等。$\square$

## 习题

<div data-mb-exercise="ch30-ex01">

**30.1** 在三点链 $0<1<2$ 上取 $U=\{1,2\}$、$V=\{2\}$。计算 $U\to V$、$U\mathbin{\backslash_{\mathrm c}}V$、$\neg U$ 与 $\neg_{\mathrm c}U$。指出哪一项在世界 $2$ 成立却使用了世界 $1$ 的见证。

</div>

<div data-mb-exercise="ch30-ex02">

**30.2** 在三点叉形偏序 $r<a,r<b$（$a,b$ 互不可比）中取 $U=\{a\}$、$V=\{b\}$，计算 $U\to V$、$U\mathbin{\backslash_{\mathrm c}}V$。再计算 $P\mathbin{\backslash_{\mathrm c}}(U\cup V)$，并用过去见证解释。

</div>

<div data-mb-exercise="ch30-ex03">

**30.3** 直接从 (30.1) 证明 $a\mathbin{\backslash_{\mathrm c}}b=0$ 当且仅当 $a\le b$，并证明
$$
 (a\vee c)\mathbin{\backslash_{\mathrm c}}b
 =(a\mathbin{\backslash_{\mathrm c}}b)\vee(c\mathbin{\backslash_{\mathrm c}}b),
 \qquad
 a\mathbin{\backslash_{\mathrm c}}(b\vee c)
 =(a\mathbin{\backslash_{\mathrm c}}b)\mathbin{\backslash_{\mathrm c}}c .
$$

</div>

<div data-mb-exercise="ch30-ex04">

**30.4** 在实数轴开集格中，取 $U=(-1,1)$、$V=(-1,0)\cup(0,1)$。用通常蕴涵的公式计算 $U\to V$，再证明不存在 $U\mathbin{\backslash_{\mathrm c}}V$。说明把定义域先限制在有限偏序的上集格时，哪里改变了。

</div>

<div data-mb-exercise="ch30-ex05">

**30.5** 令 $\min P$ 为有限偏序的极小元素集。对任意上集 $U$，证明 $\neg_{\mathrm c}\neg_{\mathrm c}U=\uparrow(U\cap\min P)$。在三点叉形上给一个双重余否定严格缩小真值的例子。

</div>

[查看本章题解](SOLUTIONS.md#第三十章)
