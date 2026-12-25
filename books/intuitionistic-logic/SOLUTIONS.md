# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 解答。**　按定义 1.2，$r$ 不迫真 $p,q$ 中的任何一个，$s$ 只迫真 $p$，$t$ 两个都迫真。所以 $p\wedge q$ 的迫真世界集合是 $\{t\}$，$p\vee q$ 的迫真世界集合是 $\{s,t\}$。

- $p\to q$ 的迫真世界集合是 $\{t\}$。在 $r$ 和 $s$ 都必须检查 $s$，而 $s\Vdash p$、$s\nVdash q$，所以 $s$ 是两处检查失败的见证。从 $t$ 只须查 $t$，在那里 $p,q$ 都迫真。
- $q\to p$ 的迫真世界集合是 $W$。唯一迫真前件 $q$ 的世界是 $t$，那里也迫真 $p$。因此任一世界的后续集合里都没有违反蕴涵从句的世界。
- $(p\to q)\to q$ 的迫真世界集合也是 $W$。由第一项计算，唯一迫真前件 $p\to q$ 的世界是 $t$，那里也迫真后件 $q$。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 解答。**　$\uparrow r=\{r,a,b\}$，$\uparrow a=\{a\}$，$\uparrow b=\{b\}$。按定义 1.2，$p$ 的迫真世界集合是 $\{a\}$。按命题 1.5，$\neg p$ 的迫真世界集合是 $\{b\}$：$r,a$ 的后续集合里都有迫真 $p$ 的 $a$，只有 $b$ 的后续集合里没有。

再用命题 1.5，把检查对象换成 $\neg p$。$r,b$ 的后续集合里都有迫真 $\neg p$ 的 $b$，而 $a$ 的后续集合没有这样的世界。因此 $\neg\neg p$ 的迫真世界集合是 $\{a\}$。

对于根 $r$，$a$ 确实是一个迫真 $p$ 的后续；但从另一个后续 $b$ 出发，所能检查的只有 $b$ 自己，那里不迫真 $p$。所以命题 1.7 的条件在 $r$ 不满足。至于 $p\to\neg\neg p$，根处要查 $r,a,b$：$r,b$ 不迫真前件，$a$ 迫真前件也迫真后件。由定义 1.2，$r\Vdash p\to\neg\neg p$。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 解答。**　取 $W=\{r,t\}$、$r<t$，令 $V(p)=\{r\}$，其余原子赋值为空。这个赋值不向上闭，故它不是定义 1.1 的模型；这里只按题意保留定义 1.2 的从句来计算。

原子从句给出 $r\Vdash p$ 和 $t\nVdash p$，所以迫真从 $r$ 到 $t$ 没有保留。由于 $\uparrow t=\{t\}$，其中没有世界迫真 $p$，蕴涵从句给出 $t\Vdash p\to\bot$，即 $t\Vdash\neg p$。现在 $t\in\uparrow r$，而 $t\Vdash\neg p$、$t\nVdash\bot$，所以 $r\nVdash\neg p\to\bot$，即 $r\nVdash\neg\neg p$。最后，$r\in\uparrow r$，且 $r\Vdash p$、$r\nVdash\neg\neg p$，$r$ 自己就使 $p\to\neg\neg p$ 的检查失败。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 解答。**

1. 若 $w\Vdash\neg\neg(A\wedge B)$，由命题 1.7，对任意 $v\in\uparrow w$，都有某个 $u\in\uparrow v$ 迫真 $A\wedge B$。按定义 1.2，这个 $u$ 同时迫真 $A$ 和 $B$。因此 $A,B$ 分别满足命题 1.7 在 $w$ 的条件，故 $w\Vdash\neg\neg A$ 且 $w\Vdash\neg\neg B$，所求合取迫真。

   反过来，设 $w\Vdash\neg\neg A\wedge\neg\neg B$。由定义 1.2，两个双重否定在 $w$ 都迫真。任取 $v\in\uparrow w$，先对 $A$ 用命题 1.7，找到 $u\in\uparrow v$ 使 $u\Vdash A$。由传递性，$u\in\uparrow w$，所以再对 $B$ 用命题 1.7，找到 $z\in\uparrow u$ 使 $z\Vdash B$。因为 $u\le z$，命题 1.4 保证 $z\Vdash A$；于是 $z\Vdash A\wedge B$。又因为 $v\le u\le z$，这个 $z$ 就是 $\uparrow v$ 中所需的见证。对每个 $v$ 都能这样做，故 $w\Vdash\neg\neg(A\wedge B)$。

2. 从 $w\Vdash\neg\neg A\vee\neg\neg B$ 到 $w\Vdash\neg\neg(A\vee B)$ 的方向成立。由定义 1.2，$w$ 至少迫真一个析取支。若迫真 $\neg\neg A$，则对任意 $v\in\uparrow w$，命题 1.7 给出某个 $u\in\uparrow v$ 迫真 $A$，因而也迫真 $A\vee B$。若迫真 $\neg\neg B$，则对每个 $v$ 可取迫真 $B$ 的 $u$，它同样迫真 $A\vee B$。两种情况下，命题 1.7 都给出所求结论。

   反过来的方向不成立。取 $W=\{r,a,b\}$，除自反关系外只有 $r<a,r<b$，令 $V(p)=\{a\}$、$V(q)=\{b\}$，其余原子赋值为空。$a,b$ 都是终点，所以赋值向上闭。检验 $r\Vdash\neg\neg(p\vee q)$ 时，命题 1.7 中的 $v$ 分别取 $r,a,b$，可对应选取 $u=a,a,b$；这些 $u$ 都迫真 $p\vee q$。但取 $v=b$ 时，$\uparrow b$ 中没有世界迫真 $p$，所以 $r\nVdash\neg\neg p$；取 $v=a$ 时，$\uparrow a$ 中没有世界迫真 $q$，所以 $r\nVdash\neg\neg q$。两支都不迫真，故根不迫真 $\neg\neg p\vee\neg\neg q$。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 解答。**　从任意 $v\in W$ 出发。如果当前世界 $x$ 不是终点，按定义 1.1 可选一个 $y$ 使 $x<y$，并移到 $y$。由传递性，走到的世界始终属于 $\uparrow v$，而且不会重复：若严格上升序列中有 $x_i=x_j$ 且 $i<j$，就有 $x_i<x_{i+1}\le x_j=x_i$，与反对称性矛盾。由于 $W$ 有限，最后必须停在 $\uparrow v$ 中一个没有严格后续的世界 $t$。这就是说 $\uparrow t=\{t\}$，所以 $t$ 是终点。

若 $w\Vdash\neg\neg A$，任取 $\uparrow w$ 中的终点 $t$。在命题 1.7 中取 $v=t$，得到 $\uparrow t$ 中有世界迫真 $A$。那里只有 $t$ 自己，因此 $t\Vdash A$。

反过来，假定 $\uparrow w$ 中每个终点都迫真 $A$。任取 $v\in\uparrow w$，由第一段可选一个终点 $t\in\uparrow v$。传递性给出 $t\in\uparrow w$，所以按假定有 $t\Vdash A$。对每个 $v$ 都找到了 $\uparrow v$ 中迫真 $A$ 的世界，由命题 1.7 得 $w\Vdash\neg\neg A$。

</div>


## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 解答。**　正向记 $H=p\to(q\to r)$，在 $\{H,p\wedge q\}$ 下从 $p\wedge q$ 分别取出 $p,q$。将 $H$ 用于 $p$ 得 $q\to r$，再用于 $q$ 得 $r$。用一次 $\to I$，解除为这次蕴涵添入的 $p\wedge q$，得到 $\{H\}\vdash(p\wedge q)\to r$。

反向记 $J=(p\wedge q)\to r$。先后暂许 $p,q$，在 $\{J,p,q\}$ 下用 $\wedge I$ 得 $p\wedge q$，再和 $J$ 用 $\to E$ 得 $r$。先用 $\to I$ 解除 $q$，得到 $\{J,p\}\vdash q\to r$；再解除 $p$，得到 $\{J\}\vdash p\to(q\to r)$。两次解除后 $J$ 仍是开放假设。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 解答。**　保留 $H=\neg(A\vee B)$。分别暂许 $A$ 与 $B$：在第一段，由 $A$ 用 $\vee I_1$ 得 $A\vee B$，与 $H$ 用 $\to E$ 得 $\bot$，解除 $A$ 得 $\neg A$；在另一段用 $\vee I_2$，解除 $B$ 后得 $\neg B$。再用合取引入得到 $\neg A\wedge\neg B$。

反向保留 $J=\neg A\wedge\neg B$，暂许 $A\vee B$，从 $J$ 取出两项否定。在 $\vee E$ 的第一支暂许 $A$，与 $\neg A$ 得 $\bot$；第二支暂许 $B$，与 $\neg B$ 也得 $\bot$。所以由 $A\vee B$、两支所得的同一个 $\bot$ 及 $\vee E$，得到 $\{J,A\vee B\}\vdash\bot$。最后解除 $A\vee B$，得 $\{J\}\vdash\neg(A\vee B)$。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 解答。**　取三个世界 $w,u,v$，$w<u,\ w<v$，$u,v$ 不可比。$V(p)=\{u\}$，$V(q)=\{v\}$，其他赋值为空。两个终点构成向上闭赋值。$u$ 迫真 $p$ 而不迫真 $q$，因此 $w\nVdash p\to q$；$v$ 迫真 $q$ 而不迫真 $p$，因此 $w\nVdash q\to p$。析取两支在 $w$ 都不迫真。

若 $\uparrow w$ 中任意两点可比，却仍不迫真这个析取，则一定有 $u,v\in\uparrow w$ 分别见证两个蕴涵失败，满足 $u\Vdash p,\ u\nVdash q$ 与 $v\Vdash q,\ v\nVdash p$。若 $u\le v$，则 $p$ 保留到 $v$，矛盾；若 $v\le u$，则 $q$ 保留到 $u$，也矛盾。故至少一支迫真。结论只要求从这一处 $w$ 看出去的后续可比。上述叉形模型虽非线序，在任一终点看出去却只有自己，因此两个终点都迫真这个析取。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 解答。**　在 $\Gamma$ 下先由假设规则得到 $p_0$。依次对 $p_i\to p_{i+1}$ 和已取得的 $p_i$ 用 $\to E$，重复 $n$ 次得到 $p_n$。这只用了题中列出的 $n+1$ 条假设。

若 $\Gamma_0$ 没有 $p_0$，取单世界模型，使所有 $p_i$ 都不迫真。于是每条蕴涵迫真，而 $p_n$ 不迫真。若缺的是某条 $p_j\to p_{j+1}$（$0\le j<n$），取单世界模型，使 $p_i$ 迫真当且仅当 $i\le j$，其他字母不迫真。此时 $p_0$ 为真；当 $i<j$，蕴涵两端都真；当 $i>j$，前件不真。仅缺少的第 $j$ 条失败，所以该世界迫真 $\Gamma_0$，但不迫真 $p_n$，因为 $n>j$。在任一情形都由可靠性排除 $\Gamma_0\vdash p_n$。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 解答。**　保留 $A\to B$，依次暂许 $\neg B$ 与 $A$。从 $A\to B$ 和 $A$ 得 $B$，再由 $\neg B$ 得 $\bot$。先解除 $A$ 得 $\neg A$，再解除 $\neg B$，得到 $\neg B\to\neg A$。

对逆向，取 $w<t$，$p$ 只在 $t$ 迫真。令 $A=\neg\neg p,\ B=p$。由命题 1.5，两处都不迫真 $\neg B$，因为两处都能看到 $t$；所以两处都迫真 $A$。于是 $w$ 迫真 $\neg B\to\neg A$（没有后续迫真前件），但 $w$ 自己迫真 $A$ 而不迫真 $B$，故 $w\nVdash A\to B$。由定理 2.6，逆向后承没有相应的推导。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 解答。**　第一章例题 1.6 的根不迫真 $C=p\vee\neg p$。由定理 2.6，$\varnothing\not\vdash C$。引理 3.2 给出一个不含 $C$ 的素理论 $T$。若 $p\in T$，用 $\vee I_1$ 得 $T\vdash C$，由封闭性 $C\in T$，矛盾；若 $\neg p\in T$，用 $\vee I_2$ 同样矛盾。所以两者都不在 $T$ 中。素性只要求已在 $T$ 中的析取有一项在 $T$ 中，本题这个析取不在 $T$ 里，并未违反条件。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 解答。**　令 $T_w=\{A:\mathcal M,w\Vdash A\}$。若 $T_w\vdash A$，$w$ 本来就迫真 $T_w$ 的所有公式，定理 2.6 使 $w$ 迫真 $A$，故 $A\in T_w$。$\bot$ 从不迫真；又若 $A\vee B\in T_w$，迫真从句确保至少一个分量在 $T_w$。所以三条素理论条件都满足。

若有两个不可比世界 $u,v$，各自只有自己这一个后续，且每个原子的真值在两处都相同，则 $T_u=T_v$。对公式作结构归纳：原子和 $\bot$ 同真同假，联结词按子式真值计算；蕴涵在两处都只检查自身，因子式同真同假而给出相同结果。反之，取 $w<t$ 且 $p$ 只在 $t$ 迫真，单调性给 $T_w\subseteq T_t$，而 $p\in T_t\setminus T_w$，所以这次包含严格。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 解答。**　假定 $A,B$ 都没有无假设的证明。推论 3.9 给出各自的有限反例模型，分别取不迫真 $A$ 和不迫真 $B$ 的世界 $u,v$。先把两份模型作不交副本，在它们下方加一个新根 $r$，令 $r$ 小于每个旧世界，除此之外不在旧世界之间加入新关系。$r$ 不迫真任何原子，旧世界的赋值不改。新赋值依然向上闭：旧的后续关系都没变，而 $r$ 不承诺任何原子。

因为每个旧世界的后续集合未改变，按公式结构归纳，它们的迫真关系不变，因而 $u$ 仍不迫真 $A$、$v$ 仍不迫真 $B$。若 $r\Vdash A$，单调性会使 $u\Vdash A$，矛盾；同理 $r\nVdash B$。所以 $r\nVdash A\vee B$。由可靠性，$\vdash A\vee B$ 不可能成立。反过来只要有任一支的无假设推导，立刻用相应的 $\vee I$ 得析取的无假设推导。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 解答。**　$F$ 有五个不同子公式：$p,q,p\to q,q\to p$ 和 $F$ 本身。若 $F$ 不可证，推论 3.9 给出的世界数上界为 $2^5=32$。

若世界 $w$ 反驳 $F$，它必须同时有两种蕴涵的失败见证：有 $u,v\in\uparrow w$ 使 $u\Vdash p,\ u\nVdash q$，而 $v\Vdash q,\ v\nVdash p$。这两者不可比，否则由低处向高处保留相应原子便矛盾。$w$ 与两个见证都可比，所以 $w,u,v$ 至少是三个不同世界。取恰好这三个世界，让 $w$ 作根，$u,v$ 作两个终点，$V(p)=\{u\},V(q)=\{v\}$，其他原子都空。$u,v$ 分别反驳 $w$ 处的两条蕴涵，故 $w\nVdash F$。可靠性给出不可证性，这个模型也恰达到最少的三个世界。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 解答。**　取 $w<t$，$V(p)=\{t\}$，$V(q)=\varnothing$。$t$ 是 $w,t$ 两处蕴涵检查的失败见证，所以两处的真式记录都是 $\varnothing$（它只记录 $p\to q$）。过滤后只剩一个世界；由于 $p,q$ 不在 $\Sigma$ 中，两者按定义的赋值都是空集，因而前件 $p$ 不迫真，$p\to q$ 在该世界迫真。

定理 3.7 处理蕴涵失败的方向时，需要把原世界 $t$ 的 $p$ 真、$q$ 假同时传给新世界。那一步对两个子公式调用归纳假设，要求 $p,q\in\Sigma$。这里只有完整蕴涵在 $\Sigma$，没有它的子公式，归纳假设不能调用；恰好丢失了反例所需的 $p$ 的真值。

</div>

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1 解。** 由例题 4.3 的全序公式，
$$
\begin{aligned}
\nu(p\to q)&=b\Rightarrow a=a,\\
\nu((p\to q)\to q)&=a\Rightarrow a=1,\\
\nu(q\to p)&=a\Rightarrow b=1,\\
\nu(\neg\neg q)&=(a\Rightarrow0)\Rightarrow0=0\Rightarrow0=1,\\
\nu(\neg\neg q\to q)&=1\Rightarrow a=a .
\end{aligned}
$$
第二、第三、第四项达到 $1$。在 $p\to q$ 中，与 $b$ 取交之后不超过 $a$ 的元素恰好是那些不超过 $a$ 的元素，最大者等于后件值 $a$。在 $(p\to q)\to q$ 中，后件仍是 $a$，但前件也变成了 $a$；此时与前件取交无论如何都不会超过 $a$，所以最大的容许真值变成 $1$。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2 解。** 从根出发能到达 $a$ 和 $b$，从 $a,b$ 出发分别只需检查该点自身。用命题 4.4，$\neg U$ 是上方没有 $a$ 的点集 $\{b\}$，$\neg V=\{a\}$；再取一次伪补得 $\neg\neg U=\{a\}$。对 $U\Rightarrow V$ 而言，$a$ 在 $U$ 中却不在 $V$ 中，所以 $a$ 自己和能到达它的 $r$ 均不属于蕴涵；$b$ 上方没有 $U$ 中的点，故 $U\Rightarrow V=\{b\}$。

由于 $U\cap V=\varnothing$，以此为前件的否定在每点成立，即 $\neg(U\cap V)=P$。但 $(\neg U)\cup(\neg V)=\{a,b\}$，不含 $r$。普通集合补满足「交的补等于两个补的并」，此处用伪补代替补集，等式恰好在根点失败：根虽无法走到 $U$ 与 $V$ 的交，却分别能走到 $U$ 和 $V$。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3 解。** 对任意测试元 $z$，
$$
\begin{aligned}
z\le(a\wedge b)\Rightarrow c
&\iff z\wedge(a\wedge b)\le c\\
&\iff (z\wedge a)\wedge b\le c\\
&\iff z\wedge a\le b\Rightarrow c\\
&\iff z\le a\Rightarrow(b\Rightarrow c).
\end{aligned}
$$
两边具有相同的下界元集合，分别以左右两项测试得到互相不超过，所以相等。

若 $a\le a'$，则 $z=a'\Rightarrow b$ 满足 $z\wedge a\le z\wedge a'\le b$，故 $a'\Rightarrow b\le a\Rightarrow b$。若 $b\le b'$，则 $z=a\Rightarrow b$ 满足 $z\wedge a\le b\le b'$，故 $a\Rightarrow b\le a\Rightarrow b'$。在二元链上，$0<1$ 而 $0\Rightarrow0=1>0=1\Rightarrow0$，所以第一变元不必保持原次序。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4 解。** 对给定 $a,b$，令 $S=\{z:z\wedge a\le b\}$。因为 $0\in S$，它非空；格有限，故 $h=\bigvee S$ 是有限并。分配律逐项给出
$$
h\wedge a=\bigvee_{z\in S}(z\wedge a)\le b .
$$
所以 $h$ 本身在 $S$ 中，又支配所有 $z\in S$，就是要找的最大元。最大元在偏序中唯一，故蕴涵运算也唯一。

在五元格中，$b\wedge a=c\wedge a=0$，所以若 $a\Rightarrow0$ 存在，它要同时支配 $b,c$。两者的最小上界为 $1$，所以这个候选只能是 $1$。但 $1\wedge a=a\ne0$，故不存在合格的最大元。这个格不是分配格，例如 $a\wedge(b\vee c)=a$，而 $(a\wedge b)\vee(a\wedge c)=0$。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5 解。** 每一坐标都是例题 4.3 的有界全序。逐坐标取合、并给出积次序的最大下界、最小上界。对任意 $z=(z_1,z_2)$、$a=(a_1,a_2)$、$b=(b_1,b_2)$，条件 $z\wedge a\le b$ 等价于两个坐标都满足 $z_i\wedge a_i\le b_i$，也就是分别满足 $z_i\le a_i\Rightarrow b_i$。因此蕴涵逐坐标计算，得到 Heyting 代数。

并不可约元恰为 $j=(1,0)$、$k=(0,c)$ 和 $\ell=(0,1)$。每个只有一个非零坐标；若它写成两个较小或相等的元素的并，两个见证只在这个坐标上可能非零，而链中的最大值必取到其中一项，所以有一项等于整个元素。两个坐标都非零的元素可拆成 $(1,0)$ 与 $(0,u)$ 的并（$u=c$ 或 $1$），且两项都严格更小。零不算并不可约。反序偏序中 $\ell\prec k$，$j$ 与它们都不可比。

逐坐标得 $(1,0)\Rightarrow(0,c)=(0,1)$。在偏序表示中，前件为 $\{j\}$，后件为 $\{k\}$。$j$ 自己见证失败；$k$ 与 $\ell$ 的上方都没有 $j$，所以蕴涵的向上闭集为 $\{k,\ell\}$，恰是 $\Phi(0,1)$。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 解。** 在任意上锥内，两点 $(a,b),(c,d)$ 的坐标最大值 $(\max(a,c),\max(b,d))$ 是共同上界，仍在这个上锥内。给任何点的第一坐标加 $1$ 就能严格增大它，所以没有最大点。

在根 $o=(0,0)$ 处，$(1,0)$ 迫真 $p$，故 $o\nVdash\neg p$。任意 $(a,b)\ge o$ 都可以延长到 $(\max(a,1),b)$，后者迫真 $p$，因此 $o\Vdash\neg\neg p$，也就有 $o\Vdash\mathrm W(p)$。而 $(1,0)$ 迫真 $p$ 却不迫真 $q$，$(0,1)$ 迫真 $q$ 却不迫真 $p$。两个后续各反驳一条蕴涵，所以 $o\nVdash\mathrm L(p,q)$。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 解。** $p$ 真而 $q$ 假的唯一世界是 $a$；对任一点，$p\to q$ 当且仅当其上方没有 $a$，所以迫真集合为 $\{b,t\}$。交换 $p,q$，反例点变成 $b$，$q\to p$ 的迫真集合为 $\{a,t\}$。由析取从句，$\mathrm L(p,q)$ 的迫真集合是 $\{a,b,t\}$。最大点 $t$ 迫真 $p$，且位于每点上方，于是 $\neg p$ 处处不迫真，$\neg\neg p$ 处处迫真。

单凭框架条件可知 $\mathrm W(p)$ 在所有点有效：每个上锥都有最大点。也能知 $a,b,t$ 上方全序，所以这三点不论赋值都迫真整个预线性模式。根上方不全序只保证存在一种使预线性失败的赋值，不保证当前赋值一定失败；题中的两个分支确实给出了该失败。否定的具体真值用了当前赋值中 $t\Vdash p$，例如若反而取 $V(p)=\varnothing$，则 $\neg p$ 处处迫真，$\neg\neg p$ 处处不迫真。两条蕴涵各自的真值也使用了当前的 $p,q$ 赋值。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 解。** 加入弱排中后，暂设 $H=\neg(A\wedge B)$，对实例 $\neg A\vee\neg\neg A$ 作析取消去。若有 $\neg A$，由析取引入得到 $\neg A\vee\neg B$。若有 $\neg\neg A$，欲得 $\neg B$，再暂设 $B$。在此分支中若另暂设 $A$，合取引入给出 $A\wedge B$，与 $H$ 用蕴涵消去得 $\bot$。解除 $A$ 得 $\neg A$，与 $\neg\neg A$ 再得 $\bot$；解除 $B$ 得 $\neg B$。由析取引入，这个分支也得到 $\neg A\vee\neg B$。析取消去后解除 $H$，便得到第二种模式的任意实例。

反过来，对第二种模式取 $B=\neg A$。暂设 $A\wedge\neg A$，两次合取消去分别得到 $A,\neg A$，蕴涵消去得到 $\bot$。解除暂设得 $\neg(A\wedge\neg A)$；将它与公理实例作蕴涵消去，得到 $\neg A\vee\neg\neg A$。两个方向都没有调用经典排中律。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 解。** $\mathrm W(p)=\neg p\vee\neg\neg p$ 在 $\mathrm{KC}$ 中是公理；由推论 5.6，它也在 $\mathrm{LC}$ 中可证。取单世界框架，它同时属于定理 5.5 的两个框架类。令 $p$ 在这个点迫真，则 $\neg p$ 不迫真；令 $p$ 不迫真，则该点迫真 $\neg p$，因而不迫真 $\neg\neg p$。两种赋值分别表明两支都不是这两个系统的定理（由定理 5.5 的可靠性）。所以两个系统都不具备该析取性质。

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**练习 5.5 解。** 用定理 5.5 先取得反例世界 $w$。限制到 $\uparrow w$：每个保留世界的全部后续仍被保留，故按公式结构递归，每条公式在保留世界的迫真不变。此时框架作为整体有向或全序，且有根 $w$。

以 $\Gamma\cup\{C\}$ 的子公式集作第三章的过滤。定理 3.7 保留假设与结论在 $t(w)$ 的迫真和不迫真，世界是实际出现的记录，至多 $2^m$ 个。原框架有向时，任取记录 $t(u),t(v)$，有共同上界 $z$，由迫真单调性 $t(z)$ 同时包含两份记录。因此过滤框架作为整体有向；它有限，故存在最大点。全序时，原世界 $u,v$ 可比，单调性给出两份记录可比，所以过滤框架为有限链。$t(w)$ 都是最小记录，因此是根。

单是「每个上锥」有向或全序，不保证过滤前的**整个**框架有这些性质，直接过滤可能引入破坏条件的比较。例如三点反链上，令三处关于 $p,q$ 的记录分别为 $\varnothing,\{p\},\{q\}$。每个旧上锥只是单点，但对 $\Sigma=\{p,q\}$ 过滤后，空记录之上出现不可比且没有共同上界的两个记录。先取反例点的上锥，就可利用整个所取框架的比较或共同上界来保证过滤后的条件。

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**练习 6.1 解答。** 对两点，$a$ 都见证 $\exists xP(x)$。$b$ 在 $v$ 不迫真 $P$，因此 $v\nVdash\forall xP(x)$；同一个 $v,b$ 也否证根的全称检查。在 $v$ 没有严格后续，所以 $v\Vdash\neg P(b)$，得 $v\Vdash\exists x\neg P(x)$。在 $w$ 则只有 $a$，它已经迫真 $P$，不能见证 $\neg P$，故 $w\nVdash\exists x\neg P(x)$。两点上方都没有任何点迫真 $\forall xP(x)$，所以两点都迫真 $\neg\forall x P(x)$；然而 $v$ 迫真 $\exists x\neg P(x)$，阻止两点迫真其否定。于是按题给顺序，两点的迫真结果分别为
$$
w:\ (\text{是，否，否，是，否}),\qquad
v:\ (\text{是，否，是，是，否}).
$$
特别地，根的第三项不迫真并不能单凭这个事实推出最后一项的否定式迫真。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**练习 6.2 解答。** 若 $w\Vdash_\eta\neg\exists x A$，任取 $v\ge w$、$a\in D_v$。若某个 $z\ge v$ 迫真 $A$ 在 $x=a$ 的实例，由 $a\in D_z$ 可知 $z\Vdash_\eta\exists x A$，矛盾。所以 $v\Vdash_{\eta[x\mapsto a]}\neg A$，恰好得 $w\Vdash_\eta\forall x\neg A$。反过来，若 $w$ 迫真后者而有 $v\ge w$ 迫真 $\exists xA$，取其当前见证 $a$，则 $v$ 同时迫真 $A$ 与 $\neg A$ 在该对象上的实例，矛盾。两者逐世界等价。

若 $w\Vdash_\eta\exists x\neg A$，保留其当前见证 $a$ 到任一 $v\ge w$，则 $v$ 不可能迫真 $\forall x A$，因为它至少要在当前世界对 $a$ 迫真 $A$。这给出后一蕴涵。反向取三点分叉 $w<u,w<v$、$u,v$ 无严格后续，固定域 $\{a,b\}$，令 $P_w=\varnothing$、$P_u=\{a\}$、$P_v=\{b\}$。没有世界迫真 $\forall xP(x)$，所以根迫真 $\neg\forall xP(x)$。但 $a$ 可以在 $u$ 迫真 $P$，$b$ 可以在 $v$ 迫真 $P$，在根均不能见证 $\neg P$，故根不迫真 $\exists x\neg P(x)$。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**练习 6.3 解答。** 两个反例都可用单点 $w$、$D_w=\{a,b\}$、$P_w=\{a\}$。令赋值 $\eta(x)=a$，则假设 $P(x)$ 成立，而 $\forall xP(x)$ 因 $b$ 不满足而不成立。如果让 $x$ 仍自由出现于未解除的假设 $P(x)$ 却作全称引入，语义上就错误地把依赖特定 $a$ 的证明推广给了 $b$。

再令 $\eta(y)=b$。此时 $\exists xP(x)$ 成立，但 $P(y)$ 不成立。若把开子证明的见证暂名为 $y$，子证明从 $P(y)$ 当然可以推出自身；若错误地让 $y$ 自由留在消去后的结论中，就会从 $\exists xP(x)$ 推出 $P(y)$。真正的规则禁止这一点：存在见证是某个对象，不能用这个临时名字替代一个在外部结论中已自由指定的对象。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**练习 6.4 解答。** 先把束缚变量 $y$ 改成鲜变量 $z$，得 $\forall z\,R(x,z)$，再代换自由 $x$，所以正确结果为 $\forall z\,R(y,z)$；$y$ 在其中自由。取单世界 $D=\{a,b\}$，让 $R$ 为关系 $\{(a,a),(b,b)\}$，即只有对角上的二元组迫真。令 $\eta(y)=a$，则正确结果要求 $R(a,b)$，所以不迫真。而错误文本 $\forall y\,R(y,y)$ 只要求两个对角点，确实迫真。后者把代入的外部对象变量捕获成了遍历对象的量词变量。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**练习 6.5 解答。** 任取 $w$。在任意 $u\ge w$，若 $u\Vdash_\eta\forall x(A\to B)$，要查 $u$ 迫真 $A\to\forall x B$。任取 $v\ge u$ 使 $v\Vdash_\eta A$，再取 $z\ge v$、$a\in D_z$。全称前件在 $z$ 给 $A\to B$ 的 $x=a$ 实例，而 $A$ 由持久性且不以 $x$ 为自由变量，在 $z$ 仍迫真，故 $z$ 迫真实例 $B$。这对所有 $z,a$ 成立，说明 $v\Vdash_\eta\forall x B$。

反过来，假设在任意 $u\ge w$ 有 $u\Vdash_\eta A\to\forall x B$。对任意 $v\ge u$、$a\in D_v$，要检查 $v\Vdash_{\eta[x\mapsto a]}A\to B$。若 $z\ge v$ 迫真此赋值下的 $A$，由自由变量引理得 $z\Vdash_\eta A$，由在 $u$ 的假设得 $z\Vdash_\eta\forall x B$。因为 $a\in D_z$，全称检查的当前项给 $z\Vdash_{\eta[x\mapsto a]}B$。故 $v$ 迫真所需蕴涵，然后用全称从句得到 $u\Vdash_\eta\forall x(A\to B)$。两项的外层蕴涵都在任意 $w$ 成立。

</div>

<div data-mb-solution="ch06-ex06-answer" data-mb-for="ch06-ex06">

**练习 6.6 解答。** 取单点、论域 $\{a,b\}$，令 $c$ 指 $a$，且 $P$ 恰对 $b$ 成立。若禁止结论为 $P(c)$，仅有假设 $\exists xP(x)$ 时，模型使假设迫真而结论不迫真，故由可靠性知原来不能推出 $P(c)$。加入 $P(c)$ 后，引用这个新假设就能得到禁止结论。

若禁止结论是 $\bot$，取原来的假设为 $\exists xP(x)$ 与 $\neg P(c)$。同一个单点模型迫真这两个假设，故原来不能推出 $\bot$。加入 $P(c)$ 后，新事实和旧有的 $P(c)\to\bot$ 由蕴涵消去推出 $\bot$。这次坏处来自给原来已经受约束的名字充当见证。

</div>

<div data-mb-solution="ch06-ex07-answer" data-mb-for="ch06-ex07">

**练习 6.7 解答。** 仍取单点论域 $\{a,b\}$，$c$ 指 $a$，$P$ 只对 $b$ 成立。记全部在此点迫真的闭句组成的集合为 $T$。若从 $T$ 可推出某闭句，可靠性给出该句迫真，故它属于 $T$。$\bot$ 从不迫真，析取迫真意味着当前至少迫真一支，所以 $T$ 满足相应的素性。$\exists xP(x)$ 有见证 $b$，但 $P(c)$ 不迫真，$T$ 中没有该句。若把 $T$ 用作论域只有名字 $c$ 的典范世界，按成员关系解释原子，唯一对象就不满足 $P$。存在句会在理论中，却在模型中缺少见证，这一步正需要定义 6.7 的额外条件。

</div>

<div data-mb-solution="ch06-ex08-answer" data-mb-for="ch06-ex08">

**练习 6.8 解答。** 同时替换 $x,y$ 为 $c$ 会把后承变成 $P(c)\vdash P(c)$，可直接用假设规则证明。原问题取一个世界、论域 $\{a,b\}$，令 $P=\{a\}$，赋值 $\eta(x)=a$、$\eta(y)=b$。此时 $P(x)$ 迫真而 $P(y)$ 不迫真，原后承不成立。要把参数换回原变量，闭句化必须给不同自由变量不同的参数，才能指定每个参数唯一的回译变量。实际替换前还要按定理 6.10 的证明改开树中原有的变量名，以免捕获或破坏鲜变量条件。

</div>

<div data-mb-solution="ch06-ex09-answer" data-mb-for="ch06-ex09">

**练习 6.9 解答。** 将全称假设用 $c$ 实例化，得到 $S(c)\to R(c,c)$。与 $S(c)$ 作蕴涵消去就有 $R(c,c)$。

取 $w<v$，$D_w=\{a\}$、$D_v=\{a,b\}$。参数 $c$ 在两处都指 $a$。令 $S_w=S_v=\{a\}$、$R_w=R_v=\{(a,a)\}$。两点都迫真 $S(c)$。在每个世界和它的任一后续，只要对象的 $S$ 迫真，该对象就是 $a$，而 $R(a,a)$ 也一直迫真。因此两个世界都迫真 $\forall x(S(x)\to R(x,c))$。然而在 $v$ 处取 $x=b$，得到不迫真的 $R(b,a)$，故从根检查 $\forall xR(x,c)$ 时失败。$v$ 自己检查这个全称句也失败。新对象用于替换 $x$，参数 $c$ 在两处都保持原来的解释。

</div>

## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**练习 7.1 解答。** 在 $w$，当前唯一对象 $a$ 迫真 $P$，而在后续 $v$，$Q$ 已迫真，所以 $w\Vdash\forall x(Q\vee P(x))$。同一个全称句在 $v$ 也迫真。$Q$ 在 $w$ 不迫真、在 $v$ 迫真；$\forall xP(x)$ 在两点均不迫真，由 $v,b$ 即可见。根的固定域模式结论 $Q\vee\forall xP(x)$ 不迫真，故 $\mathrm{CD}$ 在 $w$ 不迫真；在 $v$ 只有自身后续，且 $Q$ 已真，所以 $\mathrm{CD}$ 在 $v$ 迫真。尽管 CD 在根失败，整个有限框架的每个世界都可走到极大点 $v$，所以命题 7.5 的 DNS 有效性仍适用。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**练习 7.2 解答。** 若整个框架满足 CD，任意可比 $u\le v$，由定理 7.2 在 $u$ 的必要条件得 $D_u=D_v$。沿有限多条无向边依次传递等号，故每个连通分量内论域相等。反过来，若分量内部的域相等，因为每个后续与当前世界可比（若不同就有一条边），当前上锥的域不变，故 CD 在每点都有效。两点反链可令各域分别是 $\{a\}$ 与 $\{b,c\}$；每个点的上锥只含自身，所以虽非全局同域，CD 仍有效。若有一个在所有世界之下的根，所有点都与根同分量，且可直接在根应用定理 7.2，于是全框架有效就强制所有点共享根的论域。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**练习 7.3 解答。** 在任意世界 $w$ 假设 $w\Vdash_\eta\exists x\neg\neg A$，取当前见证 $a$。从任意 $v\ge w$ 出发，由 $\neg\neg A$ 的后续条件可找到 $z\ge v$ 在 $x=a$ 处迫真 $A$。$a$ 仍在 $D_z$，故 $z\Vdash_\eta\exists x A$。所以 $w\Vdash_\eta\neg\neg\exists x A$；因 $w$ 可任取，外层蕴涵有效。

反向取 $w<u,w<v$ 的二分叉，固定域 $\{a,b\}$，$P_w=\varnothing$、$P_u=\{a\}$、$P_v=\{b\}$，$u,v$ 为极大点。从根的任何后续都能到达迫真 $\exists xP(x)$ 的点，因此 $w\Vdash\neg\neg\exists xP(x)$。若用 $a$ 见证 $\exists x\neg\neg P(x)$，在极大点 $v$ 无法再让 $P(a)$ 迫真；若用 $b$，极大点 $u$ 也同样阻断。故根没有任何见证，反向蕴涵不成立。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**练习 7.4 解答。** 枚举共同域为 $a_1,\ldots,a_m$。任取 $v_0\ge w$，第一个 $\neg\neg A$ 实例允许找 $v_1\ge v_0$ 迫真 $A(a_1)$，此处 $A(a_j)$ 表示更新赋值后的内式。依次对 $a_j$ 从 $v_{j-1}$ 找 $v_j$，持久性保留已得到的 $a_1,\ldots,a_{j-1}$ 实例，故 $v_m$ 迫真全部实例。这里每次将「有一个后续」应用于已经选定的 $v_{j-1}$，只得到了随起点而变的共同验证点。取二分叉、单元素固定域，令 $P$ 在两个极大后续都迫真而在根不迫真。根迫真 $\forall x\neg\neg P(x)$，从任一极大点出发该点自身足够；但没有一个世界同时位于两个极大点之后，不能将两个分支的等待合并为一个预先选定的再后续。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**练习 7.5 解答。** 对任意固定对象 $a$，从世界 $a+1$ 开始 $a\in P_n$，所以 $P(a)$ 已迫真并一直保留，析取当然也一直迫真。反之，在任意世界 $n$，可选择对象 $a=n$。该处 $a\notin P_n$，而在 $n+1$ 处 $a\in P_{n+1}$，所以在 $n$ 既不迫真 $P(a)$，也不迫真 $\neg P(a)$。故每个世界的全称检查都在当前世界已经失败，整个链上没有任何点迫真 $\forall x(P(x)\vee\neg P(x))$。根据否定从句，每个世界都迫真这个全称句的否定。局部的「各自迟早能定」不等于有一个统一的「全部已定」。

</div>

## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**练习 8.1 题解。** 一方面，由 $\neg A$ 引入双重否定即得 $\neg\neg\neg A$。另一方面，给定 $h:\neg\neg\neg A$，暂设 $A$。再暂设 $\neg A$，两者推出 $\bot$；解除 $\neg A$ 得 $\neg\neg A$，作用于 $h$ 得 $\bot$，于是解除最初的 $A$ 得 $\neg A$。

对合取，给定 $u:\neg\neg A$ 与 $v:\neg\neg B$，暂设 $k:\neg(A\wedge B)$。再暂设 $A$，在这个分支继续暂设 $B$，由 $A,B$ 得合取，与 $k$ 导致矛盾；解除 $B$ 得 $\neg B$，与 $v$ 矛盾；再解除 $A$ 得 $\neg A$，与 $u$ 矛盾。最后解除 $k$，得到 $\neg\neg(A\wedge B)$。这里没有从 $u$ 或 $v$ 单独取出原来的式子。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**练习 8.2 题解。** 暂设 $h:\neg(P\vee\neg P)$。在暂设 $P$ 的分支可作左析取引入，和 $h$ 矛盾；解除 $P$ 得 $\neg P$，再用右析取引入，仍和 $h$ 矛盾。解除 $h$ 即得 $\neg\neg(P\vee\neg P)$，对任意 $P$ 都可这么做。

取根 $w$ 上方仅两个互不可比的极大点 $u,v$，令 $p$ 只在 $u$ 迫真。$v$ 迫真 $\neg p$，所以阻止根迫真 $P=\neg\neg p$；$u$ 迫真 $p$ 因此也迫真 $P$，又阻止根迫真 $\neg P$。两支在根都不迫真，故根不迫真 $P\vee\neg P$，而这不妨碍它迫真该析取的双重否定。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**练习 8.3 题解。** 令 $P=\neg\neg p$、$Q=\neg\neg q$，译式即 $((P\to Q)\to P)\to P$。暂设 $h:(P\to Q)\to P$，再暂设 $n:\neg P$。在这个上下文中，暂设 $P$ 后由 $n$ 得矛盾，爆炸推出 $Q$；解除该 $P$ 得 $P\to Q$。代给 $h$ 得 $P$，再与 $n$ 矛盾，于是解除 $n$ 得 $\neg\neg P$。$P$ 是否定式，故引理 8.1 给 $P$。最后解除 $h$ 即得整个译式。未翻译式不能这样结束，因为一般的原子 $p$ 不是稳定公式。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**练习 8.4 题解。** 假设有限 $\Gamma$ 有 $\Gamma\vdash_{\mathrm C}A$，却不能直觉主义推出 $\neg\neg A$。由推论 3.9，有有限模型和一点 $w$，其上迫真所有 $\Gamma$ 而不迫真 $\neg\neg A$。后者给某个 $v\ge w$ 迫真 $\neg A$，即 $v$ 的所有后续都不迫真 $A$。取一个极大后续 $u\ge v$。由持久性，$\Gamma$ 在 $u$ 仍迫真。在极大点，蕴涵只检查自身，其余命题联结词也给通常的二值计算；因而经典规则，包括双重否定消去，都在此点保真。经典证明使 $u$ 迫真 $A$，矛盾，故 $\Gamma\vdash_{\mathrm I}\neg\neg A$。若 $\Gamma$ 任意，原经典推导树只用有限多假设；第二章的有限支持归纳也覆盖不改变上下文的经典消去规则。先对有限支持使用已证结论，再由弱化回到 $\Gamma$。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**练习 8.5 题解。** 取 $B=\neg p$。给定 $\neg\neg B=\neg\neg\neg p$，暂设 $p$ 即得 $\neg\neg p$，与给定式矛盾，故得 $\neg p=B$，证明稳定性。取根上分出两个极大点 $u,v$，只在 $u$ 迫真 $p$。因为 $u$ 迫真 $p$，根不迫真 $B$。另一方面，$v$ 无后续迫真 $p$，所以 $v$ 迫真 $B$，根便不迫真 $\neg B$。因此根不迫真 $B\vee\neg B$。稳定性只说在已有双重否定的条件下可以得到 $B$，没有无条件选出 $B$ 或 $\neg B$。

</div>

## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**练习 9.1 题解。** 直接把 $x$ 换成 $y$ 会把 $R$ 的第一个参数误绑到外层存在量词。先用一个鲜变量 $u$ 重命名该量词，得到代换结果
$$
A[y/x]=\exists u\bigl(R(y,u)\vee\forall z\,Q(u,z)\bigr).
$$
翻译它得到
$$
\neg\neg\exists u\Bigl(\neg\neg\bigl(\neg\neg R(y,u)\vee\forall z\,\neg\neg Q(u,z)\bigr)\Bigr).
$$
若先翻译，得到相同结构、只是外层仍以 $y$ 标记，且 $R$ 的第一个参数仍为 $x$。再换外层束缚变量为 $u$ 并代换，恰得上式。$u$ 被存在量词约束、$z$ 被全称量词约束；唯一自由变量是代入的 $y$。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**练习 9.2 题解。** 若已知 $\neg\exists xC$，对鲜变量 $y$ 暂设 $C[y/x]$，由存在引入与已知否定得矛盾。解除暂设得 $\neg C[y/x]$，用鲜变量作全称引入（再重命名束缚变量）得 $\forall x\neg C$。反向，若已知 $\forall x\neg C$，暂设 $\exists xC$。以鲜变量 $y$ 临时表示见证，则 $C[y/x]$ 与由全称消去得到的 $\neg C[y/x]$ 矛盾；存在消去解除临时见证得 $\bot$，再解除存在式得到 $\neg\exists x C$。取 $C=B^{\mathsf N}$，两边否定后仍等价（分别用逆向蕴涵构造一条否定的蕴涵），所以 $(\exists xB)^{\mathsf N}=\neg\neg\exists xB^{\mathsf N}$ 与 $\neg\forall x\neg B^{\mathsf N}$ 等价。没有移动双重否定跨越全称量词。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**练习 9.3 题解。** $P_n\subseteq D_n$，且域、谓词都向后递增，故解释合法。对任意 $n$，选当前域中的新对象 $n$。它在 $n$ 处不满足 $P$，而在世界 $n+1$ 满足 $P$，所以在 $n$ 又不迫真 $\neg P(n)$。因此 $n$ 不迫真 $E$，因为全称从句必须检查当前世界和当前对象。每个世界同样失败，故根迫真 $\neg E$，不迫真 $\neg\neg E$。论域在单个点有限，但上方没有一个共同固定的有限域：任何当前名单核对完之后都会有还未检查的新对象。这不满足命题 7.3 的假设，而世界链也没有极大扩张。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**练习 9.4 题解。** 令 $D(x)=\neg\neg P(x)$，译式为
$$
\neg\forall xD(x)\to\neg\neg\exists x\,\neg D(x).
$$
给定 $h:\neg\forall xD(x)$，暂设 $k:\neg\exists x\neg D(x)$。取鲜变量 $y$，暂设 $\neg D(y)$，存在引入得 $\exists x\neg D(x)$，与 $k$ 矛盾。解除该暂设得 $\neg\neg D(y)$，即 $\neg\neg\neg\neg P(y)$；用引理 8.1 对 $D(y)$ 的稳定性得 $D(y)$。由于 $y$ 不在 $h,k$ 中自由出现，可全称化为 $\forall xD(x)$，与 $h$ 矛盾。解除 $k$ 再解除 $h$，得到整个译式。原结论的翻译是存在式的双重否定，这个推导没有抽出确定的 $P$ 反例见证。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**练习 9.5 题解。** 用 (9.1) 及命题翻译，
$$
F^{\mathsf N}
=\forall x\,\neg\neg\left[
  (\neg\neg P(x)\to\neg\neg Q(x))\vee\neg\neg\exists y\,\neg\neg R(x,y)
\right].
$$
量词体内的蕴涵、析取等价用命题 8.3 的推导，其中的存在式用命题 9.2 证明中不需 DNS 的存在那一步。因此在纯直觉主义逻辑中已能得到 $B(x)^{\mathsf N}\leftrightarrow\neg\neg B(x)$，用实例转换再全称化就有 $F^{\mathsf N}\leftrightarrow\forall x\neg\neg B(x)$。从 $\neg\neg F$ 到后者的每个实例，直接对全称消去作双重否定提升，再全称化，不需 DNS。相反方向只要实例
$$
(\forall x\neg\neg B(x))\to\neg\neg\forall x B(x) .
$$
所以对这个具体公式，上述证明只需这一条，而不是分别为其中每个关系或存在子式添加同一模式。

</div>

## 第十章

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

**解 10.1。** 在链上，若 $x\le y$，任意 $z$ 都满足 $z\wedge x\le y$，故 $x\to y=1$；若 $x>y$，则 $z\wedge x\le y$ 当且仅当 $z\le y$，故 $x\to y=y$。因此 $\neg0=1,\neg a=0,\neg1=0$，给 $\neg\neg0=0,\neg\neg a=1,\neg\neg1=1$。固定点只有 $0,1$，以通常二元布尔运算构成布尔化。原来互异的 $a,1$ 被合并，$0$ 仍与它们不同。

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

**解 10.2。** 映射 $0\mapsto a,\ a\mapsto a,\ 1\mapsto1$ 显然单调、扩张、幂等。线序中任一单调映射保持两个元素的最小值，所以它还保合取，确是核。在原链 $a\to0=0$，故 $j(a\to0)=a$。另一方面 $ja=j0=a$，固定点代数的 $a\to_j a$ 是顶元 $1$。由于两值不等，保蕴涵不能从核的定义推出。

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

**解 10.3。** 若 $ja=jb$，取一次否定并用 $\neg\neg\neg a=\neg a$，得 $\neg a=\neg b$；反向再取否定即得 $ja=jb$。定理 10.2 说明 $j$ 是到新代数的 Heyting 同态，因此将一份运算中的 $a$ 换为有同一像的 $b$，再作 $j$ 的结果不变。例如 $j(a\to c)=ja\to_j jc=jb\to_j jc=j(b\to c)$；在第二个参数上交换同样成立，合取与并也同理。这里说的是替换前后属于同一个等价类，不是原代数里结果必须相等。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

**解 10.4。** $\neg U$ 恰是 $\{n\}$：$r$ 能扩张到 $m$，$m$ 本身在 $U$，只有 $n$ 的全部扩张不在 $U$。再取否定得 $\neg\neg U=U$；同理 $\neg\neg V=V$。原并为 $\{m,n\}$，其否定为 $\varnothing$，故原并的双重否定为全世界 $\{r,m,n\}$。所以固定元素 $U,V$ 的原并不是固定点，新并才是全世界，不能把布尔化的并理解成原并的限制。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

**解 10.5。** 由保合取与假设，$k(a)\wedge k(\neg a)=k(a\wedge\neg a)=k(0)=0$。扩张性给 $\neg a\le k(\neg a)$，故 $k(a)\wedge\neg a=0$，即 $k(a)\le\neg\neg a$。而双重否定本身是核且固定零，所以在按逐点序比较的所有固定零的核中，它是最大者。条件 $k(0)=0$ 不能省去：练习 10.2 的核在 $0$ 处严格大于双重否定。

</div>

## 第十一章

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

**解 11.1。** 两区间本身已是正则开集。交为空，而新并为 $\operatorname{int}([-2,2])=(-2,2)$；普通并是 $(-2,0)\cup(0,2)$，恰比新并少零。$U$ 的补是 $\operatorname{int}(\mathbb R\setminus(-2,0))=(-\infty,-2)\cup(0,\infty)$。原补集包含端点 $-2,0$，但是布尔补是正则开集，必须取内点。

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

**解 11.2。** $r$ 的极大扩张是 $a,b$，$s$ 的是 $b,c$。因此由 (11.3)，$S=\{a,b\}$ 对应的固定点为 $\{r,a,b\}$。它的补对应极大点集的补 $\{c\}$，且只有 $c$ 的所有极大扩张在 $\{c\}$ 内，所以补为 $\{c\}$。原并是 $\{r,a,b,c\}$，少了 $s$；新并再取双重否定时，由于 $s$ 的极大扩张 $b,c$ 均在原并内，它也被收进来，得到全世界。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

**解 11.3。** 任取非空上闭集 $U$ 及 $u\in U$。对每个 $x\in\mathbb N$，点 $\max(x,u)$ 是 $x$ 的一个扩张且属于 $U$，所以没有点在 $\neg U$ 内，故 $\neg\neg U=\mathbb N$。空集的双重否定仍为空。因此不动点恰为 $\varnothing,\mathbb N$ 两个。无限链没有极大元素，$\mathcal P(\varnothing)$ 却只有一个值；若硬套有限公式，会把本来不同的两个固定点合并，出错处正是每个点不必有极大扩张。

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

**解 11.4。** 这些正则开区间递减，最大的一项是 $U_1=(-1,2)$，故它就是上确界。集合交为 $[0,1]$：两个端点均在每一项内，但区间外任一点都会被足够大的 $n$ 排除。集合交不是开集，所以不能在正则开集代数中作为下界。取内点得下确界 $(0,1)$，它是正则开集，且包含所有同时在各 $U_n$ 内的开集。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

**解 11.5。** $p$ 的迫真集合 $U$ 是 $\{w_1\}$。每个点都有扩张 $w_1\in U$，故 $\neg U=\varnothing,\ \neg\neg U=W$。蕴涵 $\neg\neg p\to p$ 的迫真集合是 $W\to U=U$：从 $w_0$ 检查蕴涵时，$w_0$ 自己满足前件但不满足后件，而 $w_1$ 满足两者。把这三个原值分别应用 $j$，得到 $W,W,W$；布尔化只看到极大点 $w_1$ 的取值。故即使在布尔化后为真，也不能推出公式在原根世界成立。

</div>

## 第十二章

<div data-mb-solution="ch12-ex01-answer" data-mb-for="ch12-ex01">

**解 12.1。** 真滤子只有 $P_0=\{1\},P_1=\{a,1\}$，它们都素，因为链上的并就是两个元素中的较大者。包含序是 $P_0<P_1$，$\widehat a=\{P_1\}$。在原代数中 $a\to0=0$，故 $\widehat{\neg a}=\varnothing$；$\neg\neg a=0\to0=1$，故其像是两个世界全体。世界语义也同样：每个世界都能到含 $a$ 的 $P_1$，所以没有世界强制否定 $a$。

</div>

<div data-mb-solution="ch12-ex02-answer" data-mb-for="ch12-ex02">

**解 12.2。** 素滤子是 $P_1=\{\{1\},\{1,2\}\}$ 与 $P_2=\{\{2\},\{1,2\}\}$：顶元素是两原子的并，素性要求选一个原子，真性又不准两个都选。两世界不可比，所以每个世界只有自己作为未来。蕴涵当且仅当当前世界不强制 $\{1\}$ 或强制 $\{2\}$，即仅在 $P_2$ 成立。布尔代数中 $\{1\}\to\{2\}=\{1\}^c\cup\{2\}=\{2\}$，像确为 $\{P_2\}$。

</div>

<div data-mb-solution="ch12-ex03-answer" data-mb-for="ch12-ex03">

**解 12.3。** 在 $t$ 的未来只有 $t$ 自己，它不落入 $\{s\}$，所以条件真。在 $s$，它自己落入前件集合而不落入后件集合，故失败。根 $r$ 也因未来 $s$ 是反例而失败。所以结果为 $\{t\}$，根的失效见证为 $s$。

</div>

<div data-mb-solution="ch12-ex04-answer" data-mb-for="ch12-ex04">

**解 12.4。** 唯一极大真滤子是 $\{a,1\}$。限制到此世界时，$a$ 与 $1$ 的像都是整个单点空间，尽管 $a\ne1$。较小的素滤子 $\{1\}$ 含 $1$ 而不含 $a$，它正是把这一对分开的见证；删去它就失去了定理 12.3 的单射性。

</div>

<div data-mb-solution="ch12-ex05-answer" data-mb-for="ch12-ex05">

**解 12.5。** 任意素滤子必须在三个单元素集合中选一个，因为它们的并是顶；不能选两个，否则它们的交是空集。故素滤子恰是 $P_j=\{S:j\in S\}$。$F$ 的集合都含 $1,2$，故 $F\subseteq P_1,P_2$；但 $\{1,2\}\in F$ 且不进 $P_3$。$I$ 的集合都没有 $1,2$，所以 $P_1,P_2$ 均不交 $I$，这两种正是答案。

</div>

## 第十三章

<div data-mb-solution="ch13-ex01-answer" data-mb-for="ch13-ex01">

**解 13.1。** $U\setminus V=\{s\}$，其下闭包含 $s$ 与 $r$，因为 $r<s$ 而 $t$ 与 $s$ 不可比。因此 $U\to V=X\setminus\{r,s\}=\{t\}$。离散拓扑中这些集合都开闭，符合式 (13.2)。

</div>

<div data-mb-solution="ch13-ex02-answer" data-mb-for="ch13-ex02">

**解 13.2。** $X$ 内只有自比较，所以任一映射都保序。设 $x$ 被送到 $Y$ 的底，$t$ 为 $Y$ 的顶；要提升 $p(x)\le t$，需 $x'\ge x$ 且 $p(x')=t$，但唯一 $x'\ge x$ 是 $x$，故失败。取 $U=\{t\},V=\varnothing$，有 $U\to V=\varnothing$，因为 $Y$ 每个世界都可达 $t$。在 $X$ 上，$p^{-1}(U)$ 仅为送到顶的另一点，它的否定是 $\{x\}$。故 $p^{-1}(U\to V)=\varnothing$ 与两原像的蕴涵不同。

</div>

<div data-mb-solution="ch13-ex03-answer" data-mb-for="ch13-ex03">

**解 13.3。** 第一投影保序。若 $(x,y)$ 的投影 $x$ 小于等于目标 $x'$，取 $(x',y)$ 即可，因为 $(x',y)\ge(x,y)$ 且其投影是 $x'$。因此有提升性质。对第一坐标的任意上集 $U\subseteq X$，逆像是 $U\times Y$，无须限制第二坐标。离散拓扑与有向上提升让这些逆像保住上一节的蕴涵运算。

</div>

<div data-mb-solution="ch13-ex04-answer" data-mb-for="ch13-ex04">

**解 13.4。** 上集为 $\varnothing,S=\{s\},T=\{t\},U=S\cup T,X$。若素滤子含 $U$，它必须含 $S$ 或 $T$；两者不能同含，因为交为空。含 $S$ 得 $\{S,U,X\}$，含 $T$ 得 $\{T,U,X\}$。不含 $U$ 时只剩 $\{X\}$，它也素，因为并出全空间至少有一项含根 $r$，从而该项本身是全空间。包含序让 $\{X\}$ 在下，两份含不同原子的扩张在上且互不可比，恢复叉形。

</div>

<div data-mb-solution="ch13-ex05-answer" data-mb-for="ch13-ex05">

**解 13.5。** 设中间元素为 $a$。把 $a$ 送到 $0$ 的映射不保蕴涵：$a\to0=0$，但 $0\to0=1$。其对偶把单世界送到三元素链素滤子空间的底 $\{1\}$，不能提升到未来 $\{a,1\}$。把 $a$ 送到 $1$ 的映射对应选顶世界 $\{a,1\}$，其未来只有自己，提升条件自动成立。由定理 13.3，它保蕴涵；也可直接利用链上 $u\to v$ 在 $u\le v$ 时为 $1$、否则为 $v$ 验算。

</div>

## 第十四章

<div data-mb-solution="ch14-ex01-answer" data-mb-for="ch14-ex01">

**练习 14.1 题解。** 前两式分别是以 $\bot$ 与 $r\land s$ 为后件的蕴涵，后件都是 Harrop 公式，因此两式都属于该类。在 $p\to(q\lor r)$ 中，后件的主联结词是析取，无法由定义的三条生成规则得到。关键不是公式里出现了几个析取，而是它们所在的位置。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

**练习 14.2 题解。** 新根的原子赋值取交集，所以迫真 $q$ 而不迫真 $p,r$，不迫真 $p\lor r$。对 $p\to q$，只有第一个旧根迫真 $p$，且它迫真 $q$；对 $(p\lor r)\to q$，两个旧根都迫真前件，也都迫真 $q$。新根不迫真这两个蕴涵各自的前件，不会反驳它们，所以两个蕴涵都迫真。

</div>

<div data-mb-solution="ch14-ex03-answer" data-mb-for="ch14-ex03">

**练习 14.3 题解。** 第三章的过滤和取根给两个大小分别至多为 $2^{s_A},2^{s_B}$ 的反模型：第一个拒绝 $A$，第二个拒绝 $B$，两者均迫真 $\Gamma$。不交并后只加一根，总世界数至多 $1+2^{s_A}+2^{s_B}$。在这个根，假设由引理保留，两个析取支仍由各自的旧根反驳。此为构造上界，不主张最小。

</div>

<div data-mb-solution="ch14-ex04-answer" data-mb-for="ch14-ex04">

**练习 14.4 题解。** 取 $\Gamma=\{p,p\to(q\lor r)\}$，通过一次蕴涵消去得 $q\lor r$。在只迫真 $p,r$ 的单点模型中假设皆真而 $q$ 不真；只迫真 $p,q$ 的单点模型反驳另一支 $r$。由可靠性两支均不可证。非 Harrop 假设恰是后件含析取的那条蕴涵。

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

**练习 14.5 题解。** 对析取支数作归纳：一支时结论就是前提；更多时用括号把首支与余下各支的析取分开，定理给出首支或余下的析取，后者由归纳得到一支。不能说恰一支，例如 $\Gamma=\{p,q\}$ 是 Harrop 假设集，$p\lor q$ 可证且两支分别都是假设。

</div>

## 第十五章

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

**练习 15.1 题解。** $\neg A$ 恰在 $u,v$ 真。$\neg A\to B$ 在 $u,w$ 真，在 $v,r$ 不真；$\neg A\to C$ 在 $v,w$ 真，在 $u,r$ 不真。$w$ 处两个蕴涵都因没有迫真 $\neg A$ 的后续而成立。根处左边的 $\neg A\to(B\lor C)$ 成立，右边两个蕴涵的析取不成立。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**练习 15.2 题解。** 若 $U$ 非空，由向上闭性必包含全框架的最大元，而每个 $x\ge r$ 都在它之下，故 $N_r(U)$ 为空。若 $U$ 为空，则 $N_r(U)=\uparrow r$，以 $r$ 为最小元。两种情形都满足定理 15.2。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

**练习 15.3 题解。** 取 $U=\{v\}$，则 $N_r(U)=\{a,b,u\}$。$a,b$ 在该集合中没有共同下界；它们唯一的共同下界 $r$ 还能到达 $v$，已被排除。故 $K$ 不成立。尽管末端只有两个，$u$ 的祖先不成链，这不是推论 15.3 的树。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

**练习 15.4 题解。** 假设两个蕴涵的析取，再暂设 $\neg A$。对析取作分情况：若有 $\neg A\to B$，推出 $B$ 再引入 $B\lor C$；若有 $\neg A\to C$，推出 $C$ 再引入同一析取。用析取消去得到 $B\lor C$；依次解除 $\neg A$ 与外层的析取假设，正好得到逆向蕴涵。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

**练习 15.5 题解。** 若反驳 $K$，外层蕴涵的某个见证世界 $r$ 处前件迫真而后件不真。取后件两支的反驳点 $x,y\in N_r(U)$；如定理的正向证明所示，它们没有集合内的共同下界，所以互不相同，且 $r\notin N_r(U)$。因此存在 $w\ge r$ 在 $U$ 中；$w$ 不同于 $x,y$，也不能等于 $r$，否则向上闭会使 $x,y$ 都在 $U$。四点皆不同；§15.1 的一根三叉正好达到下界。

</div>

## 第十六章

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

**解 16.1。** $d\le a\Leftrightarrow b$ 等价于 $d\wedge a\le b$ 且 $d\wedge b\le a$。两边的左侧都低于 $d$，故等价于 $d\wedge a\le d\wedge b$ 及反向不等式，也就是 $\pi_d(a)=\pi_d(b)$。取 $d=v$，元素 $0,u,v,1$ 的像依次为 $0,u,v,v$。因为第一个输入是区间顶 $v$，$\pi_v(1)\Rightarrow_v\pi_v(u)=v\Rightarrow_v u=u$。特别地，区间中的顶不是原来的 $1$。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

**解 16.2。** $m\Rightarrow 0=0$。若把 $m$ 送到 $0$，这一等式的像左边应为 $0$，但二元代数中 $0\Rightarrow0=1$，所以抄表不成功。把 $m$ 送到 $1$ 则得到保端点的单调映射，因两边都是链，保交、并。对 $x\le y$ 的蕴涵都送到顶；逆序对为 $(1,m),(1,0),(m,0)$，替换后分别是 $1\Rightarrow1=1,\ 1\Rightarrow0=0,\ 1\Rightarrow0=0$，正是原值 $m,0,0$ 的像。因此 $\Delta_A$ 为真，但 $m$ 与 $1$ 都送到 $1$，没有嵌入。此时 $\chi_A$ 的后件也为真，恰好不产生错误反例。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

**解 16.3。** 取布尔同态 $0\mapsto0,\ a\mapsto0,\ b\mapsto1,\ 1\mapsto1$（这是将两个原子中 $b$ 一侧作为真）。该同态保格、补和端点，故也保蕴涵；因此 $\Delta_A$ 为真，$p_a$ 为假，公式在二元代数中失败。然而二元代数任一同态像至多两个元素，不能嵌入四元代数 $A$。出错的正是引理 16.2 所需的支配关系：$b<1$ 却满足 $b\not\le a$；例如 $b$ 与 $1$ 已被合并，而 $a$ 的像还没有变成真。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

**解 16.4。** 若等式都成立，它在任一同态像以及其中的 Heyting 子代数中也成立；三元链不满足该等式（其中间元的否定是零），故由定理 16.3 得 $H\models\chi_A$。反向，若某个 $x$ 使 $b=x\vee\neg x<1$，则 $\neg b=\neg x\wedge\neg\neg x=0$（用蕴涵伴随和分配律知对并取否定给取交）；因 $H$ 此时非平凡，若 $b=0$ 将有 $\neg b=1$，矛盾。所以 $0<b<1$。三元素集合 $\{0,b,1\}$ 对格运算封闭。其逆序对的蕴涵为 $b\Rightarrow0=0,\ 1\Rightarrow0=0,\ 1\Rightarrow b=b$，其他蕴涵皆为 $1$，正是三元 Heyting 链。故 $A$ 已嵌入 $H$，$\chi_A$ 失败。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

**解 16.5。** 属于区间的上集 $V\subseteq U$ 自然是 $U$ 的上集。反之，若 $V$ 在 $U$ 向上闭，遇到 $v\in V,w\ge v$ 在整个 $P$，因 $U$ 向上闭已有 $w\in U$，再由 $V$ 的性质得 $w\in V$；故同一个集合也是 $P$ 的上集。两侧都以并交为格运算，以 $U$ 为顶；任一 $u\in U$ 在 $P$ 的全部未来都属于 $U$，故两侧蕴涵公式也一致。主截断把 $P$ 上的上集 $V$ 送到 $V\cap U$，就是限制到生成子框架 $U$。

</div>

## 第十七章

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

**解 17.1。** 任意 $\uparrow w$ 都非空，常值映射到单点显然保序且有提升性质：目标未来只有这个点，可用源世界自己见证。由定理 17.2，$\chi_{\mathcal F}$ 可以在 $w$ 被反驳。这里是否有效要对所有赋值量化；若把变量 $p_{\omega_A}=p_0$ 赋成全框架，整个蕴涵的后件处处成立，公式此时处处为真。因此「每点有反赋值」不是「每个赋值都为假」。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

**解 17.2。** 若 $\uparrow w$ 有另一点，把 $w$ 送到二点链底点，其余点送到顶点。它保序；底点的未来在源中由 $w$ 自己和任一严格后续实现，其余点只需实现顶点，故为满有界态射。若 $\uparrow w=\{w\}$，任何 $u\ge w$ 的锥都不可能满射到二点链，于是特征公式有效。排中也有相同的点态有效范围：在极大点没有严格后续，若 $p$ 不真则 $\neg p$ 真；若有 $v>w$，取 $p$ 的赋值为 $\uparrow v$，则 $w$ 既不迫真 $p$，又因有后续迫真 $p$ 而不迫真 $\neg p$。这是有效范围相同，不意味着在同一任意赋值下逐点取值相同。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

**解 17.3。** 若有满有界态射，取分别映到两叶的世界，各向上走到一个极大点。保序强制两极大点仍分别映到不同的叶，故它们不同。反向，把锥中极大点分成红、蓝两个非空组。每个点至少有一个极大后续；若其极大后续全红，映到红叶，全蓝映到蓝叶，两种都有就映到根。起点能看到锥的所有极大点，故映到根；两色极大点保证满射。向上走时极大后续集合只会缩小，因此已经映到某叶就不会变成别的颜色，保序成立。一个映到根的点有两色的极大后续，可分别提升两个叶，根自身用该点提升；映到叶时只需提升该叶。故满足提升条件。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

**解 17.4。** 两叶叉的上集代数有 $0,u,v,s,1$，其中 $u,v$ 是两个叶的单点集，$s=u\vee v$。弱排中在根失败（把 $p$ 只放在一片叶，另一片叶迫真 $\neg p$），所以由定理 17.3，加入弱排中的逻辑包含 $\chi_{\mathcal F}$。

反向，在任意 Heyting 代数中对 $u,v,s$ 依次代入 $n=\neg p,\ m=\neg\neg p,\ w=n\vee m$ 的值。代数恒等式给 $n\wedge m=0$、$\neg n=m$、$\neg m=n$；最后一个来自 $x\le\neg\neg x$ 与否定的反单调性所给的三重否定等于单重否定。于是有界格运算被保留，哪怕 $w=1$ 而发生合并。蕴涵中，顺序对均送顶，$1$ 作前件返回后件，$u,v$ 到底分别送 $m,n$。互相蕴涵的两项为 $n\Rightarrow m=m,\ m\Rightarrow n=n$：例如 $z\wedge n\le m$ 当且仅当 $z\wedge n=0$，因而等价于 $z\le m$。最后用 $(n\vee m)\Rightarrow t=(n\Rightarrow t)\wedge(m\Rightarrow t)$，得到 $w$ 到 $0,n,m$ 的蕴涵分别为 $0,n,m$。这些覆盖原叉形上集的全部剩余箭头，所以抄表在此代入后恒为顶。由第四章，代入后的 $\chi_{\mathcal F}$ 在 IPC 中等价于 $w$，恰是弱排中；加入 $\chi_{\mathcal F}$ 因而也给出弱排中。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

**解 17.5。** 若 $m<n$，任何生成上锥都至多有 $m$ 点，不可能满射到 $n$ 点，故 $\chi_{\mathcal C_n}$ 有效。若 $m\ge n$，将最先的 $m-n+1$ 个点送到 $\mathcal C_n$ 的底点，此后逐个对应上面各点；映射保序且满。有限链之间的保序满射自动有提升：若目标 $y>p(x)$，它的任一原像都必须严格在 $x$ 后；若 $y=p(x)$ 用 $x$ 即可。因此特征公式失败。逆像沿这个满有界态射保持上集公式的值，故从 $\mathcal C_n$ 的任何反赋值可拉成 $\mathcal C_{n+1}$ 的反赋值，得到 $\operatorname{Log}(\mathcal C_{n+1})\subseteq\operatorname{Log}(\mathcal C_n)$。而 $\chi_{\mathcal C_{n+1}}$ 在 $\mathcal C_{n+1}$ 上失败、在 $\mathcal C_n$ 上有效，故包含严格。

</div>



## 第十八章

[返回章末习题](18_rieger_nishimura_ladder_and_unary_normal_forms.md#习题)

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

**解 18.1。** 未来依次为 $\{1\},\{2\},\{1,3\},\{1,2,4\},\{1,2,3,5\}$。先算 $\varphi_1$ 只在 $2$ 真，$\psi_1$ 只在 $1$ 真；于是 $\varphi_2=\varphi_1\to\psi_1$ 恰在未来看不到 $2$ 时真，在这五点中为 $\{1,3\}$。$\psi_2$ 的真点是 $\{1,2\}$。$\varphi_2$ 真而 $\psi_2$ 假的点是 $3$，所以 $\varphi_3$ 只在未来看不到 $3$ 的 $1,2,4$ 真；$\psi_3$ 为两者的并 $\{1,2,3\}$。例如 $3$ 并不看见较小的 $2$，所以它实际强迫 $\varphi_2$；若只看编号大小便会错报为假。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

**解 18.2。** 菱形中 $t,a$ 都强迫 $p$，故编号为 $1$。$b$ 不强迫 $p$，其严格后续的编号集合为 $I_1$，所以编号为 $3$。根 $r$ 的严格后续编号集合是 $\{1,3\}=F_3$，故它的编号也是 $3$。在分叉中，$a'$ 编号 $1$，极大但不强迫 $p$ 的 $b'$ 编号 $2$；$r'$ 的后续编号集合为 $I_2$，所以 $r'$ 编号为 $4$。因为 $\neg\neg p=\varphi_2$ 的真值集合为 $F_3=\{1,3\}$，根 $r$ 强迫而根 $r'$ 不强迫。直观上，菱形的每份未来仍可到达真点 $t$，分叉却保留了永远不能强迫 $p$ 的一支。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

**解 18.3。** $F_r$ 是一个上集；它的任一世界 $w$ 在原模型中的所有未来都仍在 $F_r$ 中。因此把模型限制到这里不会删去任何原子值或蕴涵要检查的后续。按公式归纳，所有这些世界的真值保留。$\psi_{r-1}$ 恰在编号不超过 $r-1$ 的世界真，故在 $r$ 假，在 $F_r$ 内亦然。给定任意固定的有限测试编号集合，取 $r$ 大于其中所有编号，$\psi_{r-1}$ 会通过全部预选测试，却仍不是有效公式。这里否定的是一份固定的有限测试集合，不否定随公式改变反模型的有限反模型性质。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

**解 18.4。** 在 $\mathcal R$ 中，公式的单前提蕴涵可证性等价于其真集包含：一方用可靠性，另一方用定理 18.1 和有限反模型性质。对四种次序，分别得到
$$
\begin{aligned}
\psi_r\vdash\psi_s&\quad\Longleftrightarrow\quad r\le s,\\
\psi_r\vdash\varphi_s&\quad\Longleftrightarrow\quad r\le s-1,\\
\varphi_r\vdash\psi_s&\quad\Longleftrightarrow\quad r+1\le s,\\
\varphi_r\vdash\varphi_s&\quad\Longleftrightarrow\quad r=s\ \text{或}\ r\le s-2 .
\end{aligned}
$$
第一条只比较两个初段。第二条是因为 $F_{s+1}$ 特意缺少 $s$；第三条比较 $F_{r+1}$ 的最大点 $r+1$ 与初段末端。第四条中若 $r<s$ 且 $r=s-1$，$F_{r+1}$ 的最大点正好是目标缺掉的 $s$；若 $r\le s-2$，源整个落入目标的初段；若 $r>s$，源的最大点超出目标的最大点。故 $\varphi_s,\varphi_{s+1}$ 不可比较：前者有 $s+1$ 而后者缺它，后者又有前者看不到的 $s+2$。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

**解 18.5。** 若只有末世界强迫 $p$，它编号为 $1$；中间世界的严格后续像是 $I_1$，故编号 $3$；根的严格后续像成了 $F_3$，所以根也是 $3$。从根到末依次为 $3,3,1$。若三点都不强迫，末世界编号 $2$；中间的后续像为 $F_2=\{2\}$，故中间也是 $2$，根同理为 $2$。这两个例子的严格链长度相同，却给不同编号。编号只保证保留和还原未来里的真值检查；多个原世界若不产生新的单变量差别，完全可以压成同一个编号。

</div>

## 第十九章

[返回章末习题](19_unary_implication_and_finite_heyting_quotients.md#习题)

<div data-mb-solution="ch19-ex01-answer" data-mb-for="ch19-ex01">

**解 19.1。** 对第一式，前件的真集是 $\{1,3\}$，后件是 $\{1\}$，差集只有 $3$。下一个点 $4$ 不坏，所以得 $F_4$，即 $\varphi_3$。第二式的差集为 $\{1,3\}$，第一个坏点是 $1$ 而 $2$ 不坏，所以得 $F_2$，即 $\varphi_1$。第三式的差集为 $\{2,3\}$，首坏点 $2$ 紧跟另一个坏点 $3$，所以只保留 $I_1$，即 $\psi_1$。每次只需找到最小差点并检查它的整数后继。

</div>

<div data-mb-solution="ch19-ex02-answer" data-mb-for="ch19-ex02">

**解 19.2。** $\neg\neg p$ 的真集为 $\{1,3\}$，与 $p$ 的差集为 $\{3\}$，所以 $\neg\neg p\to p$ 的正规形是 $\varphi_3$，真集为 $\{1,2,4\}$。编号最小的反例是 $3$。另一方面，$p$ 与 $\neg p$ 的差集为 $\{1\}$，故 $p\to\neg p$ 化为 $\varphi_1$；反方向的差集为 $\{2\}$，故 $\neg p\to p$ 化为 $\varphi_2$。两者析取的真集为 $\{2\}\cup\{1,3\}=I_3$，即 $\psi_3$，与单变量弱排中等价。这只是针对这个特定单变量代入的比较。

</div>

<div data-mb-solution="ch19-ex03-answer" data-mb-for="ch19-ex03">

**解 19.3。** 对 $A_1=p$，$\neg A_1\to A_1$ 的差集只有 $\{2\}$，其值为 $F_3=\{1,3\}$，已包含 $p$ 的真集。故 $A_2$ 的真集为 $F_3$。再对这个真集求否定，首坏点 $1$ 的下一点 $2$ 不坏，所以 $\neg A_2$ 的真集为 $F_2=\{2\}$；$\neg A_2\to A_2$ 的差集仍只有 $2$，所以它和 $A_2$ 一样为 $F_3$。因此 $A_3$ 的真集不变。$A_2$ 深度为二，$A_3$ 深度为四，而两者的最早反例都在编号 $2$，其未来仅有自己。深度给一个一般上界，不禁止某个深层构造已在很小的模型上暴露失败。

</div>

<div data-mb-solution="ch19-ex04-answer" data-mb-for="ch19-ex04">

**解 19.4。** $\psi_3$ 的真集为 $I_3=\{1,2,3\}$。限制偏序后有唯一严格关系 $3\preceq1$，世界 $2$ 独立，所以该偏序是一份二点链与一份单点的不交并。前者有三种上集（空、只含较高点、两点），后者有两种，上集代数共有 $3\cdot2=6$ 个元素。命题 19.4 给出这一限制就是规定 $\psi_3$ 为顶所取的商，$p$ 的像为 $\{1\}$，$\neg p$ 的像为 $\{2\}$。也可在相对偏序上直接算，世界 $3$ 仍看见 $1$，故不能额外放入 $\neg p$ 的真集。

</div>

<div data-mb-solution="ch19-ex05-answer" data-mb-for="ch19-ex05">

**解 19.5。** $\varphi_3$ 的真集为 $F_4=\{1,2,4\}$。在这份相对偏序中有 $4\preceq1,4\preceq2$，且 $1,2$ 不可比。若上集不包含 $4$，可任取 $\{1,2\}$ 的一个子集，共四种；若包含 $4$，则两种后续都必须包含，只剩全体。于是商有五个元素。练习 19.4 同样只保留三个世界，却有六个元素，因为其偏序的后续约束不同。商的运算取决于保留的整个未来关系，而不仅是世界数量。

</div>

## 第二十章

### 线性真值与有限压缩

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

**解 20.1。** 以行为前件、列为后件，最大值用整数三表示，由式 (20.1) 得

| 前件＼后件 | 0 | 1 | 2 | 3 |
|---|---:|---:|---:|---:|
| 0 | 3 | 3 | 3 | 3 |
| 1 | 0 | 3 | 3 | 3 |
| 2 | 0 | 1 | 3 | 3 |
| 3 | 0 | 1 | 2 | 3 |

否定取蕴涵的第零列，故依次是 $3,0,0,0$；再次取否定得到 $0,3,3,3$。对任何两个值 $a,b$，若 $a\le b$，表中 $a\Rightarrow b=3$；若 $a>b$，交换顺序的格子 $b\Rightarrow a=3$。两者的最大值恒为三，故预线性有效。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

**解 20.2。** 按上集大小标号，$p$ 值二、$q$ 值一、顶值三。先得 $v(p\to q)=1$、$v(q\to p)=3$，故
$$
v((p\to q)\to p)=1\Rightarrow2=3,\qquad
v((q\to p)\to q)=3\Rightarrow1=1.
$$
前式处处迫真（包括根），后式只在 $w_2$ 迫真（根不迫真）。直接用 Kripke 从句：$p\to q$ 在 $w_0,w_1$ 都被 $w_1$ 的 $p$ 真而 $q$ 假所否证；在 $w_2$ 成立。此时其迫真集合 $\{w_2\}$ 包含于 $p$ 的迫真集合，故以它为前件导向 $p$ 的蕴涵处处成立。另一方面 $q\to p$ 处处成立，所以再导向 $q$ 时，$w_0,w_1$ 都因自己迫真前件、却不迫真后件而失败；$w_2$ 当然成功。这与链代数计算一致。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

**解 20.3。** 在原链上 $p\Rightarrow q=1$，$q\Rightarrow r=1/5$，$\neg p=0$，再取析取和最外层蕴涵得到
$$
v((p\to q)\to((q\to r)\vee\neg p))
=1\Rightarrow(1/5)=1/5.
$$
式 (20.2) 的集合仅有 $0,1/5,7/10,1$ 四个不同值，从小到大标号为 $0,1,2,3$，原子新值为 $p,r$ 取一，$q$ 取二。在 $C_4$ 上相同计算得到外层 $3\Rightarrow1=1$，依旧非顶值。因为三种运算的输出只能是一个已有输入或顶元，端点及这些原子值已经提供了封闭子链，全部其它实数在该公式的论证中不会出现。保序重标号又保留所有比较分支，所以无需为保持原结果而保留那些实数。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

**解 20.4。** 由于 $b,c$ 线性可比，不妨 $b\le c$，于是 $b\vee c=c$。若 $a\le b$，两蕴涵都是顶值；若 $b<a\le c$，前者为 $b$，后者为顶值；若 $c<a$，前者为 $b$，后者为 $c$。三种情况都得到 $a\Rightarrow b\le a\Rightarrow c$，故右边的析取就是 $a\Rightarrow c$，与左边相同。从语义上，相应公式 $A\to(B\vee C)$ 与 $(A\to B)\vee(A\to C)$ 同值，互相蕴涵的合取恒为最大值；由定理 20.2 得在 $\mathrm{LC}$ 中可证等价。这里用线性保证 $b\vee c$ 本身就是两输入中较大的一项，并非一般格上的一个全新元素。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

**解 20.5。** 按 $p$ 值为 $0,1,2$ 的顺序，分别计算六个公式的取值函数如下：

| 公式 | $p=0$ | $p=1$ | $p=2$ |
|---|---:|---:|---:|
| $\bot$ | 0 | 0 | 0 |
| $\top$ | 2 | 2 | 2 |
| $p$ | 0 | 1 | 2 |
| $\neg p$ | 2 | 0 | 0 |
| $\neg\neg p$ | 0 | 2 | 2 |
| $p\vee\neg p$ | 2 | 1 | 2 |

六个取值三元组互不相同。若有两个公式在 $\mathrm{LC}$ 中互证，它们在所有链赋值中都相同，因为公式互相蕴涵且均为顶值恰等价于两值相等。表中没有相同的两行，所以两两不等价。对固定一个原子，定理 20.2 的检验链为三值链；从三个输入到三个输出的函数最多有 $3^3=27$ 个，故所有单变量互证等价类也至多二十七个。这里得到六的下界和二十七的上界，没有宣称已求出确切类数。

</div>

## 第二十一章

### 线性高度的严格公理层级

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

**解 21.1。** $\top\to p_2$ 与 $p_2$ 等价，故可写为
$$
B_2\equiv\neg p_1\vee(p_2\to p_1)\vee p_2.
$$
要使它取不到最大值，必须满足 $0<v(p_1)<v(p_2)<1_C$。$C_3$ 只有一个中间值，故不可能，有效。在 $C_4$ 中令 $p_1$ 取一、$p_2$ 取二，最大值为三，三个析取项便依次为零、一、二，整个值为二而非三。因此该公式不在 $C_4$ 上有效。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

**解 21.2。** 取 $p_1,p_2,p_3$ 依次迫真于 $\uparrow w_3,\uparrow w_2,\uparrow w_1$。各上集严格递增又非空、非整个框架，故式 (21.2) 就给 $B_3$ 失败。具体计算四项：$p_1\to\bot$ 的迫真集为空（任从一点均有未来迫真 $p_1$），$p_2\to p_1$ 的迫真集为 $\uparrow w_3$，$p_3\to p_2$ 的迫真集为 $\uparrow w_2$，而 $\top\to p_3$ 的迫真集为 $\uparrow w_1$。它们的并仍为 $\uparrow w_1$，不含根。

五个世界有六个真值、四个中间值。$B_5$ 失败需要五个中间值，因此不可能；$B_4$ 则可以失败，令 $p_1,\ldots,p_4$ 依次迫真于 $\uparrow w_4,\uparrow w_3,\uparrow w_2,\uparrow w_1$，四个非空真值在空集和整个框架之间严格递增即可。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

**解 21.3。** 取 $A_i\in T_i\setminus T_{i-1}$ 对 $i=1,2,3$。将 $B_3$ 中的 $p_1,p_2,p_3$ 依次代入 $A_3,A_2,A_1$，于是公式四项为
$$
A_3\to\bot,\qquad A_2\to A_3,\qquad A_1\to A_2,\qquad\top\to A_1.
$$
在 $T_0$ 的未来中，第一项的反例为 $T_3$（含 $A_3$，素理论不含 $\bot$）；第二项的反例为 $T_2$（含 $A_2$ 却不含 $A_3$）；第三项的反例为 $T_1$（含 $A_1$ 却不含 $A_2$）；第四项直接以 $T_0$ 本身为反例，因为它含顶公式却不含 $A_1$。真值引理把这些隶属事实转成各点的迫真事实，于是四个蕴涵在 $T_0$ 都失败，析取也失败。若典范模型的每个理论含全部 $B_3$ 实例，这就矛盾。在此证明中没有要求这四个理论是彼此紧邻的世界，严格包含已经够用。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

**解 21.4。** 两个原子加上两个端点至多给四个不同值，定理 20.2 直接推出：$C_4$ 上有效就必为 $\mathrm{LC}$ 的定理。仅检验 $C_3$ 不足，因为恰用两个原子的 $B_2$ 在 $C_3$ 恒取顶值，却在 $C_4$ 的赋值 $(1,2)$ 下取值二，从而不是 $\mathrm{LC}$ 定理。对于单变量情形，有限链值数改为三；仅二值不足，因为排中律 $B_1$ 在二值链上有效，却在三值链的中心值赋给 $p_1$ 时失败。这里不仅给定了充分的检验链大小，两个实例还分别给出必要的最坏情形大小。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

**解 21.5。** 六世界全序的上集形成七元链，恰有五个中间值。$B_m$ 的失败要求 $m$ 个不同中间值，故当 $1\le m\le5$ 时可按序从这些值中任取 $m$ 个赋给原子，得到根点反例；当 $m\ge6$ 时根点不可能失败，其他点的上锥不长于根点的上锥，也都不可能失败。因此其全框架有效性恰当且仅当 $m\ge6$。

若某个固定 $s$ 元有限非平凡链（$s\ge2$）的全部有效公式等于 $\mathrm{LC}$ 的定理集，考虑 $B_{s-1}$。它要求 $s-1$ 个不同中间值才失败，而这条链只有 $s-2$ 个中间值，所以在该链恒有效。但在 $C_{s+1}$ 上能让所有 $s-1$ 个原子取依次递增的中间值，公式失败，因此不可能是 $\mathrm{LC}$ 的定理，矛盾。每一个固定有限链都能这样构造区分公式。

</div>

## 第二十二章

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

**22.1 解。** 在根 $r$，前件 $p$ 尚不迫真，但后续 $v$ 迫真 $p$ 而不迫真 $q$，所以 $r\nVdash p\to q$，由 $v$ 作为失败见证。因为在 $r$ 自己还不能反驳蕴涵，所以剪枝时须保留一个这样的后续。在 $v$，前件已经迫真而后件不迫真，故 $v\nVdash p\to q$；当前世界自己就是见证，不需添加其他后续。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

**22.2 解。** 此处 $k=4,a=2$，因而世界树最大深度不超过二。由 (22.4)，世界数的精化上界是
$$
 (4)_0+(4)_1+(4)_2=1+4+4\cdot3=17 .
$$
只用每个节点分支最多四、深度最多二的粗界则是 $1+4+4^2=21$。精化界的改进来自沿任何边至少有一个此前需要新增见证的蕴涵的前件变为迫真，从而继续往下就少了至少一个需要添加的见证。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

**22.3 解。** 在 $v_1$，$p$ 迫真、$q$ 不迫真，因此 $p\to q$ 失败；而 $v_1$ 为极大世界，$q$ 在这个唯一后续不迫真，故 $q\to p$ 迫真。在 $v_2$ 则恰相反：$q\to p$ 失败、$p\to q$ 迫真。两叶都迫真析取。原根中两个蕴涵分别有不同的失败见证，所以析取失败。若只保留 $v_1$，则所有保留世界都不迫真 $q$，因此根反而迫真 $q\to p$ 和析取；若只保留 $v_2$，根反而迫真 $p\to q$ 和析取。故任意删去一个分支都会破坏这一反例。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

**22.4 解。** 不一定。取根 $w$ 与两个互不可比的极大后续 $u,v$；根不迫真任何原子。在 $u$ 迫真 $p,q$ 而不迫真 $r$；在 $v$ 迫真 $p,r$ 而不迫真 $q$。代入 $B=p,D_1=q,D_2=r$。于是 $v$ 见证 $p\to q$ 失败，$u$ 见证 $p\to r$ 失败，根自身不迫真 $p$，不能作为两者的局部见证。但没有任何一个后续同时迫真 $p$ 且既不迫真 $q$ 又不迫真 $r$。因此对两个失败蕴涵共用一个见证不是总能做到；构造时需要允许不同分支。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

**22.5 解。** 这些公式的子公式闭集不含任何蕴涵，即 $k=a=0$。定理22.2 的构造不会为根添加新节点，且保持全部相关公式的迫真记录。故任意反模型都可变成单世界反模型；也可直接由合取、析取的迫真定义看出它们只取决于当前原子赋值。排中律 $p\vee\neg p$ 展开为 $p\vee(p\to\bot)$，包含蕴涵，根不迫真 $p$ 时仍可能需要一个未来迫真 $p$ 的世界来反驳否定。在单世界中若 $p$ 不迫真，则 $p\to\bot$ 迫真；若 $p$ 迫真，则析取的左支已经迫真。因此排中律的反例不能取单世界。

</div>

## 第二十三章

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

**23.1 解。** 记 $E=p\to q$。
- 空类型局部一致：没有已迫真的公式违反第四项。它需要为 $E$ 添加见证，取严格超集 $U=\{p\}$，其中 $q$ 不在、$E$ 也不在、且有局部失败见证 $p$，故 $G(U)=1$，继而 $G(\varnothing)=1$。
- $\{q\}$ 局部不一致，因为后件 $q$ 已在类型中，却没有纳入 $E$。
- $\{p,E\}$ 局部不一致，因为蕴涵和前件都在类型中，却遗漏后件 $q$。
- $\{p,q,E\}$ 局部一致，蕴涵 $E$ 迫真，不需任何失败见证，故 $G(\{p,q,E\})=1$。

一致与否只涉及给定有限子公式集，而递归检验才处理未见证的未来条件。

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

**23.2 解。** 记 $E=p\to\bot$。任何真实类型不含 $\bot$，且不能同时含 $p,E$（否则由局部一致的蕴涵条件须含 $\bot$）。因此候选只有 $\varnothing,\{p\},\{E\}$。三者均可实现：
- $\{p\}$ 局部一致，$E$ 失败由当前节点的 $p$ 和不迫真 $\bot$ 见证，故 $G=1$。
- $\{E\}$ 局部一致，$E$ 已迫真，不需新增见证，故 $G=1$；单世界且不迫真 $p$ 即实现。
- $\varnothing$ 局部一致，但 $E$ 失败且当前不迫真 $p$，需要超集见证；取 $\{p\}$，已有 $G=1$，所以空类型也可实现，需在根之后安排迫真 $p$ 的后续。
故全部真实类型恰是这三个；$\{E\}$ 与空类型都当前不迫真 $p$，但后者额外要求一个未来见证。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

**23.3 解。** 记 $E_1=p\to q,E_2=q\to p,C=E_1\vee E_2$，于是 $\Sigma=\{p,q,E_1,E_2,C\}$。空型局部一致，两个蕴涵都需新增失败见证。为 $E_1$ 取 $U_1=\{p,E_2,C\}$，为 $E_2$ 取 $U_2=\{q,E_1,C\}$。第一型含 $p$、不含 $q$，$E_1$ 已有局部失败见证；$E_2$ 因后件 $p$ 迫真而在型中，$C$ 由析取条件在型中，所以局部一致且无需新增见证，$G(U_1)=1$。第二型同理 $G(U_2)=1$。于是两个要求均满足，$G(\varnothing)=1$。类型判定只要求每个失败蕴涵拥有某个后续，并不要求这些见证相互可比较或相同。可将两个见证分别作为根的不同子树连接。

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

**23.4 解。** 每次递归必须严格增加至少一个子式成员，因此沿栈最多发生 $m=50$ 次严格上升，若包括初始调用，层数最多 $m+1=51$。每层保存两个50位向量，即100位；这一部分最多 $51\cdot100=5100$ 位。还需保存当前子公式编号等信息，所以5100不是完整实现的全部内存，而是题中指定的类型位向量所占的界。这说明尤其没有必要在内存中保存所有 $2^{50}$ 种类型。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

**23.5 解。** 若存在反模型，则根类型必须包含 $p\to q$ 及 $p$，同时不含 $q$。但局部一致第四条规定，若蕴涵和其前件同时位于当前类型，则后件也必须在当前类型。因此该候选类型立即违反局部一致条件，不需要搜索任何超集见证，所有可能的反模型根型均不存在。由定理23.3 得 $\{p\to q,p\}\vdash q$。这种局部一致检查正是普通蕴涵消去规则在 Kripke 语义中的直接体现：对蕴涵检查的后续世界取当前世界本身，就可从前件与蕴涵迫真推出后件迫真。

</div>

## 第二十四章

<div data-mb-solution="ch24-ex01-answer" data-mb-for="ch24-ex01">

**解。** 设链的世界集为 $W$，单世界为 $s$。取 $R=W\times\{s\}$。原子相容由共同记录保证。对任意 $wRs$ 及后续 $u\ge w$，用单模型中的 $s\ge s$ 匹配，有 $uRs$；反方向单模型唯一后续是 $s$ 自己，用原链中的 $w\ge w$ 匹配即可。故三项条件均成立，$R$ 是双模拟。由命题24.2，任意链世界与 $s$ 对每个公式迫真一致。链的长度可以任意增加而不改变这个结果，所以不能依据这些公式理论恢复链长。这里用的是同一固定原子语言、相同原子记录。

</div>

<div data-mb-solution="ch24-ex02-answer" data-mb-for="ch24-ex02">

**解。** 在两个模型的不交并中记 $M_1:x<u$、$M_2:y<s,y<t$。原子记录为空的世界是 $x,y,t$，而 $u,s$ 的记录为 $\{p\}$。故 $\Pi_0$ 的两个等价类为 $E=\{x,y,t\}$ 与 $P=\{u,s\}$。逐一检查未来类，
$$
       S_0(x)=S_0(y)=\{E,P\},\quad
       S_0(u)=S_0(s)=\{P\},\quad
       S_0(t)=\{E\}.
$$
于是 $\Pi_1$ 是 $C=\{x,y\},P=\{u,s\},T=\{t\}$。下一层 $S_1(x)=\{C,P\}$ 而 $S_1(y)=\{C,P,T\}$，所以二根不属于 $R_2$。因为 $x,y$ 各可达 $p$ 的一个迫真点，均不迫真 $\neg p$。在 $x$ 的所有后续点中，没有一点迫真 $\neg p$，所以 $x\Vdash\neg\neg p$；在 $y$ 的后续点 $t$，因不再可能迫真 $p$，故 $t\Vdash\neg p$，于是 $y\nVdash\neg\neg p$。这给一个具体深度二的区分式。

</div>

<div data-mb-solution="ch24-ex03-answer" data-mb-for="ch24-ex03">

**解。** 选择第一模型中后续 $u\ge w$，其原子记录为 $\{p\}$，第二模型的两个后续是 $v$ 自己及 $t$，原子记录分别为空集、$\{p,q\}$，两者均不同于 $u$。对于 $v$，选择原子 $p$，它在 $u$ 迫真但在 $v$ 不迫真，令其进入 $\mathcal A$。对于 $t$，选择原子 $q$，它在 $t$ 迫真但在 $u$ 不迫真，令其进入 $\mathcal B$。则 (24.7) 中 $A=p,B=q$，所构造的公式为 $p\to q$。在 $w$ 处，后续 $u$ 迫真 $p$ 却不迫真 $q$，所以 $w\nVdash p\to q$。在 $v$ 处，当前点 $v$ 不迫真 $p$，唯一严格后续 $t$ 同时迫真 $p,q$，故 $v\Vdash p\to q$。深度为 $1+\max(0,0)=1$，果然区分这两个原子记录相同的根。

</div>

<div data-mb-solution="ch24-ex04-answer" data-mb-for="ch24-ex04">

**解。** $R_1$ 的原子条件保证 $R_1\subseteq R_0$。若已有 $R_d\subseteq R_{d-1}$（$d\ge1$），则对关联于 $R_{d+1}$ 的世界对，正反后续匹配使用 $R_d$，所以同样的后续见证也使用 $R_{d-1}$，原子记录又相同，故它们已关联于 $R_d$。归纳得 $R_{d+1}\subseteq R_d$，再用定理24.3，所有深度不超过 $d$ 的公式迫真一致。

反例可取一个不迫真 $p$ 的单点 $x$，以及一条两点链中不迫真 $p$ 的根 $y$，其上端迫真 $p$。两点当前都不迫真公式 $p$，所以在这个特定公式上相同。但 $y$ 的迫真 $p$ 后续无法由 $x$ 的任何后续匹配相同原子记录，因此 $x,y$ 不属于 $R_1$。公式 $\neg p$ 就在一方迫真一方不迫真。这说明只检查某一给定公式不能取代全部同深度公式的条件。

</div>

<div data-mb-solution="ch24-ex05-answer" data-mb-for="ch24-ex05">

**解。** 在关系的唯一关联对 $xRy$ 上，两点都不迫真原子 $p$，故原子相容。$x$ 的唯一后续是自己，选择 $y$ 自己即可匹配，故正向匹配成立。然而 $y$ 还有一个严格后续 $t$ 迫真 $p$。$x$ 的唯一后续 $x$ 不迫真 $p$，而关系也没有包含 $(x,t)$，所以反向匹配失败，关系不是双模拟。由直觉主义否定的规则，$x$ 的所有后续皆不迫真 $p$，故 $x\Vdash p\to\bot$。但 $t\ge y$ 迫真 $p$、不迫真 $\bot$，故 $y\nVdash p\to\bot$。因此深度一的 $\neg p$ 区分两者，表明只用单向匹配不够。

</div>

## 第二十五章

<div data-mb-solution="ch25-ex01-answer" data-mb-for="ch25-ex01">

**解。** 初始分割为 $C=\{r\},F=\{a,b\}$。后续类集合为 $S_0(r)=\{C,F\}$，$S_0(a)=S_0(b)=\{F\}$。两个上端原子记录一致、后续类也一致，所以新分割仍是 $\{C,F\}$，已稳定。由存在代表元定义，商有 $C\preceq F$，并由自反性有 $C\preceq C,F\preceq F$；没有 $F\preceq C$，因此为两点链。原子 $p$ 仅在 $F$ 迫真。对自然投影，若从 $r$ 要提升 $C$ 自身，则选择 $r$；若要提升 $F$，选择 $a$ 或 $b$；从 $a$ 或 $b$ 出发其像为 $F$，唯一需提升的是 $F$ 自身，选择对应的原世界即可。因此所有向上提升条件均满足。

</div>

<div data-mb-solution="ch25-ex02-answer" data-mb-for="ch25-ex02">

**解。** $a(r)=a(s)=\varnothing$，$a(t)=\{p\}$，所以 $\Pi_0=\{\{r,s\},\{t\}\}$。记两类为 $C,F$，则 $S_0(r)=S_0(s)=\{C,F\}$，$S_0(t)=\{F\}$。故下一次分割 $\Pi_1=\Pi_0$，稳定。商的不同两类间有 $C\preceq F$（由 $r\le t$ 或 $s\le t$），反向不成立，故得到两世界的链，仅上端迫真 $p$。因稳定分割类就是全部公式理论类（定理25.2），$r,s$ 对每个有限语法命题公式迫真一致，不论该公式蕴涵深度有多大。此例确实可以消去一层重复信息，但不能消去唯一迫真 $p$ 的上端。

</div>

<div data-mb-solution="ch25-ex03-answer" data-mb-for="ch25-ex03">

**解。** 初始分割为 $C=\{r,b\},F=\{a\}$，各世界的记录为
$$
 \begin{array}{c|c|c}
  w & a(w)&S_0(w)\\\hline
  r & \varnothing&\{C,F\}\\
  a & \{p\}&\{F\}\\
  b & \varnothing&\{C\}
 \end{array}
$$
因此 $r$ 和 $b$ 尽管原子记录为空，但后续类集合不同，下一层分开，得到 $\Pi_1=\{\{r\},\{a\},\{b\}\}$。全单点分割已经不能再细化，所以稳定商有三个点。商偏序仅将 $r<a,r<b$ 原有关系重命名；点数没有压缩。比如 $b\Vdash\neg p$ 而 $r\nVdash\neg p$，故合并这两点将错误地丢失一个深度一的区别。

</div>

<div data-mb-solution="ch25-ex04-answer" data-mb-for="ch25-ex04">

**解。** 从第一模型到第二模型定义
$$
                 R=\{(x,r),(x,s),(u,t)\}.
$$
原子记录显然相同。对 $(x,r)$，第一模型的后续为 $x,u$，分别在第二模型的后续中用 $r,t$ 匹配；第二模型的后续 $r,s,t$ 又可分别由 $x,x,u$ 匹配。对 $(x,s)$，两边的后续分别为 $x,u$ 和 $s,t$，按这两对就可双向匹配。最后 $(u,t)$ 的两边都只有自身后续，所以关系为双模拟。由命题24.2 两根同理论。

第一模型的两个不同原子记录各成一类；第二模型初始分割为 $C=\{r,s\},F=\{t\}$，且前两点均可到达两类、末点仅可到达 $F$，因此初始分割即稳定。共同最小商为两个点的链，根不迫真 $p$ 而上端迫真 $p$。它们确实不能同时压成一个点：在一个模型中根不迫真 $p$ 而又不迫真 $\neg p$，这可由有 $p$ 的上端看出；但单点模型若不迫真 $p$ 就必迫真 $\neg p$。与推论25.8 的最小性一致。

</div>

<div data-mb-solution="ch25-ex05-answer" data-mb-for="ch25-ex05">

**解。** 因所有世界的原子记录相同，$\Pi_0=\{W\}$ 只有一个类。由于偏序自反，对每个 $w$ 都有 $w\ge w$，所以 $S_0(w)=\{W\}$ 非空且完全相同。又每点原子值已相同，下一次分割仍为 $\{W\}$，故稳定商只有一个世界，并赋共同原子记录。由定理25.6，自然投影保留每个世界处每个命题公式的迫真结果。因此任一世界的全部理论都等于该单世界模型的理论。无论原模型含多少不可比点，其点数与分支形状在这种共同记录的特殊情形中都无法由这些公式辨认。

</div>

## 第二十六章

<div data-mb-solution="ch26-ex01-answer" data-mb-for="ch26-ex01">

**解 26.1。** 三点框架的每个子集给出一个核，且由测试 (26.2) 可找回子集，所以共有 $2^3=8$ 个。取 $S=\{m\}$ 时，$r,m$ 的被保留未来都恰为 $\{m\}$，而 $n$ 没有被保留的未来。故若 $m\notin U$，有 $j_S(U)=\{n\}$；若 $m\in U$，则 $j_S(U)=P$。两值再次应用 $j_S$ 均不变，所以固定真值恰为 $\{n\},P$，且 $j_S(\varnothing)=\{n\}$。

</div>

<div data-mb-solution="ch26-ex02-answer" data-mb-for="ch26-ex02">

**解 26.2。** 上集的否定满足 $x\in\neg U$ 当且仅当 $\uparrow x\cap U=\varnothing$。因此 $x\in\neg\neg U$ 当且仅当每个 $y\ge x$ 都有一个 $z\ge y$ 属于 $U$。若这成立，取 $y$ 为 $x$ 的极大未来，能选的 $z$ 只有 $y$，所以 $\uparrow x\cap M\subseteq U$。反过来，若所有这些极大未来都已在 $U$，对任意 $y\ge x$，有限性保证有极大点 $z\ge y$，它也在 $x$ 的未来，因而在 $U$。这正给出双重否定的条件，因此 $\neg\neg U=j_M(U)$。因为极大点集 $M$ 为上集，命题 26.3 给出保蕴涵。

</div>

<div data-mb-solution="ch26-ex03-answer" data-mb-for="ch26-ex03">

**解 26.3。** 对 $j_A(U)$，在 $x$ 处的判别 $\uparrow x\cap A\subseteq U$ 就是 $A\to U$ 的定义。对 $j_{P\setminus A}(U)$，若 $x\in A$，上闭性令 $\uparrow x\cap(P\setminus A)=\varnothing$，所以 $x$ 必被收入；若 $x\notin A$，$x$ 自己是需检验的点，故必须有 $x\in U$，而这也足够，因为 $U$ 向上闭。因而第二个真值恰为 $A\cup U$。由命题 26.3，第一个核总保蕴涵（$A$ 是上集）；第二个核保蕴涵恰当 $P\setminus A$ 也是上集，即没有一对 $x\le y$ 跨越从补集到 $A$ 的边界。

</div>

<div data-mb-solution="ch26-ex04-answer" data-mb-for="ch26-ex04">

**解 26.4。** 定理 26.2 给 $2^n$ 个核。命题 26.3 要求保蕴涵的核所选的 $S$ 是上集；在 $n$ 点链上，它要么为空，要么是由某个点起的整个尾段，故恰有 $n+1$ 个。尾段按包含构成一条链，核按逐点序把包含次序反过来，因而保蕴涵的核也构成一条 $n+1$ 元链。最小的是全部世界都保留的恒等核，最大的是一个世界也不保留、恒取全框架的核。

</div>

<div data-mb-solution="ch26-ex05-answer" data-mb-for="ch26-ex05">

**解 26.5。** 若 $j_S(U)=j_S(V)$，两边与 $S$ 相交并用命题 26.1，即得 $U\cap S=V\cap S$。反过来 (26.1) 只读取这个交集，所以相同交集给出相同的闭合真值。若 $s\notin S$，取 $U=D_s$、$V=D_s\cup\{s\}$；后者仍为上集，因为 $s$ 的所有严格未来都已在 $D_s$。这两个上集恰好只相差 $s$，因而与 $S$ 的交相同，在 $j_S$ 下被合并。故只有 $S=P$ 时有可能单射，而此时 $j_S$ 为恒等映射，确实单射。

</div>

## 第二十七章

<div data-mb-solution="ch27-ex01-answer" data-mb-for="ch27-ex01">

**解 27.1。** 二点链上每个世界都能看见 $t$，所以 $j_T(\varnothing)=\varnothing$。而 $t$ 的未来不含 $s$，$s$ 自己却在 $S$，故 $j_S(\varnothing)=\{t\}$。因此
$$
 (j_S\circ j_T)(\varnothing)=\{t\},\qquad
 (j_T\circ j_S)(\varnothing)=P .
$$
共同保留集为空，故共同上界恒取 $P$。第一种次序连空上集都未完成；反向次序中不存在 $t'\in T,s'\in S$ 满足 $t'\le s'$，所以 (27.1) 换序后的条件处处为空检查。它一次就恒取 $P$，与共同上界相同。

</div>

<div data-mb-solution="ch27-ex02-answer" data-mb-for="ch27-ex02">

**解 27.2。** 若 $S\subseteq T$，共同保留集为 $S$。先按原条件检查 $s\in S,t\in T,s\le t$，可取共同保留点 $u=s$；换序时若 $t\in T,s\in S,t\le s$，仍取 $u=s$。因此两个次序都满足定理 27.1，故均等于 $j_S$。也可完全用核的序：$j_T\le j_S$。由单调性和逐点序，两种复合都不大于 $j_S\circ j_S=j_S$；由扩张性，两种又都逐点不小于 $j_S$。合并得等号。

</div>

<div data-mb-solution="ch27-ex03-answer" data-mb-for="ch27-ex03">

**解 27.3。** 共同保留集为 $\{a\}$。取 $U=\{a,t\}$，它等于 $P\setminus\downarrow b$。$r$ 未来中的唯一共同保留点 $a$ 已在 $U$，所以 $r\in j_{S\cap T}(U)$。但 $s=r\in S$、$b\in T$ 且 $r\le s\le b$，而 $b\notin U$，所以 $r\notin (j_S\circ j_T)(U)$。检查反向次序：若 $v\in T$、$w\in S$，且 $v\le w$，只有 $v=w=a$ 这一种，因为没有 $T$ 中点在 $r$ 下方，$b,t$ 也都不在 $a$ 下方。该对有共同保留点 $a$，所以反向复合已经等于最小共同上界。

</div>

<div data-mb-solution="ch27-ex04-answer" data-mb-for="ch27-ex04">

**解 27.4。** 一次轮内先按偶数点检查，再按奇数点检查。从 $\varnothing$ 开始，逐轮在 $j_T,j_S$ 之后的结果分别是
$$
\begin{array}{c|l|l}
\text{轮} & j_T \text{ 之后} & j_S \text{ 之后} \\
1 & \varnothing & \{6\}\\
2 & \{5,6\} & \{4,5,6\}\\
3 & \{3,4,5,6\} & \{2,3,4,5,6\}\\
4 & P & P
\end{array}
$$
例如第二轮按 $T$ 检查时，$5$ 往后的偶点只有 $6$，已经保留；$4$ 自己却仍不在输入中，故不能继续向下。其余各格同样找该次闭合仍缺失的最高被保留点。由于 $S\cap T=\varnothing$，共同上界对空输入返回 $P$，故恰在第四轮第一次达到，与 $\lfloor6/2\rfloor+1=4$ 一致。

</div>

<div data-mb-solution="ch27-ex05-answer" data-mb-for="ch27-ex05">

**解 27.5。** 每个正整数的未来都有奇数也有偶数，所以空集在 $j_S$、$j_T$ 下都仍为空集。故交替任意多轮，从空集起也永远得到空集。但 $S\cap T=\varnothing$，使 $j_{S\cap T}(\varnothing)=P$。式 (27.2) 的展开仍适用，只是对任意 $m$ 都可以找一条长为 $2m$ 的交替严格链，有限高度的排除一步不再成立。并且此处不能照搬定理 26.2 对共同上界的识别：令 $l(\varnothing)=\varnothing$、$l(U)=P$（$U\ne\varnothing$），因为两个非空上集在这条链上必相交，$l$ 保交且是核。它同时支配两个核，却比恒取 $P$ 的 $j_{S\cap T}$ 小，故后者不是最小共同上界。

</div>

## 第二十八章

<div data-mb-solution="ch28-ex01-answer" data-mb-for="ch28-ex01">

**解 28.1。** 对固定 $U\subseteq\{a,b\}$，
$$
 (j\wedge k)(U)=(U\cup\{a\})\cap(U\cup\{b\})
 =U\cup(\{a\}\cap\{b\})=U .
$$
因此逐点交是恒等核，全部上集（这里就是所有子集）都是其不动点。$j$ 的固定点必须含 $a$，$k$ 的固定点必须含 $b$；空集两个都不固定，但被逐点交固定。故逐点交的固定点可以比两个固定点集的并还多，不能据此把核的交当作固定点集的简单并。

</div>

<div data-mb-solution="ch28-ex02-answer" data-mb-for="ch28-ex02">

**解 28.2。** 在 $0$ 上，逐次计算为
$$
 q_1(0)=a,\qquad q_2(0)=b,\qquad q_3(0)=1.
$$
$q_1$ 不是核，因为 $q_1(q_1(0))=b\ne a$；$q_2$ 也不是核，因为 $q_2(q_2(0))=q_2(b)=1\ne b$。$q_3$ 已在最小输入处取到顶元，由单调性在所有输入处都是 $1$，所以是核。任何支配 $q$ 的核 $l$ 都必须使 $l(0)$ 是 $q$-不动点（$q(l(0))\le l(l(0))=l(0)$，反向由扩张性）。$q$ 唯一不动点是 $1$，故 $l(0)=1$，于是 $l$ 也只能取常顶元映射。$q_3$ 是最小核闭包，且是第一次得到核的阶段。

</div>

<div data-mb-solution="ch28-ex03-answer" data-mb-for="ch28-ex03">

**解 28.3。** 有限复合 $r$ 是前核，且对每个固定的 $i$ 与任意输入 $x$，施行 $j_i$ 前的中间值不小于 $x$，所以这一轮的第 $i$ 步不小于 $j_i(x)$；后续又只扩大，故 $r\ge j_i$。若核 $l$ 同时支配所有 $j_i$，从初值 $x\le l(x)$ 起，任一步若输入 $y\le l(x)$，则 $j_i(y)\le l(l(x))=l(x)$。所以整个单循环 $r(x)\le l(x)$。据定理 28.3，$r$ 的最小核闭包会支配每个 $j_i$ 而不超过任何共同上界 $l$，因此恰是它们的并。与先枚举全部有限词的方式相比，这里已可用一个足够大的前核概括每个单字的约束。

</div>

<div data-mb-solution="ch28-ex04-answer" data-mb-for="ch28-ex04">

**解 28.4。** 各映射都是单调、扩张、幂等的，并由集合交并分配律保二元交。按逐点交公式，有
$$
 \left(\bigwedge_i j_i\right)(U)=U\cup\bigcap_i A_i .
$$
逐点并为 $U\cup\bigcup_i A_i$（当指标非空）；它本身已是核，且是逐点序最小的共同上界，所以不必再闭合。对空指标，交是常取 $X$ 的最大核，对应空交 $\bigcap_i A_i=X$；并是恒等的最小核，对应空并 $\bigcup_i A_i=\varnothing$。后一公式仍以核序的并为准，不能把空指标时的逐点格并误认为恒等映射。

</div>

<div data-mb-solution="ch28-ex05-answer" data-mb-for="ch28-ex05">

**解 28.5。** 每个 $j_i$ 固定 $0$，所以每个有限复合也固定 $0$，前核 (28.2) 在 $0$ 处取 $0$。从 $0$ 出发的迭代在后继步仍取 $0$，极限步所取的并也是一族零值之并，故共同上界的核固定 $0$。第十章练习 10.5 已证明任一固定 $0$ 的核均逐点不超过双重否定核，因此最小共同上界 $J$ 满足 $J(x)\le\neg\neg x$。也可以先对每个 $j_i$ 使用这一点，令双重否定成为它们的一个共同上界，再由 $J$ 的最小性得到同一结论。

</div>

## 第二十九章

<div data-mb-solution="ch29-ex01-answer" data-mb-for="ch29-ex01">

**解 29.1。** 当 $\gamma=\omega+1$，对所有有限 $n$ 有 $r_n((0,0))=(n,0)$，因为每一轮沿同一序数块走到奇位，再进入下一块的偶位。它们的上确界是 $(\omega,0)$，故
$$
 r_\omega((0,0))=(\omega,0),\qquad
 r_{\omega+1}((0,0))=\top .
$$
若把 $r$ 逐一施在递增序列 $((n,0))_{n\ge0}$ 上，得到 $(n+1,0)$，这些值的上确界仍是 $(\omega,0)$。若先取上确界，得到 $(\omega,0)$，再施 $r$ 却到 $\top$。两种次序输出不同，所以 $r$ 不保持这列的并。

</div>

<div data-mb-solution="ch29-ex02-answer" data-mb-for="ch29-ex02">

**解 29.2。** 此时只有有限编号的成对块，任一有限步仍为 $(n,0)$，没有到顶。到第 $\omega$ 步，所有这些 $(n,0)$ 的上确界是 $\top$：任一非顶元素至多位于某个有限编号的块，下一块的偶位就超过它。两核只共同固定顶元，所以共同上界是常顶元映射。由于 $r_\omega$ 单调且已在底元处取到顶元，它在所有输入处都取顶元，无需从其他输入再分别延长迭代。

</div>

<div data-mb-solution="ch29-ex03-answer" data-mb-for="ch29-ex03">

**解 29.3。** 由 (29.1)，在从底元出发的第 $\omega$、$\omega+1$、$\omega\cdot2$ 阶段，当前的序数块坐标依次是 $\omega,\omega+1,\omega\cdot2$，第二坐标全部为 $0$。它们都严格小于 $\gamma=\omega\cdot2+1$。第 $\omega\cdot2+1$ 阶段恰到 $\gamma$，所以值为 $\top$；具体从最后一对 $(\omega\cdot2,0)$ 出发，先去这一块的奇位，再因没有下一块而取顶元。$\omega$ 与 $\omega\cdot2$ 是非零极限阶段，值由此前上确界给出；$\omega+1$ 与 $\omega\cdot2+1$ 是后继阶段，执行的是一次复合。

</div>

<div data-mb-solution="ch29-ex04-answer" data-mb-for="ch29-ex04">

**解 29.4。** 向上取整核 $j_C$ 固定每个有限序数及 $\omega+1$，但 $j_C(\omega)=\omega+1$。因此对递增序列 $0,1,2,\ldots$，先各自取整再求并得到 $\omega$，而先取并再取整得到 $\omega+1$，两者不同。可是 $j_C$ 已经幂等，所以从它开始迭代，第一轮就得到核本身；作为支配自身的核，它显然是其最小核闭包。这说明保持可数递增并能保证 $\omega$ 阶段足够，却不是 $\omega$ 阶段或更早阶段已经足够的必要条件。

</div>

<div data-mb-solution="ch29-ex05-answer" data-mb-for="ch29-ex05">

**解 29.5。** 随 $n$ 增大，允许取整的点变少，结果逐点只能增大，故 $j_n$ 递增。对每个固定的有限序数 $k$，$j_n(k)=\max(n,k)$，逐点并等于 $\omega$；对 $\omega$ 本身，各 $j_n(\omega)=\omega+1$，对顶元均固定。记逐点并为 $q$，那么 $q(q(k))=q(\omega)=\omega+1>q(k)$，故不幂等；但 $q^2$ 已恒为顶元，是支配这族的核。任何共同上界核都必须支配 $q$，进而支配其第二次迭代（也可观察所有 $j_n$ 的共同不动点只有 $\omega+1$）。因此最小共同上界就是常顶元核。

</div>

## 第三十章

<div data-mb-solution="ch30-ex01-answer" data-mb-for="ch30-ex01">

**解 30.1。** 普通差 $U\setminus V=\{1\}$，其向下闭包为 $\{0,1\}$，向上闭包为 $\{1,2\}$。故
$$
 U\to V=\{2\},\qquad U\mathbin{\backslash_{\mathrm c}}V=\{1,2\}.
$$
另有 $\downarrow U=P$、$\uparrow(P\setminus U)=\uparrow\{0\}=P$，所以 $\neg U=\varnothing$、$\neg_{\mathrm c}U=P$。余蕴涵在 $2$ 成立，是因为它下方的 $1$ 在 $U$ 而不在 $V$；通常蕴涵在 $2$ 成立，却是因为 $2$ 之上的唯一世界 $2$ 自身不再有这个坏例。

</div>

<div data-mb-solution="ch30-ex02-answer" data-mb-for="ch30-ex02">

**解 30.2。** $U\setminus V=\{a\}$，其向下闭包为 $\{r,a\}$、向上闭包为 $\{a\}$，所以 $U\to V=\{b\}$、$U\mathbin{\backslash_{\mathrm c}}V=\{a\}$。而 $P\setminus(U\cup V)=\{r\}$，故 $P\mathbin{\backslash_{\mathrm c}}(U\cup V)=\uparrow\{r\}=P$。三个世界都可把 $r$ 作为过去见证：在它那里当然属于 $P$，但两个原子所用的真集都未出现。即使走到任一个分支顶，这个见证也不会消失。

</div>

<div data-mb-solution="ch30-ex03-answer" data-mb-for="ch30-ex03">

**解 30.3。** 取 $y=0$，则 $a\mathbin{\backslash_{\mathrm c}}b\le0$ 等价于 $a\le b\vee0=b$。对任意 $y$，$(a\vee c)\mathbin{\backslash_{\mathrm c}}b\le y$ 当且仅当 $a\vee c\le b\vee y$，即 $a,c$ 都不超过 $b\vee y$。再次使用伴随判据，等价于 $(a\mathbin{\backslash_{\mathrm c}}b)\vee(c\mathbin{\backslash_{\mathrm c}}b)\le y$。最后
$$
 (a\mathbin{\backslash_{\mathrm c}}b)\mathbin{\backslash_{\mathrm c}}c\le y
 \ \Longleftrightarrow\
 a\mathbin{\backslash_{\mathrm c}}b\le c\vee y
 \ \Longleftrightarrow\
 a\le b\vee c\vee y .
$$
这正是 $a\mathbin{\backslash_{\mathrm c}}(b\vee c)\le y$ 的条件。两个候选元素有完全相同的上界，因而相等。

</div>

<div data-mb-solution="ch30-ex04-answer" data-mb-for="ch30-ex04">

**解 30.4。** $(\mathbb R\setminus U)\cup V$ 恰为 $\mathbb R\setminus\{0\}$，本身开，所以就是 $U\to V$。若需要 $U\subseteq V\cup W$ 且 $W$ 开，只需 $W$ 含 $0$。假设有最小的这样的 $W$，它必须包含于每个 $(-1/n,1/n)$，故包含于 $\{0\}$，矛盾。有限偏序上的上集情形中，要求包含的是差集，且有最小上集 $\uparrow(U\setminus V)$；这里各备选上集的交仍是上集。实数开集即使各自含 $0$，可数次交也不必保住一个开邻域。

</div>

<div data-mb-solution="ch30-ex05-answer" data-mb-for="ch30-ex05">

**解 30.5。** 由 (30.3)，$\neg_{\mathrm c}\neg_{\mathrm c}U=\uparrow S$，其中 $S=P\setminus\uparrow(P\setminus U)$，也就是所有前驱（包括自身）都属于 $U$ 的世界。若 $m$ 极小且在 $U$ 中，只有自己是它的前驱，所以 $m\in S$。反过来，若 $x\in S$，有限性保证在 $x$ 之下可找一个极小点 $m$；因为 $x$ 的每个前驱都在 $U$，此 $m\in U\cap\min P$，所以 $x\in\uparrow(U\cap\min P)$。两方向给出 $\uparrow S=\uparrow(U\cap\min P)$。在叉形偏序中取 $U=\{a,b\}$；它不含唯一极小点 $r$，故双重余否定为空，严格小于 $U$。

</div>

## 第三十一章

<div data-mb-solution="ch31-ex01-answer" data-mb-for="ch31-ex01">

**解 31.1。** 单点映到顶点 $1$ 时，向上无其他点要抬，故可向上抬升；目标前驱 $0$ 没有原像，所以不能向下抬升。取 $U=Q,V=\{1\}$，则 $U\mathbin{\backslash_{\mathrm c}}V=Q$，其逆像是整个单点；但 $U,V$ 拉回后同为整个单点，余蕴涵为空。若单点映到 $0$，则向下可抬升，向上不能抬目标的 $1$。取 $U=\{1\},V=\varnothing$，则 $U\to V=\varnothing$，逆像为空；两个真集拉回后却都为空，在单点上为空蕴涵空，值为全体。这两例分别把两种性质拆开。

</div>

<div data-mb-solution="ch31-ex02-answer" data-mb-for="ch31-ex02">

**解 31.2。** 固定 $x$，若 $y=f(x)$，就可取 $x'=x$。若 $y>f(x)$，由满射找 $x'$ 使 $f(x')=y$；源为链且 $f$ 保序，$x'\le x$ 会导致 $f(x')\le f(x)$，故只能 $x'>x$。若 $y<f(x)$ 则反向论证，得到向下抬升。题中的目标 $U\to\varnothing=\varnothing$，$U\mathbin{\backslash_{\mathrm c}}\varnothing=U$。拉回 $U$ 得到源链的 $\{2\}$，其任一世界都有后继 $2$，故通常蕴涵空为 $\varnothing$；其余蕴涵空为 $\uparrow\{2\}=\{2\}$。两项都与先算后拉回相同。

</div>

<div data-mb-solution="ch31-ex03-answer" data-mb-for="ch31-ex03">

**解 31.3。** 顶点 $1$ 的主上集 $\{1\}$ 拉回为 $\{a\}$，所以世界映射必为 $f(a)=1$，$f(r)=f(b)=0$；直接代入三个上集可核对它的逆像就是 $h$。在 $a$ 的位置可用 $r$ 抬升目标前驱 $0$，其他向下请求全可用当前点本身，因此向下抬升成立。可是 $b$ 在源中极大，而 $f(b)=0$ 的上方有 $1$，在 $b$ 上方没有它的原像，所以向上抬升失败。由定理 31.1，$h$ 保持余蕴涵，不保持通常蕴涵。

</div>

<div data-mb-solution="ch31-ex04-answer" data-mb-for="ch31-ex04">

**解 31.4。** $x,s$ 初色相同，且各自的唯一后继就是自己，因此只看上方颜色时，两者每一轮的记录相同。向下却不同：$x$ 下面只有 $x$ 自己，$s$ 下面还有初色不同的 $r$，故双向细化第一轮就分开两者。公式 $\top\mathbin{\backslash_{\mathrm c}}p$ 问是否有一个 $p$ 不真的前驱。$r$ 是 $s$ 的这种前驱，所以 $s$ 满足此式；$x$ 及其唯一前驱都使 $p$ 真，故 $x$ 不满足。

</div>

<div data-mb-solution="ch31-ex05-answer" data-mb-for="ch31-ex05">

**解 31.5。** 取 $\phi=\top$、$\psi=p\vee\neg p$。在 $a$ 处 $p$ 真，在 $b$ 处没有未来的 $p$ 真世界，故 $\neg p$ 真；在 $r$ 处，当前 $p$ 假，但后继 $a$ 使 $\neg p$ 也假。于是 $\phi$ 的真集减 $\psi$ 的真集正是 $\{r\}$。通常蕴涵 $\phi\to\psi$ 的真集是 $P\setminus\downarrow\{r\}=\{a,b\}$，故只有 $r$ 有属于 $\{r\}$ 的后继（它自己）。余蕴涵 $\phi\mathbin{\backslash_{\mathrm c}}\psi$ 的真集为 $\uparrow\{r\}=P$，故所有点都有属于 $\{r\}$ 的前驱。

</div>

## 第三十二章

<div data-mb-solution="ch32-ex01-answer" data-mb-for="ch32-ex01">

**32.1** 先算 $(X\setminus(-1,1))\cup(-\infty,0)=(-\infty,0)\cup[1,\infty)$；取内部得 $p\to q$ 的真值 $(-\infty,0)\cup(1,\infty)$。点 $1$ 的任何小邻域都包含略小于 $1$ 而大于零的点，在那里 $p$ 成立而 $q$ 不成立，所以不能留下 $1$。另外 $\neg p$ 的真值为 $(-\infty,-1)\cup(1,\infty)$，并入 $p$ 的真值后，$p\vee\neg p$ 恰在 $\mathbb R\setminus\{-1,1\}$ 成立。补集的边界不能直接当成开真值的一部分。

</div>

<div data-mb-solution="ch32-ex02-answer" data-mb-for="ch32-ex02">

**32.2** 用两块 $V_1=(-\infty,1)$ 与 $V_2=(-1,\infty)$，它们的并为整个实数轴。在第一块迫使左项，在第二块迫使右项，而这正是析取的覆盖规则；无需两块采用同一个析取项。在全域上，左项漏掉 $[1,\infty)$，右项漏掉 $(-\infty,-1]$，故任何一项单独都不在全域成立。此例显示不能把存在一份局部析取覆盖误写成整域上的一个二选一。

</div>

<div data-mb-solution="ch32-ex03-answer" data-mb-for="ch32-ex03">

**32.3** 逐点相等条件是 $\max\{x,0\}=0$，得到点集 $(-\infty,0]$。等式在某开集上成立，要求两个截面限制到该开集后作为函数相同，亦即该开集整个落进这个点集。可用的开集之并是点集的内部 $(-\infty,0)$；虽然在 $0$ 这一点上两值相同，但任何关于 $0$ 的开邻域都含右侧正点，在这些点上的函数值不同，所以不能在任何这样的开邻域迫使整条等式。

</div>

<div data-mb-solution="ch32-ex04-answer" data-mb-for="ch32-ex04">

**32.4** 限制是唯一可能的函数；若每个覆盖块都有截面，则每块包含于 $O$，它们的并也包含于 $O$，因此能唯一拼接。包含于 $O$ 的开集的限制也仍包含在 $O$，故确为层。对某个开集 $W$，若 $W\cap O\ne\varnothing$，取子开集 $V=W\cap O$，它有唯一截面，却不迫使 $\bot$，故全称式在 $W$ 失败。若 $W\cap O=\varnothing$，唯一有截面可检的子开集是空开集，而它迫使 $\bot$；故全称式的真值开集为 $\operatorname{int}_X(X\setminus O)$。只查 $F(X)$ 会因为它为空而误判全域成立。

</div>

<div data-mb-solution="ch32-ex05-answer" data-mb-for="ch32-ex05">

**32.5** 取第一项的见证覆盖 $U=\bigcup_i V_i$，并取 $a_i\in F(V_i)$，使 $V_i\Vdash\phi(a_i)$。把第二项的全称检查应用到这个具体的 $V_i$ 和 $a_i$，得到 $V_i\Vdash\phi(a_i)\to\psi(a_i)$。在蕴涵的检查中选子开集 $V_i$ 自己，由前件得 $V_i\Vdash\psi(a_i)$。用同一份覆盖与同一列 $a_i$ 就满足新的存在式。整段推导只在每块单独使用 $a_i$，既没有将它们拼成全域截面，也没有要求重叠上相等。

</div>

## 第三十三章

<div data-mb-solution="ch33-ex01-answer" data-mb-for="ch33-ex01">

**33.1** 令 $O=\bigcup\{V\subseteq X:V\text{ 开},\,F(V)\ne\varnothing\}$。对任一开集 $W$，(33.2) 的全称条件是“每个 $V\subseteq W$ 上的任意 $F$-截面都属于初始子层”；这当且仅当 $W$ 的任何**非空**子开集没有截面。若 $W$ 交到 $O$，可选一个与 $W$ 相交且有截面的 $V_0$，将其截面限制在 $W\cap V_0$ 上，就违背该条件。若 $W$ 与 $O$ 不交，则条件成立；空集上的唯一截面不构成反例。所以允许的最大开集为 $\operatorname{int}_X(X\setminus O)$。

</div>

<div data-mb-solution="ch33-ex02-answer" data-mb-for="ch33-ex02">

**33.2** 在任一充分小的圆弧内写 $z=e^{i\theta}$，可以连续选择角度 $\theta$，于是 $e^{ik\theta/m}$ 是局部根。若有全局根，令 $r(t)=s(e^{2\pi it})e^{-2\pi ikt/m}$；它连续，而且 $r(t)^m=1$。有限的 $m$ 次单位根形成离散集，所以在连通区间上 $r(t)$ 常值。由 $s(e^{2\pi i})=s(1)$ 得 $e^{2\pi ik/m}=1$，即 $m$ 整除 $k$。反向若 $k=m\ell$，直接取连续函数 $s(z)=z^\ell$ 即可，包括 $\ell$ 为负整数时。

</div>

<div data-mb-solution="ch33-ex03-answer" data-mb-for="ch33-ex03">

**33.3** 在开集 $W$ 上，存在量词要求有覆盖，各块都有 $A$ 的截面，故各块都包含于 $V$，等价于 $W\subseteq V$。于是 $\exists_f A=1_V$。全称量词要求，对每个开集 $W'\subseteq W$，若 $W'\subseteq U$（即 $F(W')$ 有截面），就要 $W'\subseteq V$（使该截面在 $A(W')$）。这当且仅当 $W\cap U\subseteq V$，因为 $W\cap U$ 自己就是可以检查的子开集。最大的这样的开集是 $\operatorname{int}_X((X\setminus U)\cup V)$，故 $\forall_f A$ 对应这一开集。不能仅在 $W$ 本身检验 $F(W)$ 是否空。

</div>

<div data-mb-solution="ch33-ex04-answer" data-mb-for="ch33-ex04">

**33.4** 在该点上，$A$ 与 $B$ 各含一个真实见证，故 $\exists_f A=\exists_f B=1$。但 $A\cap B$ 没有点上的截面，故 $\exists_f(A\cap B)$ 是底子层，严格小于 $\exists_f A\cap\exists_f B$。反之 $\forall_f A$ 与 $\forall_f B$ 都是底子层，因为另一个元素违背全称条件；$A\vee B=F$，故 $\forall_f(A\vee B)=1$，严格大于 $\forall_f A\vee\forall_f B$。这里没有拼接冲突，两个失败都来自要求不同见证共享同一个量词位置。

</div>

<div data-mb-solution="ch33-ex05-answer" data-mb-for="ch33-ex05">

**33.5** 若一个芽来自 $\exists_f F$，选在 $x$ 邻域 $U$ 上代表它的截面 $g\in(\exists_f F)(U)$。在见证开覆盖中选含 $x$ 的一块，得到 $a$ 满足 $f(a)=g$ 在那一块的限制，于是 $a$ 的芽被 $f_x$ 送到所考察的芽。反向若一个芽来自某个 $a$ 的芽，可用 $f(a)$ 作目标芽的代表；这一截面以 $a$ 自身作局部原像，属于 $\exists_f F$。因此两个芽集相同。圆周的平方根在任何点附近都可解，所以每个 $f_x$ 满射；但整个圆的恒等截面没有全域平方根，故全域截面函数不满射。

</div>

## 第三十四章

<div data-mb-solution="ch34-ex01-answer" data-mb-for="ch34-ex01">

**34.1** $V=(-2,0)\cup(0,2)$ 在 $U$ 内只漏掉一个极限点 $0$；$U$ 中任意非空开块都碰到 $V$。但像 $(3,4)$ 这样的开区间在 $X$ 中与 $V$ 无交，所以它不在 $X$ 内稠密。在 $X$ 里计算有 $\overline V^X=\overline U^X=[-2,2]$，再取内点得到 $r(V)=r(U)=(-2,2)$。这说明两域有同一正则化并不意味着任一个在整个空间稠密。

</div>

<div data-mb-solution="ch34-ex02-answer" data-mb-for="ch34-ex02">

**34.2** 相容的局部常值函数可按点拼接；任取一个点，它位于某块开集中的小邻域，拼成的函数在这一邻域内与原函数相同而局部常值；唯一性由逐点确定。故它是普通层。令 $V=\mathbb R\setminus\{0\}$，在 $x<0$ 时赋 $0$，在 $x>0$ 时赋 $1$。这在 $V$ 上局部常值，但如能在 $\mathbb R$ 上延拓，包含 $0$ 的某小邻域应同值，该邻域同时有两种已指定的值，矛盾。$V$ 稠密开，故限制映射不满，稳定性失败。

</div>

<div data-mb-solution="ch34-ex03-answer" data-mb-for="ch34-ex03">

**34.3** 离散拓扑中每个子集都既开又闭，若 $V\subseteq U$ 在 $U$ 内稠密，则闭包仍是 $V$，因而 $V=U$。稳定性仅要求每个恒等限制是双射，任何层都满足。正则开格为 $\mathcal P(X)$，$r(U)=U$，站点的并是集合并，覆盖就是原来的普通覆盖。两份赋值 (34.3) 因此都逐项保持原截面和限制，没有删去任何待查的开集。

</div>

<div data-mb-solution="ch34-ex04-answer" data-mb-for="ch34-ex04">

**34.4** $R_1$ 和 $R_2$ 分别是正则开，它们的普通并 $V=R\setminus\{0\}$ 不是 $R$，但相对稠密，故正则开的并是 $r(V)=R$。给两个截面，由于重叠为空而 $F(\varnothing)$ 只有一个截面，它们自动相容。先把二者用普通层性质拼成 $V$ 上的截面，再由 $V\subseteq R$ 的稳定限制是双射，唯一延成 $R$ 上截面。仅普通层性质能保证的是第一步。

</div>

<div data-mb-solution="ch34-ex05-answer" data-mb-for="ch34-ex05">

**34.5** 对 $U=E$，有 $1_E(E)=\{*\}$；$U=\mathbb R$ 不包含于 $E$，故 $1_E(\mathbb R)=\varnothing$。所以这两个域之间的限制不是双射。将 $E$ 换成 $r(E)=\mathbb R$ 后得到终层 $1_{\mathbb R}$，每个开集上恰有一个截面，限制均为双射。原本已经包含于 $E$ 的开集仍只有原来的一个；新增截面恰出现于含 $0$ 的开集，包括全体 $\mathbb R$。

</div>

## 第三十五章

<div data-mb-solution="ch35-ex01-answer" data-mb-for="ch35-ex01">

**35.1** 固定任意开集 $U\subseteq\mathbb R$，取 $V=U\setminus\{0\}$。这是在 $U$ 内的稠密开集，终层的唯一截面在 $V$ 上属于 $1_{\mathbb R\setminus\{0\}}$，所以它在 $U$ 上属于稳定闭包。故闭包是整个终层。在 $U=\mathbb R$ 上，可用缺零点的整个稠密开集作证；在 $U=(0,1)$ 上，$U$ 自己原本就不含零，可以直接用 $V=U$ 作证，不必再缩小。

</div>

<div data-mb-solution="ch35-ex02-answer" data-mb-for="ch35-ex02">

**35.2** 固定 $U$，终层的截面符合 (35.3) 当且仅当不存在非空开块 $V\subseteq U$ 落在 $(-\infty,0)$ 中。这等价于 $U\cap(-\infty,0)=\varnothing$，因 $U$ 开又等价于 $U\subseteq(0,\infty)$；若 $U$ 含 $0$，任一含零的开邻域都含负数。因此补是 $1_{(0,\infty)}$，普通子层并是 $1_{\mathbb R\setminus\{0\}}$。将这个普通并作 (35.1) 的稳定闭包时，可在含零的域去掉零点取得稠密证据，于是零点在新的并里进入。

</div>

<div data-mb-solution="ch35-ex03-answer" data-mb-for="ch35-ex03">

**35.3** $\mathbb Q$ 与 $\mathbb R\setminus\mathbb Q$ 在通常实线上都稠密，但其交为空。命题 35.1 的保交证明中，任取一块非空开集，先与第一份见证相交；要使第二份稠密性还能保证碰上，得到的交必须仍有一块非空开集。两份见证若只是稠密集合，就不能从第一次相交得到这样的开块；普通层也没有在任意稠密子集上的限制值可用于下一步。因此“稠密开”不能弱为“稠密”。

</div>

<div data-mb-solution="ch35-ex04-answer" data-mb-for="ch35-ex04">

**35.4** 在 $Q$ 上计算时，合格开集 $V$ 必须包含于 $Q$，并检验 $(s|_Q)|_V=s|_V$ 是否在 $A(V)$ 中，故这些 $V$ 都包含于 $Q\cap W_A(s)$。反过来，任取原来的合格开集 $V\subseteq U$，交 $V\cap Q$ 通过限制仍合格；把这些交一起取并恰为 $Q\cap W_A(s)$。举例取终层、$A=1_{(-1,0)}$、$U=\mathbb R$、$Q=(-1,1)$：$s|_Q$ 不在 $A(Q)$，但成员区域为非空的 $(-1,0)$，全域的一个真假值没有捕捉到这个局部区域。

</div>

<div data-mb-solution="ch35-ex05-answer" data-mb-for="ch35-ex05">

**35.5** 若 $s\in R(U)\cap\overline B^{\,d}(U)$，取 $B$ 的稠密见证 $V$，则 $s|_V$ 也在 $R(V)$，故同一个 $V$ 同时见证 $R\cap B$。反向取 $s\in\overline{R\cap B}^{\,d}(U)$ 给的 $V$，立即知 $s\in\overline B^{\,d}(U)$；另一方面 $s|_V\in R(V)$，用 $R$ 的稳定性把这个**同一个限制**延成 $t\in R(U)$。因为 $t$ 与 $s$ 都是 $F(U)$ 中在 $V$ 上限制相同的截面，$F$ 的稳定性使 $t=s$，故 $s\in R(U)$。

</div>

## 第三十六章

<div data-mb-solution="ch36-ex01-answer" data-mb-for="ch36-ex01">

**36.1** 三个开集为 $\varnothing,\{q\},P$，各自的截面是空族、唯一的 $*$ 坐标，以及 $(0,*),(1,*)$。在 $p$ 处，原来两个 $p$ 坐标不等，所以不迫使 $0=1$。它们在 $q$ 的像相同，故 $p$ 不迫使 $\neg(0=1)$。但从 $p$ 可延到等式成立的 $q$，从 $q$ 本身也可取 $q$；所以在所有 $p$ 的未来中，没有一个迫使该等式的否定。这恰给 $p\Vdash\neg\neg(0=1)$。

</div>

<div data-mb-solution="ch36-ex02-answer" data-mb-for="ch36-ex02">

**36.2** $\{a,b\}$ 内两点不可比，兼容条件不给任何联系，故截面有 $(0,0),(0,1),(1,0),(1,1)$，分量按 $a,b$ 排列。含 $p$ 的开集只能是全集。若它的 $p$ 分量为 $0$，转移给 $(0,1)$；若为 $1$，转移给 $(1,0)$。所以这两份各有唯一延拓，$(0,0),(1,1)$ 则无延拓。不能把在不相交单点上自由拼好的截面，与在包含共同前驱的整个开集上能选到的截面混为一谈。

</div>

<div data-mb-solution="ch36-ex03-answer" data-mb-for="ch36-ex03">

**36.3** 重叠是 $\uparrow p\cap\uparrow q=\{a,b\}$，其中 $a,b$ 各自构成一个单点最小开集。两份截面在 $a$ 的限制按第一坐标都等于 $0$，却在 $b$ 的限制按第二坐标分别等于 $0,1$。若存在一个同时延拓它们的截面，该截面在 $b$ 应有唯一值，会同时被迫等于 $0,1$，矛盾。公共未来不必只有一个最小的公共上界；两份截面在交集相等的检验本来就应覆盖它的全部开块。

</div>

<div data-mb-solution="ch36-ex04-answer" data-mb-for="ch36-ex04">

**36.4** 在 $\{a,b\}$ 上，用 $\{a\},\{b\}$ 组成开覆盖，分别取见证 $0,1$；每个见证和自己相等，所以整个开集迫使存在式（这里也能把它们拼为一对）。$p$ 的最小开集是 $P$。任何覆盖 $P$ 的开块中必有一块含 $p$，这块就是 $P$，因此存在式必须在 $\uparrow p$ 有一个见证。它的 $p$ 坐标要在 $D(p)$，但后者为空，故不存在。每个终点有见证，并不替根凭空增加一个对象。

</div>

<div data-mb-solution="ch36-ex05-answer" data-mb-for="ch36-ex05">

**36.5** 可令 $D(p)=D(b)=\{0,1\}$，到 $b$ 用恒等，且 $D(a)=\{*\}$，到 $a$ 用常值。根 $p$ 上 $0,1$ 不同，所以不迫使等式。在 $a$ 两像相同，故根也不迫使等式的否定。但在 $b$ 两像不同，而 $b$ 已无更远处可使它们合并，于是在 $b$ 迫使否定。根若迫使双重否定，就要求任何未来都不迫使否定，已经有 $b$ 作反证。与两点链的区别在于这里还有一个永远不能合并的未来分支。

</div>

## 第三十七章

<div data-mb-solution="ch37-ex01-answer" data-mb-for="ch37-ex01">

**37.1** $q$ 是唯一极大点，$p$ 与 $q$ 各自的最小开集都包含它。于是两世界上的新对象集都是 $\{*\}$；转移只保留同一个 $q$ 坐标，为恒等。$\eta_p$ 把两个原对象都送进唯一的分量，故它们被识别；$\eta_q$ 是恒等，终点已有资料不变。不存在漏掉的积元组；问题在于把 $P$ 限制到稠密开 $\{q\}$ 后，两份旧截面的区别已经消失。

</div>

<div data-mb-solution="ch37-ex02-answer" data-mb-for="ch37-ex02">

**37.2** 原 $F(P)$ 由 $p$ 坐标决定，有 $r,s,t$ 三份。原 $F(\{a,b\})$ 是四个二值对，因为两个极大点彼此不可比。$\mathsf B F(P)$ 和 $\mathsf B F(\{a,b\})$ 都是同样四个二值对，二者之间的限制为恒等。$\eta_P$ 送 $r,s$ 到 $(0,0)$，送 $t$ 到 $(1,1)$；另两对 $(0,1),(1,0)$ 在稠密开上原本能取，却无原完整延拓，反射后各有唯一完整延拓。极大点资料本身没有丢掉，也没有添入第三个坐标。

</div>

<div data-mb-solution="ch37-ex03-answer" data-mb-for="ch37-ex03">

**37.3** $\neg_U\{a\}=\{b\}$：$b$ 没有通向 $a$ 的未来，而 $p,a$ 都有。再取一次否定得到 $\{a\}$，所以两个单点各自正则。$\{a,b\}$ 已含所有极大点，故其双重否定为 $P$；也可先得它的否定为空，再取否定得 $P$。因此两单点的正则开布尔并是 $P$，不是普通开集并 $\{a,b\}$。后者少了根，但根的所有极大未来在合并的资料里都在内，所以它属于由这批极大点所指定的正则开。

</div>

<div data-mb-solution="ch37-ex04-answer" data-mb-for="ch37-ex04">

**37.4** 在任一 $U$ 上，$\prod_{m\in\mathcal M(U)}(F(\{m\})\times G(\{m\}))$ 通过把各对的第一、第二分量分别收集，与两个积的直积双射；删去某些极大点与这项重排可交换。等化层在任一开集收取 $h_U(s)=k_U(s)$ 的截面，其层性由限制和拼接唯一性给出。反射后逐坐标正好要求 $h_{\{m\}}(s_m)=k_{\{m\}}(s_m)$ 对每个 $m\in\mathcal M(U)$，所以与先反射再等化所得集合相同。空开集的积是单点，乘积仍单点，两条限制的等化也取这一点，不另生例外。

</div>

<div data-mb-solution="ch37-ex05-answer" data-mb-for="ch37-ex05">

**37.5** 第一例令三处对象都是 $\{0,1\}$，两条转移均恒等。根的 (37.4) 是 $i\mapsto(i,i)$，确实单射但没有混合的两对，因此不稠密稳定。第二例令根的对象是 $\{0,1\}^2$，极大点还是 $\{0,1\}$；两条转移分别投影到第一、第二坐标。根的 (37.4) 送一个对到原对，是双射；两个极大处的单位映射同样为恒等，故稠密稳定。然而单个投影忘掉另一位，不是单射。共同保留全部极大坐标，和要求每条未来路线都独自保留旧资料，是不同的性质。

</div>

## 第三十八章

<div data-mb-solution="ch38-ex01-answer" data-mb-for="ch38-ex01">

**38.1** 把直觉主义否定先写作到 $\bot$ 的蕴涵，得到 $\square((\square p\wedge\square q)\to_{\mathrm c}\bot)$，也即 $\square\neg_{\mathrm c}(\square p\wedge\square q)$。若两点为 $w\prec v$，外盒在 $w$ 检查 $w,v$ 两处都不同时满足两个盒化原子；在 $w$ 的内盒分别看 $p,q$ 是否都在两点成立，在 $v$ 的内盒分别只看 $v$ 本身。所以根不能因为当下缺了一个原子便否定合取，还要排除未来同时得到它们。

</div>

<div data-mb-solution="ch38-ex02-answer" data-mb-for="ch38-ex02">

**38.2** 在 $w\prec v$ 上令 $p$ 只在 $v$ 真，$q$ 处处假。根处的 $\square p$ 为假，因为须包含 $w$；根处材料蕴涵 $\square p\to_{\mathrm c}\square q$ 因前件假而真。可是在终点 $v$，$\square p$ 真而 $\square q$ 假，故该材料蕴涵在那里为假。加上最外盒后根必须同时检查 $w,v$，于是正确译式在根处假。遗漏的盒子恰是直觉主义蕴涵对所有未来的那一次量化。

</div>

<div data-mb-solution="ch38-ex03-answer" data-mb-for="ch38-ex03">

**38.3** 两个点的未来均为整个两点集合，其中一个点使 $p$ 假，所以 $\square p$ 在两点都假，$V^\square(p)=\varnothing$。相互可达取商得到一个类，原盒化赋值在这个唯一类仍为假。直觉主义语义使用的是盒化后的持久原子，而不是原来逐点的模态赋值；真值已在这一类中一致，所以不需要在商里同时保存一个真点和一个假点。对复合直觉主义式的商比较由公式归纳保证。

</div>

<div data-mb-solution="ch38-ex04-answer" data-mb-for="ch38-ex04">

**38.4** 若 $B$ 沿关系持久，在 $w$ 处真便在每个 $v\succeq w$ 真，即 $w\models\square B$；反向由自反性在盒中取 $v=w$。若 $B$ 与 $\square B$ 在各点等价，则由 $w\models B$ 转为 $w\models\square B$，继而直接得到所有未来满足 $B$。两向等价和对应持久性的这段计算只需自反性，并不额外用传递。一般盒子式本身持久用的却是传递性：从未来再看的点仍是根的未来。正是那一步使翻译命题中的盒化原子先自动变成持久资料。

</div>

<div data-mb-solution="ch38-ex05-answer" data-mb-for="ch38-ex05">

**38.5** 在两点彼此可达的框架，第一份赋值让 $p$ 只在一处真，第二份让它两处都假，其它原子在两份中一致。两份都有 $V^\square(p)=\varnothing$。第一份中每个点都看得到至少一个真点，故 $\Diamond p$ 在两点皆真，$\square\Diamond p$ 也皆真；第二份没有真点，故两者皆假。盒子式是持久的，但由 (38.3) 所有直觉主义译式只依赖盒化赋值，必在这两份模型中同真同假。因此该稳定式无法处处等价于一个译式。

</div>

## 第三十九章

<div data-mb-solution="ch39-ex01-answer" data-mb-for="ch39-ex01">

**39.1** 在 $v$ 处未来只有 $v,t$。$p\to_{\mathrm c}\square p$ 在 $v$ 因 $p$ 假而真，在 $t$ 因唯一未来是 $t$ 且 $p$ 真而也真，故 $\square(p\to_{\mathrm c}\square p)$ 在 $v$ 真。但 $p$ 在 $v$ 假，所以内层蕴涵 $\square(p\to_{\mathrm c}\square p)\to_{\mathrm c}p$ 在 $v$ 假。最外盒子无论在 $w$ 还是在 $v$ 都必须检查这个点，故都为假；因此整个 (39.1) 在两处不是反例。取 $t$ 作为极大假点会出错，它并不是假点。

</div>

<div data-mb-solution="ch39-ex02-answer" data-mb-for="ch39-ex02">

**39.2** $b$ 看得到 $a$，后者的 $p$ 假，所以 $b$ 的 $\square p$ 假，尽管 $p$ 在 $b$ 真。于是从 $a$ 查看 $\square(p\to_{\mathrm c}\square p)$ 时会在 $b$ 遇到失败。内层蕴涵在 $a$ 因前件假而真，在其未来 $b,t$ 因后件 $p$ 真而都真。故最外盒子在 $a$ 真，而结论 $p$ 假，原公式失败。$t$ 只有真值，不能取消已有的 $b$ 对内层盒子的反例，也不破坏最外盒子的内容。

</div>

<div data-mb-solution="ch39-ex03-answer" data-mb-for="ch39-ex03">

**39.3** 从任意自然数 $w$ 都可取一个不小于它的奇数 $u$，那里 $p$ 真，但下一偶数 $u+1$ 使 $p$ 假。故 $p\to_{\mathrm c}\square p$ 在 $u$ 假，$\square(p\to_{\mathrm c}\square p)$ 在任意 $w$ 都假。因此内层蕴涵在所有点都真，最外盒子也处处真，整个公式的真值与 $p$ 相同：恰在所有偶数点失败。这是一张反对称框架；失效源于有严格无限上升链，取不到极大假点，而不是因为两个世界能彼此可达。

</div>

<div data-mb-solution="ch39-ex04-answer" data-mb-for="ch39-ex04">

**39.4** 若非空子集只含根，根就是极大元。否则任选一个非根元素所在的分支，在这条有限链中取属于子集的最上一个。别的分支除根外都与它不可比，根又在它下方，所以选中的点在整个子集内已经极大。可以选越来越长的分支得到任意长的有限链，却不能把不同分支拼成一条无限严格上升链：一旦离开根，能看见的未来只在那个有限分支内。由命题 39.1，这个无限框架仍验证公式。

</div>

<div data-mb-solution="ch39-ex05-answer" data-mb-for="ch39-ex05">

**39.5** 取 $w\prec v$，只令 $p$ 在 $v$ 真。根处 $\square p$ 假；$\square\neg_{\mathrm c}\square p$ 也假，因为在 $v$ 有 $\square p$ 真。故译式 $\square p\vee\square\neg_{\mathrm c}\square p$ 在 $w$ 假。该框架却是有限偏序，任何赋值下的非空假点子集都有极大点，按命题 39.1 验证 $\mathsf{Grz}(p)$。前一结论针对特定的排中译式，后一结论针对另一个公式的所有赋值，两种量化对象都不同，不发生冲突。

</div>

## 第四十章

<div data-mb-solution="ch40-ex01-answer" data-mb-for="ch40-ex01">

**40.1** $p$ 在此处假、彼处真，故值为 $1$。否定只看彼处的真值，于是 $\neg p$ 两处都假，值 $0$；再否定这个两处皆假的公式，得 $\neg\neg p$ 两处真，值 $2$。析取取最大，所以 $p\lor\neg p$ 的值是 $\max(1,0)=1$。只用原子 $p$ 就已经反驳“最终为真等于现在为真”，排中式本身又给出另一个这样的例子。双重否定为真，并不会在此处造出原来缺少的事实。

</div>

<div data-mb-solution="ch40-ex02-answer" data-mb-for="ch40-ex02">

**40.2** 空理论下两个全候选都满足，但 $\{p\}$ 有真子集解释 $(\varnothing,\{p\})$，所以只有 $\varnothing$ 平衡。对 $\{p\lor\neg p\}$，全候选仍两个都满足，因为全解释为经典解释。可是当后坐标是 $\{p\}$ 时，唯一真子集使 $p$ 在此处假、$\neg p$ 在两处假，故此处析取失败；这样 $\{p\}$ 也平衡。两理论都不限制经典候选，却限制了相同候选下可作为反证的早期世界，因此答案集不同。

</div>

<div data-mb-solution="ch40-ex03-answer" data-mb-for="ch40-ex03">

**40.3** 对 $T=\varnothing$，两个否定都留下前件为空的规则，约化闭包为 $\{p,q\}$，不是候选。对 $T=\{p\}$，只剩事实 $p$，闭包为 $\{p\}$；对 $T=\{q\}$ 对称。对 $T=\{p,q\}$，两规则均被删除，闭包是空集，候选不平衡。加入事实 $p$ 后，原来 $\{q\}$ 的约化闭包变成 $\{p,q\}$，已不等于该候选；原来 $\{p\}$ 的闭包不变。空候选的闭包仍有两点，两点候选的闭包只变成 $\{p\}$，所以无新增答案。

</div>

<div data-mb-solution="ch40-ex04-answer" data-mb-for="ch40-ex04">

**40.4** 理论不含负条件，任何候选的约化都等于原理论。若无事实，从空集开始两条规则均不触发，闭包就是 $\varnothing$，故唯一平衡模型为空。加入事实 $p$ 后，第一轮能得到 $\{p\}$，但这不是闭包，因为规则 $p\to q$ 有已满足的前件却没有结论 $q$。再运行一轮给 $\{p,q\}$，此后两条规则都满足，才可以停止。候选 $T$ 的极小比较是在正模型里进行，不是在迭代任意半途状态里进行。

</div>

<div data-mb-solution="ch40-ex05-answer" data-mb-for="ch40-ex05">

**40.5** 固定一个不包含 $q$ 的候选，约化保留事实 $p$，把第二条改为 $p\to r$，保留第三条 $r\to q$。最小闭包为 $\{p,r,q\}$，含 $q$，因此不等于给定的候选。若 $T$ 包含 $q$，第二条整条删除，余下事实 $p$ 与 $r\to q$；从空集只会推出 $p$，没有来源产生 $r$，故最小闭包为 $\{p\}$，又不等于候选。所有候选在此分成两类，两类都不能等于自己的约化最小模型，故无平衡模型。

</div>

## 第四十一章

<div data-mb-solution="ch41-ex01-answer" data-mb-for="ch41-ex01">

**41.1** 两个公式在任一全解释中都真，故经典等价。但 $(\varnothing,\{p\})$ 在此处满足 $\top$，不满足 $p\lor\neg p$：$p$ 此处假，否定因彼处有 $p$ 也假。全解释 $(\{p\},\{p\})$ 两边都满足，故用第二种上下文构造，$H=\varnothing$、$B=\{p\}$。唯一可能加的 $p\to p$ 恒真，可以删掉。此时已可直接区分平衡性：候选 $\{p\}$ 在排中式一边平衡，在 $\top$ 一边有真子集挑战而不平衡，所以无须真正加规则。

</div>

<div data-mb-solution="ch41-ex02-answer" data-mb-for="ch41-ex02">

**41.2** 加入双向蕴涵后，两个单点全候选分别违反其中一条，空全候选仍违反两套原理论。两点全候选 $T=\{p,q\}$ 在两边都满足所有公式。对固定此 $T$，双向蕴涵迫使此处有 $p$ 就有 $q$、有 $q$ 就有 $p$，所以真子集挑战只剩 $(\varnothing,T)$。在否定规则侧此解释满足所有式子，排除 $T$；在析取侧它不满足析取，因此 $T$ 平衡。该区别解释的前坐标为空而后坐标非空，正因不是全解释，单看经典赋值才看不到它。

</div>

<div data-mb-solution="ch41-ex03-answer" data-mb-for="ch41-ex03">

**41.3** 取 $\Sigma=\{a,b\to c,c\to b\}$。事实保住 $a$，一旦此处出现 $b$ 或 $c$ 就把另一个拉进来。于是固定 $T=\{a,b,c\}$ 时，只能取 $\{a\}$ 或 $\{a,b,c\}$；这两个解释也都在彼处满足规则。若漏掉 $c\to b$，前坐标 $\{a,c\}$ 就额外满足剩下的事实与蕴涵：在此处 $b$ 为假，未触发 $b\to c$；在彼处两者都真。反向约束不是排版重复，而是确实排除多出来的一类前坐标。

</div>

<div data-mb-solution="ch41-ex04-answer" data-mb-for="ch41-ex04">

**41.4** 在固定 HT 解释中，$\neg(A\lor B)$ 的真值为两处真，恰当彼处的 $A\lor B$ 假，即两个支在彼处都假。这个条件也恰是 $\neg A,\neg B$ 同时两处真的条件，否则合取两处假。故两式 HT 等价，由定理可以强等价替换。对 $p$ 与 $\neg\neg p$，取 $(\varnothing,\{p\})$；$p$ 在此处假，而双重否定两处真，已违反 HT 等价。甚至无须加规则：单条事实 $p$ 的平衡模型是 $\{p\}$，单条 $\neg\neg p$ 中该候选被此真子集解释排除，空候选又不满足，因此没有平衡模型。

</div>

<div data-mb-solution="ch41-ex05-answer" data-mb-for="ch41-ex05">

**41.5** 把 $B$ 枚举为 $b_1,\ldots,b_k$。当 $k\ge2$，保留 $H$ 的事实，再用 $b_i\to b_{i+1}$ 对 $1\le i<k$，并补上 $b_k\to b_1$。如果此处出现任意 $b_i$，沿环迭代便得到其余所有原子；若没出现，一条蕴涵都不触发。彼处本来含全部 $B$，始终满足环。这样合格前坐标仍只有 $H,T$。若 $k=1$，$H$ 与 $T$ 已经是所有包含事实 $H$ 的可能前坐标，因此连恒真自环也可省去。

</div>

## 第四十二章

<div data-mb-solution="ch42-ex01-answer" data-mb-for="ch42-ex01">

**42.1** 若 $x$ 对参数新鲜，存在体译为 $R(x)\lor K$，存在量词原位保留；内层、外层的两次否定都改成蕴涵到 $K$。因此整个译式是 $((\exists x(R(x)\lor K))\to K)\to K$。若 $x$ 在 $K$ 中自由出现，先把原来 $\exists x$ 的束缚名和它所绑定的 $R$ 中的位置改为新名字 $y$，得 $((\exists y(R(y)\lor K))\to K)\to K$。新增任何一份 $K$ 的原有自由 $x$ 都不会被存在量词管住。

</div>

<div data-mb-solution="ch42-ex02-answer" data-mb-for="ch42-ex02">

**42.2** 先将 $B=\forall xQ(x)$ 改写成 $\forall yQ(y)$，其中 $y$ 不出现在 $K$ 中。合法译式是 $\forall y(Q(y)\lor P(x))$；这里 $x$ 仍自由，而 $y$ 被全称量词绑定。如果直接写 $\forall x(Q(x)\lor P(x))$，原来作为固定参数放入的 $P(x)$ 也被该量词绑定，式中没有自由的 $x$，因此不再使用同一个固定参数值。束缚变量改名不能改变自由变量集，这两式的差异不是仅仅更换束缚字母。

</div>

<div data-mb-solution="ch42-ex03-answer" data-mb-for="ch42-ex03">

**42.3** 目标是 $\exists y((R(y)\lor K)\to(S(y)\lor K))$，先选不在 $K$ 中自由出现的新变量 $z$。在仍假设 $K$ 的推导中暂许 $R(z)\lor K$，由外部假设直接引入右支得 $S(z)\lor K$，解除临时假设即得到 $(R(z)\lor K)\to(S(z)\lor K)$。最后以 $z$ 为见证作存在引入，结论不再有自由的 $z$。这一步并没有在证明其他东西时任意挑定一个见证，而是明确把这个已证的实例包装进存在量词。

</div>

<div data-mb-solution="ch42-ex04-answer" data-mb-for="ch42-ex04">

**42.4** 已有 $(R(t))^K=R(t)\lor K$，分解 $t=s\lor K$ 的两支。若 $t=s$，原等号消去可把 $R(t)\lor K$ 中只属于原待替换位置的 $t$ 换到 $s$，得到 $R(s)\lor K$；可用一个对 $K$ 新鲜的代换占位名，使被包装的 $K$ 不动。若 $K$ 成立，则直接引入 $R(s)\lor K$ 的右支。第二支一般不能只从 $K$ 推出未翻译的 $R(s)$，例如某模型可有 $K$ 真而 $R(s)$ 假；需要的是译后析取而不是未翻译的原子式。

</div>

<div data-mb-solution="ch42-ex05-answer" data-mb-for="ch42-ex05">

**42.5** 原证明先用 $p$ 和作为 $p\to\bot$ 的 $\neg p$ 得 $\bot$，再用爆炸推出 $q$。译后两个前提是 $p\lor K$ 与 $(p\lor K)\to K$；一次蕴涵消去得到 $K$，再将它作为右支引入 $q\lor K$。这一步不是从 $K$ 宣称 $q$ 真，而是用译后目标中本来就有的参数支。该小推导直接展示“一边把矛盾换成目标，另一边把目标放进每个原子”怎样共同保住爆炸步骤。

</div>

## 第四十三章

<div data-mb-solution="ch43-ex01-answer" data-mb-for="ch43-ex01">

**43.1** 从 $(D\to E)\lor K$ 推出 $(D\lor K)\to(E\lor K)$ 不需任何可判定性：右支 $K$ 成立时总能完成输出，左支 $D\to E$ 成立时再对输入分支，$D$ 给 $E$，$K$ 保持为右支。另向在 $D\lor\neg D$ 上分支。若 $\neg D$，直接得 $D\to E$；若 $D$，左边施于该左支输入得到 $E\lor K$。前一支 $E$ 让 $D\to E$ 成立，后一支直接是所需 $K$。没有一步需要先问 $E$ 真不真，只有内部箭头的前件用到了可判定性。

</div>

<div data-mb-solution="ch43-ex02-answer" data-mb-for="ch43-ex02">

**43.2** 三元链上 $c>0$，故 $P\to Q=c\to0=0$，原式与参数的析取值为 $0\lor c=c$。译后的两个原子值是 $P\lor K=c$ 与 $Q\lor K=c$，于是译后蕴涵为 $c\to c=1$。二者不同，说明不能对任意原子赋值偷用引理 43.1 的蕴涵步骤。在此例 $P\lor\neg P=c\lor0=c<1$，正缺前件的可判定性。算术中的等号另有归纳证明可判定，不属于这个任意赋值的情形。

</div>

<div data-mb-solution="ch43-ex03-answer" data-mb-for="ch43-ex03">

**43.3** 假设 $\exists x(D(x)\lor K)$，以鲜变量取见证并在 $D$ 或 $K$ 上分支；第一支存在引入得 $\exists xD(x)$，第二支直接引入右支，结论不保留见证。反向对 $(\exists xD(x))\lor K$ 分支：有见证就添析取左支再存在引入；有固定的 $K$ 就取任意一个对象，将 $K$ 作右支再存在引入。若让 $K=P(x)$ 含待束缚的自由 $x$，取两点域 $\{0,1\}$，仅 $P(1)$ 真且 $D(x)=\bot$。此时左式 $\exists xP(x)$ 真，而右式在自由 $x=0$ 的赋值下是假的 $P(0)$，故错误地让量词捕获参数会破坏结论。

</div>

<div data-mb-solution="ch43-ex04-answer" data-mb-for="ch43-ex04">

**43.4** 新的归纳体是 $D^K(x)=\exists y((y+y=x)\lor K)$，这里可给 $y$ 改名但因 $K$ 闭合不会捕获其自由变量。因为归纳公理外面的 $\land,\to,\forall$ 都与参数翻译交换，它正好成为以 $D^K$ 为体的原样归纳公理。$\mathrm{HA}$ 对每个公式均有归纳实例，但该实例是从基例和后继步骤导出全称断言的条件句，并不单独断言后继步骤成立；因此不能省去前提推出“所有数都偶”。参数翻译保住的是这一原有条件推理。

</div>

<div data-mb-solution="ch43-ex05-answer" data-mb-for="ch43-ex05">

**43.5** 一致替换后，若 $c$ 原本受额外公理 $c=0$ 约束，那个用到的公理会变成含自由变量的假设 $z=0$。全称引入要求 $z$ 不在未解除假设中自由出现，所以不能从只在 $z=0$ 前提下得到的见证句推得任意 $z$ 的断言。例如从 $c=0$ 可得 $\exists x(c=0\land x=0)$，不能把这当成关于所有 $z$ 的存在结论。定理所用的新常项没有附加公理，因此替换后没有这个残留约束，才可以将特定书写的参数退回任意对象。

</div>

## 第四十四章

<div data-mb-solution="ch44-ex01-answer" data-mb-for="ch44-ex01">

**44.1** 取 $\sigma(p)=\sigma(q)=\top$，其余变量恒等。代入前提是 $\top\land\top$，当然是定理；在 $p\land q$ 下可分别推出 $p,q$，故两者均与 $\top$ 等价。若 $\tau$ 合一前提，则 $\tau(p),\tau(q)$ 各自都是定理，都可证等价于 $(\tau\circ\sigma)$ 在各处取到的 $\top$；在其余变量处两份代入恰相同。若擅改 $r$，前提不保证 $r$，例如取一点估值 $p=q=\top,r=\bot$，便反驳前提下的等价 $r\leftrightarrow\top$，不能再用引理 44.1 处理含 $r$ 的结论。

</div>

<div data-mb-solution="ch44-ex02-answer" data-mb-for="ch44-ex02">

**44.2** 设 $\vdash\tau(p)\lor\tau(q)$。析取性质保证两份代入后的公式至少一份是定理，因此规则可容许。取 $p$ 假 $q$ 真的一点估值，前提真而第一结论假；取 $p$ 真 $q$ 假的一点估值，则第二结论假。由可靠性，没有任一结论能在不分情况时由前提推出。若前提有射影合一子，定理 44.2 应从可容许性选出一条真的前提推导；两份反模型使这不可能，所以 $p\lor q$ 不是射影公式。

</div>

<div data-mb-solution="ch44-ex03-answer" data-mb-for="ch44-ex03">

**44.3** 代入 $A$ 得 $q\leftrightarrow q$，这是定理。原前提已经给出 $p\leftrightarrow q$，也当然允许 $q\leftrightarrow q$，所以满足两条射影条件。复合 $(\tau\circ\sigma)(p)=(\tau\circ\sigma)(q)=v\land u$，因为先写出的 $\sigma(p),\sigma(q)$ 都是 $q$。$\tau(p)=u\land v$ 和这个值并不是同一字串，但两向推导由合取消去和引入立即得到；$\tau(q)$ 与复合值原就相同。故这里验证的是可证等价的实例关系，不是文本比较。

</div>

<div data-mb-solution="ch44-ex04-answer" data-mb-for="ch44-ex04">

**44.4** 四个分支取 $p\land r,p\land s,q\land r,q\land s$，每个合取都用把其中两个变量送到 $\top$、其他变量恒等的射影替换。析取消去两次，把原前提推出四分支的析取；每个分支显然也推出原前提。取四个分支本身作结论，分支准则给可容许性。若删去任一分支对应的结论，把该分支的两个原子换成 $\top$、另外两个换成 $\bot$，代入前提为定理；其余三个结论各含至少一个假原子，都不是定理。这份常值替换精确击中被删的一支，故余下规则失败。

</div>

<div data-mb-solution="ch44-ex05-answer" data-mb-for="ch44-ex05">

**44.5** 由两个合取分量直接推出 $A\vdash\bot$。若存在合一子 $\tau$，把这份推导代入，再接上 $\vdash\tau(A)$，会得到 $\vdash\bot$，而单点模型否定此事。所以无合一子，更无射影合一子。空结论规则按定义是说不存在合一前提的替换，此处为真。取空分支列表时，“每个分支都射影且推出 $A$”无实例，“每个合一前提的替换至少合一某分支”由于没有这种替换也为真，结论侧的逐分支判定同样真空成立；没有把空析取误当成 $\top$。

</div>

## 第四十五章

<div data-mb-solution="ch45-ex01-answer" data-mb-for="ch45-ex01">

**45.1** 第一轮得 $p$；第二轮加 $q$；第三轮找不到 $r$，故没有新原子，$L=\{p,q\}$，禁制体也不包含在闭包内。令 $\sigma(p)=\sigma(q)=\top$，对 $r,s,t$ 各取 $A$ 与该变量的合取。第三条子句代入后是假定 $\top\land(A\land r)$ 得 $A\land s$。从假定取出 $A,r$，由 $A$ 中的事实与规则推出 $q$；原子句 $(q\land r)\to s$ 得 $s$，再把原来的 $A$ 合回去。这个演绎有意分开原子句和代入后的目标，不在 $\sigma(r)$ 内的前提再代一次。

</div>

<div data-mb-solution="ch45-ex02-answer" data-mb-for="ch45-ex02">

**45.2** 含事实时闭包依次加入 $p,q,r$，故禁制的体全在 $L$ 中，直接得到 $\bot$ 并排除合一子。删去事实后从空集开始：含原子头的两条规则体分别要求 $p,q$，均不会先触发，故闭包是空集，禁制安全，一点全假的模型证一致。新前提仍推出 $\neg p$：在它之下另假定 $p$，沿 $p\to q\to r$ 得到 $r$，由禁制推出 $\bot$，再释放 $p$ 的假设。此问不混淆“空闭包所以无必真原子”和“没有可推出的负信息”。

</div>

<div data-mb-solution="ch45-ex03-answer" data-mb-for="ch45-ex03">

**45.3** 若 $A=\neg p$ 而对 $p$ 用 $A\to p$，代入的前提是 $\neg(\neg p\to p)$。在一点布尔模型令 $p$ 真，则 $\neg p\to p$ 真，其否定假，故这不是合一子。这个例子是无事实而有禁制，统一的蕴涵包装会把本应受限的变量送到真。若 $A=p$ 而改用 $A\land p$，代入前提是 $p\land p$，在 $p$ 假的一点模型失败；事实应已经被闭包强制，在射影构造中需用 $\top$，不是要求另外再取得 $A$ 的合取。

</div>

<div data-mb-solution="ch45-ex04-answer" data-mb-for="ch45-ex04">

**45.4** $p\to r$ 本身是原子句；或临时加入 $p$ 后，闭包加入 $r$，故查询真。临时加入 $p,q$ 后，闭包同时加入 $r,s$，触发禁制；此时推出 $\bot$，所以可以推出 $t$，故 $(p\land q)\to t$ 为真，哪怕 $t$ 没有任何规则把它当作头。查询 $p\to s$ 时，仅临时加入 $p$，闭包为 $\{p,r\}$，无禁止体触发也没有 $s$。将恰好 $p,r$ 赋真、其余假，三条原子句都为真，却使 $p\to s$ 为假。这是要求的一点反模型。

</div>

<div data-mb-solution="ch45-ex05-answer" data-mb-for="ch45-ex05">

**45.5** 左分支 $H_1=(p\land q)\to r$ 没有事实也没有禁制，闭包为空，对 $p,q,r$ 各代 $H_1$ 与该变量的合取。右分支 $H_2=p\land\neg r$ 有事实 $p$ 与禁制 $r\to\bot$，闭包 $\{p\}$；代 $p$ 为 $\top$、$r$ 为 $H_2\land r$，未出现的 $q$ 保持原样。两个分支各自射影；左分支直接推出第一结论，右分支直接推出第二结论，故规则可容许。删去 $p$，右分支不能推出第一结论，反估值为 $p,q$ 真而 $r$ 假。删去第一结论，左分支不能推出 $p$，取 $p$ 假即可。可将两份一点反估值各改写成以真、假常元代入的显式规则反例。

</div>

## 第四十六章

<div data-mb-solution="ch46-ex01-answer" data-mb-for="ch46-ex01">

**46.1** 唯一后续世界就是 $w$ 本身。它强制 $\bot$ 却不强制 $p$，所以 $\bot\to p$ 假。$p\to\bot$ 真，因为没有后续世界强制 $p$。$\neg\neg p=(p\to\bot)\to\bot$ 也真，因为唯一可能的后续世界已经强制后项 $\bot$。持续性只要求强制情况沿偏序保持；单点偏序的持续性自然满足，矛盾常量为真不要求所有原子真。

</div>

<div data-mb-solution="ch46-ex02-answer" data-mb-for="ch46-ex02">

**46.2** 两个世界均不强制 $\bot\to p$，因为 $s$ 是两者的后续世界且强制 $\bot$ 而不强制 $p$。既然所有世界都不强制该蕴含，$\neg(\bot\to p)$ 在两者均因不存在强制前项的见证而成立；错误地假定蕴含只检查当前世界会导致把 $r$ 的原蕴含判断为真。

</div>

<div data-mb-solution="ch46-ex03-answer" data-mb-for="ch46-ex03">

**46.3** 假设 $a:A$，另暂设 $h:A\to\bot$。蕴含消去给 $h(a):\bot$，解除 $h$ 得 $(A\to\bot)\to\bot$，即 $\neg\neg A$。再解除 $a$ 得 $A\to\neg\neg A$。其中产生 $\bot$ 的步骤只使用蕴含消去；紧接的两步都为蕴含引入，没有从 $\bot$ 推出其他公式。

</div>

<div data-mb-solution="ch46-ex04-answer" data-mb-for="ch46-ex04">

**46.4** 在 $r$ 和 $s$ 处，世界 $s$ 见证了 $p\to\bot$ 失败；在 $t$ 处则成立。故类型为
$$
t(r)=\varnothing,\qquad t(s)=\{p\},\qquad
t(t)=\{p,\bot,p\to\bot\}.
$$
三类型严格包含，过滤模型仍是三点链。中间类型强制 $p$ 却不强制 $\bot$，故最小和中间类型均不强制蕴含；最大类型则因其唯一后续世界强制 $\bot$ 而强制蕴含。逐一比较原模型，结果一致。

</div>

<div data-mb-solution="ch46-ex05-answer" data-mb-for="ch46-ex05">

**46.5** 若 $T\cup\{A\}\vdash_{\mathrm{ML}}B$，解除新增假设 $A$ 即得 $T\vdash_{\mathrm{ML}}A\to B$。推导闭性会使 $A\to B\in T$，与题设矛盾。故用素闭扩张引理对 $T\cup\{A\}$ 避免 $B$，得到所求扩张。它同时包含 $\bot$，但不包含 $B$。最小逻辑中从 $\bot$ 不能任意推出 $B$；若先丢弃含 $\bot$ 的理论，就会失去这一见证世界并破坏蕴含真值引理。

</div>

## 第四十七章

<div data-mb-solution="ch47-ex01-answer" data-mb-for="ch47-ex01">

**47.1** 只需 $\bot\to p$。暂设 $\bot$，蕴含消去得 $p$。再暂设 $q$，重用已经得到的 $p$，解除 $q$ 得 $q\to p$；合取引入给 $p\land(q\to p)$。最后解除 $\bot$ 的假设即得目标。这里 $\bot\to q$ 完全没有使用，因为不必推导 $q$。

</div>

<div data-mb-solution="ch47-ex02-answer" data-mb-for="ch47-ex02">

**47.2** 取唯一世界 $w$ 可谬，并令 $p$ 真、$q$ 假。于是 $w$ 强制 $\bot\to p$，但以自身为见证不强制 $\bot\to q$。定理 47.2 对出现于结论和前提的原子全集 $S$ 要求逐原子提供爆炸承诺。若所要恢复的公式涉及 $q$，那么这里缺失了 $\bot\to q$，因此反模型与定理并不矛盾。

</div>

<div data-mb-solution="ch47-ex03-answer" data-mb-for="ch47-ex03">

**47.3** 唯一强制 $\bot$ 的未来世界是 $s$，它也强制 $p$，所以 $r$ 强制 $\bot\to p$；唯一强制 $p$ 的未来世界也是 $s$，它强制 $\bot$，故 $r$ 强制 $\neg p$。即使 $r$ 不强制 $p$，仍强制 $p\lor\neg p$。删除 $s$ 后，剩余 $r$ 不强制 $p$ 或 $\bot$。因此 $\bot\to p$ 和 $\neg p$ 都因没有强制各自前项的世界而成立，析取也成立。对照四个公式 $\bot\to p,p,\neg p,p\lor\neg p$，删点前后确实保持真值。

</div>

<div data-mb-solution="ch47-ex04-answer" data-mb-for="ch47-ex04">

**47.4** 假设 $h:(A\lor\neg A)\to\bot$。再临时假设 $a:A$，用左析取引入给 $A\lor\neg A$，由 $h$ 消去蕴含得 $\bot$。第一次蕴含引入解除 $a$，得到 $A\to\bot$，即 $\neg A$。用右析取引入给 $A\lor\neg A$，再次由 $h$ 得 $\bot$。第二次蕴含引入解除 $h$，得到 $((A\lor\neg A)\to\bot)\to\bot$。这是目标，不需要外加经典原则。

</div>

<div data-mb-solution="ch47-ex05-answer" data-mb-for="ch47-ex05">

**47.5** 取 $r<s$、$F=\{s\}$，且 $p$ 两处都假。令 $C=\bot\to p$。$s$ 见证了 $r,s$ 均不强制 $C$，因而两处都强制 $\neg C$。但 $\neg\neg C$ 在 $r$ 为假，在 $s$ 为真：前者自身强制 $\neg C$ 而不强制 $\bot$，后者唯一后续世界已强制 $\bot$。普通 IPC 模型规定 $\bot$ 在每个世界都不强制，无法采用此矛盾上集；在普通模型中 $C$ 因前项处处假而处处为真。

</div>
