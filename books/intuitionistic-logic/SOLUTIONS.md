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
