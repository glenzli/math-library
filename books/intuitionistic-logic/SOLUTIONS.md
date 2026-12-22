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
