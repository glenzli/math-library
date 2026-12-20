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
