# 第十二章　怎样用所有素滤子表示一个 Heyting 代数

在第四章的有限例子里，值可以看成偏序上的上集；在第三章，理论又给了 Kripke 世界。现在给一个可能无限的 Heyting 代数，怎样证明世界已经够多，确实能把不相同的元素分开？只说「取所有滤子」不够：析取要在某个世界成立，必须知道这个世界能把它分到至少一个支上。本章由素滤子分离建起世界，并证明尤其棘手的蕴涵正好对应「所有更大的世界」这个条件。

## 12.1　滤子与理想把应有和不应有分开

设 $H$ 为 Heyting 代数，其底层是有界分配格。滤子包含 $1$，向上并对有限交封闭；理想包含 $0$，向下并对有限并封闭。真滤子不含 $0$。真滤子 $P$ 若满足 $a\vee b\in P$ 蕴含 $a\in P$ 或 $b\in P$，称素滤子。这里使用经典数学的 Zorn 引理；代数解释的是直觉主义逻辑，但表示定理的元证明不许一概视为构造算法。

**定理 12.1（素滤子分离）。** 若滤子 $F$ 和理想 $I$ 不交，则存在素滤子 $P$ 包含 $F$ 且仍与 $I$ 不交。尤其若 $a\not\le b$，有素滤子包含 $a$ 而不含 $b$。

**证明。** 在包含 $F$ 且不交 $I$ 的滤子中，用包含序应用 Zorn 引理：滤子链的并仍是滤子，且不交理想。取极大者 $P$，它因不含 $0$ 而为真滤子。若 $a\vee b\in P$，但 $a,b\notin P$，把 $a$、$b$ 分别加入生成滤子后，根据极大性，两臂都必须与 $I$ 相交。于是有 $p,q\in P$ 及 $i,j\in I$ 使 $p\wedge a\le i$，$q\wedge b\le j$。分配律给
$$
(p\wedge q)\wedge(a\vee b)
\le (p\wedge a)\vee(q\wedge b)\le i\vee j.
$$
左边在 $P$ 而又因理想向下封闭在 $I$，矛盾。最后，若 $a\not\le b$，取主滤子 $\uparrow a$ 和主理想 $\downarrow b$，两者不交。证毕。

## 12.2　蕴涵失效时，把见证推到更大的世界

将素滤子按包含排序，记集合为 $X_H$，$\widehat a=\{P\in X_H:a\in P\}$。$P\subseteq Q$ 时旧元素不会遗失，故 $\widehat a$ 总是上集。

**引理 12.2（蕴涵的扩张见证）。** 对每个素滤子 $P$ 与任意 $a,b\in H$，
$$
a\to b\in P\quad\Longleftrightarrow\quad
\text{每个素滤子 }Q\supseteq P\text{ 若含 }a\text{ 则含 }b .
\tag{12.1}
$$

**证明。** 若 $a\to b\in P$，它在任何扩张中还成立；若 $a\in Q$，则 $a\wedge(a\to b)\in Q$，而该交不大于 $b$，故 $b\in Q$。反过来，若 $a\to b\notin P$，$P$ 加上 $a$ 生成的滤子与 $\downarrow b$ 不交：否则存在 $p\in P$ 使 $p\wedge a\le b$，伴随律给 $p\le a\to b$，于是 $a\to b\in P$，矛盾。定理 12.1 扩张出一个素滤子，同时包含 $P$ 和 $a$、避开 $b$。证毕。

这就是原来有限框架上的「向后找见证」版本。不能只检验当前滤子是否已含 $a$：一个现在没有 $a$ 的世界，还可能扩成含 $a$、不含 $b$ 的世界。

## 12.3　表示既保序又保蕴涵

令 $\mathrm{Up}(X_H)$ 为所有上集组成的代数，交、并为集合交并，蕴涵定义为
$$
U\Rightarrow V=\{P:\text{每个 }Q\supseteq P,\ Q\in U\text{ 都推出 }Q\in V\}.
\tag{12.2}
$$

**定理 12.3（一般素滤子表示）。** 映射 $a\mapsto\widehat a$ 是从 $H$ 到 $\mathrm{Up}(X_H)$ 的单射 Heyting 同态，且反映次序。

**证明。** 一个素滤子必须包含 $1$ 且排除 $0$，交的成员条件是两个元素都入滤子，并的成员条件是至少一个入滤子，故保 $0,1,\wedge,\vee$。引理 12.2 正好给 $\widehat{a\to b}=\widehat a\Rightarrow\widehat b$。若 $a\le b$，向上性给 $\widehat a\subseteq\widehat b$；若 $a\not\le b$，定理 12.1 给一个反例世界，所以包含关系也反推原序。反映次序尤其意味着单射。证毕。

如果 $H$ 无限，所有上集未必都在像里；要说明哪些是像，需要再为 $X_H$ 加一个拓扑。另一方面，只取极大滤子一般太少：在三元素链中会把两个不同的正元素读成同一个值。这和第十一章只看最终世界时出现的布尔化不是一回事。下一章用开闭上集填补这个表示的边界。

## 习题

<div data-mb-exercise="ch12-ex01">

**12.1** 列出三元素 Heyting 链 $0<a<1$ 的素滤子并画出包含序，求 $\widehat a$、$\widehat{\neg a}$ 与 $\widehat{\neg\neg a}$。

</div>

<div data-mb-exercise="ch12-ex02">

**12.2** 对二元集合的幂集布尔代数，列出素滤子，并在世界上验算 $\{1\}\to\{2\}$ 的像。

</div>

<div data-mb-exercise="ch12-ex03">

**12.3** 对偏序 $r<s,r<t$，其中 $s,t$ 不可比，计算 $\{s\}\Rightarrow\{t\}$。指出根上失效的扩张见证。

</div>

<div data-mb-exercise="ch12-ex04">

**12.4** 在三元素链说明只保留极大真滤子会丢失哪个元素区别。为什么这不能代替定理 12.3 的素滤子全体？

</div>

<div data-mb-exercise="ch12-ex05">

**12.5** 在 $\mathcal P(\{1,2,3\})$ 中取 $F=\{S:\{1,2\}\subseteq S\}$、$I=\{S:S\subseteq\{3\}\}$。列出包含 $F$ 且不交 $I$ 的所有素滤子。

</div>

[习题解答](SOLUTIONS.md#第十二章)
