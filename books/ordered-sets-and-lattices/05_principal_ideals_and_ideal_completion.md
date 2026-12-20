# 第五章　主理想与偏序的理想完备化

沿着非负整数一路往上数，不会遇到一个能压住所有非负整数的数。试着换一种记录办法：不直接记走到了几，而是记下从零到当前位置的所有数。走到 $2$ 时，记录是 $\{0,1,2\}$；再走一步，就往里面添一个 $3$。这些记录按包含关系排成一列。虽然没有最后一条记录，把它们合起来却能得到一个确定的集合：全体非负整数。如果把这个集合也当作一个位置，原来没有上确界的那条链就有了一个候选上确界。

一般偏序没有这样整齐。两个位置可能无法比较，把它们各自的记录合在一起，也未必得到一份合适的记录。要判断能不能合，关键不是问这两个位置谁先谁后，而是问：在同一份记录里，有没有一个位置同时在它们上方？

## 5.1 哪些下集可以当作理想

如果一份记录纳入了 $y$，就应当纳入所有不超过 $y$ 的元素。这叫向下封闭。不过，向下封闭只管有没有漏掉较低的位置，不管记录中的两个位置能否汇合。为此还需要另一个条件。

**定义 5.1（有向集、下集与理想）。** 设 $(P,\le)$ 是非空偏序集，$S\subseteq P$。

- 若 $S\ne\varnothing$，且对任意 $x,y\in S$，都存在 $z\in S$ 使 $x\le z$ 且 $y\le z$，则称 $S$ 为**有向集**。
- 若对任意 $y\in S$ 和任意 $x\in P$，由 $x\le y$ 都能推出 $x\in S$，则称 $S$ 为**下集**。
- 若 $S$ 既是有向集又是下集，则称 $S$ 为 $P$ 的**理想**。全体理想记作 $\operatorname{Idl}(P)$，按包含关系排序。

有向性要求的是：每一对元素都有一个**属于该集合**的共同上界。不同的元素对可以用不同的上界，不必有一个元素压住整个集合，也不必让集合成为一条链。空集是下集，但本章约定有向集非空，所以空集不是理想。

**例题 5.2（非负整数的理想）。** 设 $\mathbb{N}_0=\{0,1,2,\ldots\}$ 取通常的大小次序。对 $n\in\mathbb{N}_0$，记 $I_n=\{0,1,\ldots,n\}$。求 $\mathbb{N}_0$ 的全部理想，并求族 $\{I_n:n\in\mathbb{N}_0\}$ 在包含序中的上确界。

**解。** 在这个偏序中，任取非空子集里的两个元素，较大的那个就是仍在子集内的共同上界。因此，按定义 5.1，只需找出全部非空下集。

若一个非空下集 $I$ 有上界 $b\in\mathbb{N}_0$，它就包含在有限集 $\{0,\ldots,b\}$ 中。逐个比较其中的元素并保留较大者，可得 $I$ 的最大元 $n$。由下闭性，$0$ 到 $n$ 都属于 $I$；由最大性，$I$ 中没有比 $n$ 更大的数。因此 $I=I_n$。若 $I$ 没有上界，则每个 $m\in\mathbb{N}_0$ 都不超过 $I$ 中的某个元素，下闭性便给出 $m\in I$，所以 $I=\mathbb{N}_0$。反过来，各 $I_n$ 和 $\mathbb{N}_0$ 都是非空下集，因而都是理想。

任何包含全部 $I_n$ 的理想都必须含有每个 $m$，因为 $m\in I_m$。所以这族理想的唯一上界是 $\mathbb{N}_0$ 本身，它就是所求的上确界。

## 5.2 用主理想保留原来的次序

在例题 5.2 中，整数 $n$ 由初段 $I_n$ 表示。对一般偏序，不必先选一个起点，也不必把元素排成一条链。给定 $p$，只需收集所有不超过 $p$ 的元素。

**定义 5.3（主理想）。** 设 $P$ 是非空偏序集，$p\in P$。记
$$
\downarrow p=\{x\in P:x\le p\}.
$$
若 $P$ 的理想 $I$ 等于某个 $\downarrow p$，就称 $I$ 为**主理想**。

**命题 5.4（主理想嵌入）。** 设 $P$ 是非空偏序集。对每个 $p\in P$，$\downarrow p$ 都是理想。映射 $p\mapsto\downarrow p$ 是从 $P$ 到 $(\operatorname{Idl}(P),\subseteq)$ 的序嵌入：它是单射，且对任意 $p,q\in P$，
$$
p\le q\quad\Longleftrightarrow\quad\downarrow p\subseteq\downarrow q.
$$
此外，对任意 $I\in\operatorname{Idl}(P)$ 与 $p\in P$，$p\in I$ 当且仅当 $\downarrow p\subseteq I$。特别地，$I$ 是主理想当且仅当 $I$ 有最大元。

**证明。** 由自反性，$p\in\downarrow p$。若 $x\le y$ 且 $y\in\downarrow p$，则由传递性有 $x\le p$，所以 $\downarrow p$ 是下集。它的任意两个元素都以 $p$ 为集合内的共同上界。按定义 5.1，$\downarrow p$ 是理想。

若 $p\le q$，则每个不超过 $p$ 的元素也不超过 $q$，故 $\downarrow p\subseteq\downarrow q$。反过来，若有这个包含关系，则 $p\in\downarrow q$，即 $p\le q$。若两幅像相等，就同时有 $p\le q$ 和 $q\le p$；反对称性给出 $p=q$。

若 $p\in I$，由下闭性有 $\downarrow p\subseteq I$；反过来，若 $\downarrow p\subseteq I$，则 $p\in I$。若 $p$ 是 $I$ 的最大元，还有 $I\subseteq\downarrow p$，于是 $I=\downarrow p$。而 $\downarrow p$ 总以 $p$ 为最大元，这也证明了反方向。

## 5.3 有向并给出上确界

例题 5.2 用集合并找到了一个上确界。对一族理想，不必要求它们排成链。真正有用的是：任取其中两项，族中还有一项同时包含它们。这样，即使两个元素来自不同的理想，也可以先把它们放进同一个理想里，再找共同上界。

**定义 5.5（有向完备偏序）。** 设 $Q$ 是非空偏序集。若每个有向子集 $D\subseteq Q$ 都在 $Q$ 中有上确界 $\bigvee_Q D$，则称 $Q$ 为**有向完备偏序**，简称 **dcpo**。按定义 5.1，这里的 $D$ 一律非空。

**命题 5.6（理想的有向并）。** 设 $P$ 是非空偏序集，$\mathcal D$ 是 $(\operatorname{Idl}(P),\subseteq)$ 的有向子集。则 $\bigcup_{I\in\mathcal D}I$ 仍是 $P$ 的理想，且
$$
\bigvee_{\operatorname{Idl}(P)}\mathcal D
=\bigcup_{I\in\mathcal D}I.
$$
因此 $(\operatorname{Idl}(P),\subseteq)$ 是 dcpo，称为 $P$ 的**理想完备化**。

**证明。** 记 $U=\bigcup_{I\in\mathcal D}I$。由于 $\mathcal D$ 非空，其中至少有一个理想，而那个理想本身非空，所以 $U$ 非空。若 $y\in U$ 且 $x\in P$ 满足 $x\le y$，则 $y$ 属于某个 $I\in\mathcal D$。由 $I$ 的下闭性，$x\in I\subseteq U$，故 $U$ 是下集。

给定 $x,y\in U$，取 $I,J\in\mathcal D$ 使 $x\in I$、$y\in J$。先对理想族 $\mathcal D$ 使用定义 5.1 的有向条件，得到 $K\in\mathcal D$，使 $I\subseteq K$ 且 $J\subseteq K$。再对理想 $K$ 使用同一个条件，得到 $z\in K$，使 $x\le z$ 且 $y\le z$。因为 $z\in U$，这就证明了 $U$ 有向。因此 $U$ 是理想。

按第一章定义 1.10，需要验证 $U$ 是上界，并且不超过任何上界。$U$ 包含 $\mathcal D$ 的每一项，因而是上界。若理想 $L$ 也是上界，则每个 $I\in\mathcal D$ 都包含在 $L$ 中，故 $U\subseteq L$。所以 $U$ 是所求的上确界。又因 $P$ 非空，命题 5.4 保证至少有一个主理想，从而 $\operatorname{Idl}(P)$ 非空，满足定义 5.5。

这里保证的是**有向族**的上确界。任意一族理想当然也可以取集合并，但并集不一定还是理想。即便并集不是理想，也不能马上断定这族理想没有上确界。

**例题 5.7（集合并与上确界的区别）。** 设 $P=\{0,a,b\}$，严格比较只有 $0<a$、$0<b$。再设 $P^+=P\cup\{1\}$，保留原有次序，并让 $1$ 大于 $P$ 中每个元素。分别在两个偏序的理想完备化中判断 $\{\downarrow a,\downarrow b\}$ 有没有上确界；若有，求出它。再求两个理想完备化中空族的上确界。

**解。** 在两个偏序中，$\downarrow a=\{0,a\}$、$\downarrow b=\{0,b\}$。它们的集合并都是 $\{0,a,b\}$，其中没有 $a,b$ 的共同上界，所以这个并集不是理想。

在 $P$ 中，$a,b$ 根本没有共同上界。由定义 5.1，没有理想能同时包含它们，因此这两个主理想连上界都没有。在 $P^+$ 中，$a,b$ 唯一的共同上界是 $1$。同时包含 $a,b$ 的理想必须含 $1$，再由下闭性，它必须含整个 $\downarrow 1=P^+$。由命题 5.4，$\downarrow 1$ 本身是理想，所以它是唯一的理想上界，也是上确界。它比集合并多了一个元素 $1$。

至于空族，按第三章命题 3.2，每个理想都是它的上界，所求的就是最小理想。在这两个偏序中，每个理想都非空，且一定含有 $0$，因为 $0$ 在每个元素下方。因此 $\downarrow 0=\{0\}$ 是最小理想，也是空族的上确界；它并不等于空族的集合并 $\varnothing$。

命题 5.6 保证这两个理想偏序都是 dcpo，而例题中第一个连某个二元族的上确界都不存在。有向完备不能推出完备格所要求的任意子集都有上确界和下确界。

## 5.4 从理想内部取主理想

一个理想未必有最大元，因而未必能用单个原元素表示。不过，只要 $p$ 已经在理想里，$\downarrow p$ 就完整地留在理想内部。把所有这样的主理想收集起来，不用挑选一条链，也能得到一个有向族。

**命题 5.8（内部主理想的上确界）。** 设 $P$ 是非空偏序集，$I\in\operatorname{Idl}(P)$。令 $\mathcal B_I=\{\downarrow p:p\in I\}$。它恰由所有包含在 $I$ 中的主理想组成，在包含序下有向，并且
$$
\bigvee_{\operatorname{Idl}(P)}\mathcal B_I
=\bigcup_{p\in I}\downarrow p
=I.
$$

**证明。** 由命题 5.4，$\downarrow p$ 是理想，且 $\downarrow p\subseteq I$ 当且仅当 $p\in I$。这说明 $\mathcal B_I$ 正是所说的内部主理想族。因为 $I$ 非空，$\mathcal B_I$ 也非空。

给定其中两项 $\downarrow p,\downarrow q$，由 $I$ 的有向性可取 $r\in I$，使 $p\le r$ 且 $q\le r$。再由命题 5.4，$\downarrow r$ 同时包含 $\downarrow p$ 与 $\downarrow q$，且仍是 $\mathcal B_I$ 的一项。故 $\mathcal B_I$ 有向。

每一项都包含在 $I$ 中；反过来，每个 $x\in I$ 都属于其中一项 $\downarrow x$。所以集合并恰为 $I$。由命题 5.6，这个并集就是 $\mathcal B_I$ 的上确界。

## 5.5 紧元：什么时候一项就够了

如果一个有向并包含 $\downarrow p$，不用逐个检查所有不超过 $p$ 的元素。只要在并集中找到 $p$，就能指出某一项已经含有 $p$；那一项向下封闭，所以也含有整个 $\downarrow p$。紧性说的就是这种能在某一项上落实的性质。

**定义 5.9（紧元）。** 设 $(Q,\le_Q)$ 是 dcpo，$k\in Q$。若对任意有向子集 $D\subseteq Q$，都有
$$
k\le_Q\bigvee_Q D
\quad\Longrightarrow\quad
\exists d\in D,\ k\le_Q d,
$$
就称 $k$ 是 $Q$ 的**紧元**。这里找的是 $D$ 中实际的一项，不要求它等于 $k$。

**定理 5.10（主理想恰为紧元）。** 设 $P$ 是非空偏序集。在命题 5.6 给出的 dcpo $(\operatorname{Idl}(P),\subseteq)$ 中，对任意理想 $K$，$K$ 是紧元当且仅当存在 $p\in P$ 使 $K=\downarrow p$。

**证明。** 先设 $K=\downarrow p$。任取有向理想族 $\mathcal D$，并设 $K\subseteq\bigvee_{\operatorname{Idl}(P)}\mathcal D$。由命题 5.6，上确界就是集合并。因为 $p\in K$，必有某个 $J\in\mathcal D$ 含有 $p$。由命题 5.4 的包含判据，$K=\downarrow p\subseteq J$。这正是定义 5.9 所要求的结论。

反过来，设 $K$ 是紧元。命题 5.8 给出一个有向族 $\mathcal B_K$，它的每一项都是包含在 $K$ 中的主理想，上确界恰为 $K$。对这个族使用定义 5.9，得到某个 $p\in K$，使 $K\subseteq\downarrow p$。而 $\downarrow p$ 原本就包含在 $K$ 中，所以 $K=\downarrow p$。

回到例题 5.2，每个初段 $I_n=\downarrow n$ 都是紧元。全体非负整数则不是：有向族 $\{I_n:n\in\mathbb{N}_0\}$ 的上确界虽然是 $\mathbb{N}_0$，但每一项 $I_n$ 都漏掉了 $n+1$。真正的区别不是能否由内部的主理想取上确界，两者都能；而是当一个有向上确界包含该理想时，是否总有一项已经包含了它。

## 习题

[查看本章题解](SOLUTIONS.md#第五章)

<div data-mb-exercise="ch05-ex01">

**练习 5.1。** 设 $P=\{a,b,c,d\}$，严格比较恰为 $a<c$、$a<d$、$b<c$、$b<d$。列出 $P$ 的全部理想。求 $\downarrow a,\downarrow b$ 在 $\operatorname{Idl}(P)$ 中的所有共同上界，并判断二者有没有上确界。空族在 $\operatorname{Idl}(P)$ 中有上确界吗？

</div>

<div data-mb-exercise="ch05-ex02">

**练习 5.2。** 设 $P$ 是非空偏序集，$I$ 是 $P$ 的理想。证明 $I$ 的任意非空有限子集都有一个属于 $I$ 的共同上界。由此证明：若 $I$ 有限，则它是主理想；若 $P$ 有限，则主理想嵌入是满射。

</div>

<div data-mb-exercise="ch05-ex03">

**练习 5.3。** 在 $\mathbb{N}_0$ 上添一个顶元 $t$，得到链 $Q$。证明 $Q$ 是 dcpo，求 $\mathbb{N}_0$ 在 $Q$ 中的上确界，并判断 $t$ 在 $Q$ 中是否紧。再在 $\operatorname{Idl}(Q)$ 中求 $\{\downarrow n:n\in\mathbb{N}_0\}$ 的上确界，与 $\downarrow t$ 比较，并判断 $\downarrow t$ 是否紧。

</div>

<div data-mb-exercise="ch05-ex04">

**练习 5.4。** 令 $P=\mathbb{N}_0\times\mathbb{N}_0$，按坐标比较：$(m,n)\le(r,s)$ 当且仅当 $m\le r$ 且 $n\le s$。若 $I$ 是 $P$ 的理想，$A,B$ 分别是 $I$ 的第一、第二坐标投影，证明 $A,B$ 都是 $\mathbb{N}_0$ 的理想，且 $I=A\times B$。反过来，证明任意两个 $\mathbb{N}_0$ 的理想的直积都是 $P$ 的理想。列出 $\operatorname{Idl}(P)$ 的全部紧元。

</div>

<div data-mb-exercise="ch05-ex05">

**练习 5.5。** 令 $P=\operatorname{Fin}(\mathbb{N}_0)$ 为 $\mathbb{N}_0$ 的所有有限子集组成的偏序集，含空集，按包含关系排序。对任意 $S\subseteq\mathbb{N}_0$，记 $I_S=\{F\in P:F\subseteq S\}$。证明每个 $I_S$ 都是理想，且 $P$ 的每个理想都能唯一写成这种形式。对任意 $S,T\subseteq\mathbb{N}_0$，判定何时 $I_S\subseteq I_T$，并确定哪些 $I_S$ 是紧元。

</div>
