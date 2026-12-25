# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 题解**

对每个 $x\in P$，$x=1\cdot x$，所以 $x\preceq x$。若 $x\preceq y$ 且 $y\preceq x$，可写成 $y=kx$ 和 $x=\ell y$，其中 $k,\ell$ 是正整数。代入得 $x=\ell kx$。由于 $x>0$，可知 $\ell k=1$，于是 $k=\ell=1$，$x=y$。若 $x\preceq y$ 且 $y\preceq z$，写成 $y=kx$ 和 $z=\ell y$，则 $z=(\ell k)x$，故 $x\preceq z$。三条性质符合定义 1.1。

$\{1,2,4\}$ 是链，因为 $1\preceq 2$、$2\preceq 4$，由传递性还有 $1\preceq 4$。$4$ 不是 $6$ 的倍数，$6$ 也不是 $4$ 的倍数，因此按定义 1.5，$\{4,6\}$ 是反链。由定义 1.6，$S$ 中的两个元素都是极小元和极大元，但没有最小元或最大元。

在 $P$ 中，$4$ 的倍数为 $\{4,12\}$，$6$ 的倍数为 $\{6,12\}$；按定义 1.9，取交集得 $U_P(S)=\{12\}$。$P$ 中 $4$ 的因数为 $\{1,2,4\}$，$6$ 的因数为 $\{1,2,3,6\}$，故 $L_P(S)=\{1,2\}$。上界集只有一个元素；下界集中 $1\preceq 2$，所以 $2$ 是下界集的最大元。按定义 1.10，$\sup_P S=12$，$\inf_P S=2$。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 题解**

由 $A\subseteq A$ 得 $A\preceq A$。若 $A\preceq B$ 且 $B\preceq A$，则 $B\subseteq A$ 且 $A\subseteq B$，所以 $A=B$。若 $A\preceq B$ 且 $B\preceq C$，则 $C\subseteq B\subseteq A$，故 $A\preceq C$。因此 $\preceq$ 满足定义 1.1。

按定义 1.9，$\preceq$ 下的上界 $U$ 满足对每个 $A\in\mathcal F$ 都有 $A\preceq U$，也就是 $U\subseteq A$。这些恰是包含序下的下界。在同一批候选中，$\preceq$ 下的最小元必须包含每个候选，故是包含序下的最大元。由定义 1.10 和命题 1.14，$\preceq$ 下的上确界是 $\bigcap_{A\in\mathcal F}A$。

同样按定义 1.9，$\preceq$ 下的下界 $L$ 满足对每个 $A\in\mathcal F$ 都有 $L\preceq A$，也就是 $A\subseteq L$。这些恰是包含序下的上界。$\preceq$ 下的最大候选必须包含于每个候选，故是包含序下的最小候选。由定义 1.10 和命题 1.14，$\preceq$ 下的下确界是 $\bigcup_{A\in\mathcal F}A$。

当 $\mathcal F=\varnothing$ 时，上确界是空交 $X$，下确界是空并 $\varnothing$。当 $\mathcal F=\{\varnothing\}$ 时，交和并都只有一个参与运算的集合 $\varnothing$，因此两个确界都是 $\varnothing$。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 题解**

若 $u$ 是 $T$ 的上界，则 $T$ 的每个元素都小于或等于 $u$。由于 $S\subseteq T$，$S$ 的每个元素也满足该条件，故 $U_P(T)\subseteq U_P(S)$。若 $\ell$ 是 $T$ 的下界，则 $\ell$ 小于或等于 $T$ 的每个元素，也就小于或等于 $S$ 的每个元素，故 $L_P(T)\subseteq L_P(S)$。这里两处都用了定义 1.9。

因此 $\sup_P T$ 是 $S$ 的一个上界，按定义 1.10，$\sup_P S\le\sup_P T$。而 $\inf_P T$ 是 $S$ 的一个下界，所以 $\inf_P T\le\inf_P S$。

取例 1.2 的菱形 $P=\{0,p,q,1\}$，令 $S=\{0,1\}$，$T=P$。从图中可知两个子集的最小元都是 $0$，最大元都是 $1$。由命题 1.11，两者在 $P$ 中的下确界都为 $0$，上确界都为 $1$，所以两式取等，而 $p\in T\setminus S$。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 题解**

按定义 1.9，$Q$ 中的元素 $u$ 是 $S$ 在 $Q$ 中的上界，当且仅当它在 $P$ 中也满足对每个 $x\in S$ 都有 $x\le u$。这是因为限制序不改变 $Q$ 中元素彼此的比较。因此
$$
U_Q(S)=U_P(S)\cap Q.
$$
若两个上确界都存在，则 $\sup_Q S\in U_P(S)$。由定义 1.10，$\sup_P S$ 是 $U_P(S)$ 的最小元，故 $\sup_P S\le\sup_Q S$。

若 $s=\sup_P S$ 存在且 $s\in Q$，则 $s\in U_Q(S)$。任取 $u\in U_Q(S)$，它也属于 $U_P(S)$，所以 $s\le u$。这个比较在 $Q$ 中同样成立。由定义 1.10，$s$ 就是 $\sup_Q S$。

取三个不同元素 $a,b,c$，令 $X=\{a,b,c\}$，在 $P=\mathcal P(X)$ 中取包含序。设 $S=\{\{a\},\{b\}\}$，$Q=\{\{a\},\{b\},X\}$。$S$ 的两个元素互不包含。由命题 1.14，$\sup_P S=\{a,b\}$。在 $Q$ 中，按定义 1.9，只有 $X$ 同时包含 $S$ 的两个元素，所以 $\sup_Q S=X$。由于 $c\notin\{a,b\}$，有 $\{a,b\}\subsetneq X$，所求不等式严格成立。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 题解**

从任意 $x\in S$ 出发，令 $x_0=x$。若 $x_i$ 不是 $S$ 的极大元，按定义 1.6 就能取一个 $x_{i+1}\in S$，使 $x_i<x_{i+1}$。由命题 1.4，严格偏序具有传递性，因此每个先取到的元素都严格小于任何后取到的元素，途中不会重复。若走了 $|S|$ 步，就会得到 $|S|+1$ 个不同的 $S$ 中元素。因此一定在这之前停在某个极大元 $m$。若一步未走，则 $x=m$；若走过至少一步，则 $x<m$。两种情形都有 $x\le m$。

若 $S$ 只有一个极大元 $m$，上述论证对每个 $x\in S$ 都只能得到这个 $m$。于是每个 $x\in S$ 都满足 $x\le m$，按定义 1.6，$m$ 是最大元。

作为无限反例，取 $P=\mathbb N\cup\{p\}$，其中 $\mathbb N=\{0,1,2,\ldots\}$，$p\notin\mathbb N$。自然数之间用通常的次序，只另加 $p\preceq p$，不让 $p$ 与任何自然数可比。定义 1.1 的自反性在两部分都成立；检验反对称性和传递性时，凡有关系连接起来的元素都在同一部分内，故这两条性质也成立。每个自然数 $n$ 都严格小于 $n+1$，不是极大元；$p$ 没有严格上方的元素，是唯一的极大元。但 $0\not\preceq p$，所以 $p$ 不是最大元。由命题 1.7，最大元若存在必是极大元，因此这个偏序集没有最大元。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 解。** 设 $n>1$，写成 $n=p_1^{e_1}\cdots p_r^{e_r}$，其中 $p_i$ 是不同的素数，$e_i\ge 1$。由正整数素因数分解的存在性与唯一性，每个正因数都唯一写成 $\prod_{i=1}^r p_i^{a_i}$，其中 $0\le a_i\le e_i$。若 $d,d'$ 的指数分别为 $(a_i)$ 和 $(b_i)$，则 $d\mid d'$ 当且仅当对每个 $i$ 都有 $a_i\le b_i$：正向比较乘积 $d\cdot(d'/d)$ 的指数，反向则可取商 $\prod_i p_i^{b_i-a_i}$。

因此
$$
d\wedge d'=\prod_{i=1}^r p_i^{\min(a_i,b_i)},\qquad
d\vee d'=\prod_{i=1}^r p_i^{\max(a_i,b_i)}.
$$
两组指数都在允许范围内。一个共同下界的指数逐项不超过 $a_i,b_i$，故逐项不超过它们的最小值；一个共同上界的指数逐项不小于它们的最大值。所写出的两个因数本身分别是共同下界和共同上界，因此确实是交与并。

为检验分配律，只需在每一项指数上计算。若 $b\le c$，则 $\min(a,b)$ 同时不超过 $a$ 和 $c$，故 $\min(a,b)\le\min(a,c)$。于是
$$
\min(a,\max(b,c))=\min(a,c)
=\max(\min(a,b),\min(a,c)).
$$
若 $c\le b$，交换 $b,c$ 得到相同的恒等式，因为两边都不随这次交换改变。故交对并分配；由命题 2.8，$D(n)$ 是分配格。若 $n=1$，则 $D(1)=\{1\}$，所有运算的结果都是 $1$，两条分配律都成立。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 解。** 两运算的定义都不区分输入顺序，且输入相同时返回该元素，所以都满足交换律和幂等律。对 $\wedge$，任意三个输入的两种括法都取三者中最小的元素，故结合律成立。对 $\vee$，若三个输入全相同，两种括法都返回这个元素；否则，每种括法中，先合并的一对若不同便得到 $2$，而 $2\vee t=2$ 对每个 $t\in S$ 都成立。若先合并的一对相同，剩下的元素必与它不同，最后一步也得到 $2$。所以 $\vee$ 满足结合律。

无论 $x=y$ 还是 $x\ne y$，按通常顺序都有 $x\le x\vee y$，故 $\min(x,x\vee y)=x$。然而
$$
1\vee(1\wedge 0)=1\vee 0=2\ne 1.
$$
由 $\min(x,y)=x$ 判定的正是通常顺序，其中 $0,1$ 的最小上界是 $1$，不是给定运算算出的 $2$。

若只有一个元素，两条吸收律都成立。若恰有两个元素，由交的交换律，可把它们命名为 $a,b$，使 $a\wedge b=b\wedge a=a$。第一条吸收律要求 $b\wedge(b\vee a)=b$。若 $b\vee a=a$，左边便是 $a$，所以只能有 $b\vee a=b$。再由交换律和幂等律，交、并分别是顺序 $a<b$ 下取较小者、较大者的运算。因而 $x\wedge y$ 总是不超过 $x$，$x\vee(x\wedge y)$ 必等于 $x$。第二条吸收律也成立。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 解。** 不可比对只有 $\{a,c\}$ 和 $\{b,c\}$。对每一对，沿题给的两条链检查，唯一的共同下界是 $0$，唯一的共同上界是 $1$。因此
$$
a\wedge c=b\wedge c=0,\qquad a\vee c=b\vee c=1.
$$
可比元素取较小者为交、较大者为并，所以 $N_5$ 是格。取 $x=b,y=a,z=c$，则
$$
b\wedge(a\vee c)=b\wedge 1=b,\qquad
(b\wedge a)\vee(b\wedge c)=a\vee 0=a.
$$
因 $a\ne b$，交对并不分配。

所求双射可取为 $f(0)=1$、$f(1)=0$、$f(a)=b$、$f(b)=a$、$f(c)=c$。对偶中的两条严格递增链依次是 $(1,b,a,0)$ 和 $(1,c,0)$，经 $f$ 分别变成原序中的严格递增链 $(0,a,b,1)$ 和 $(0,c,1)$。两个不可比对经 $f$ 仍是不可比对；相等关系也由双射保持和反映。这覆盖了所有比较，故 $x\le_{\mathrm{op}}y$ 当且仅当 $f(x)\le f(y)$。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 解。** 任取 $A,B\in\mathcal F$。若其中一个有限，则 $A\cap B$ 有限；若二者都不有限，则二者的补集有限，而 $A\cap B$ 的补集是这两个有限集的并。因此 $A\cap B\in\mathcal F$。若 $A,B$ 都有限，则 $A\cup B$ 有限；否则至少一个有有限补集，$A\cup B$ 的补集包含于那个有限补集，因而也是有限的。所以 $A\cup B\in\mathcal F$。

这两个集合既然都在 $\mathcal F$ 中，例题 2.9 中对共同下界与共同上界的比较仍适用，故它们就是 $\mathcal F$ 中的交与并。两条集合分配律也仍适用，因此 $\mathcal F$ 是分配格。$\varnothing$ 与 $\mathbb N$ 分别是它的最小元与最大元。

令 $\mathcal A=\{\{2n\}:n\in\mathbb N\}$。若 $U\in\mathcal F$ 是 $\mathcal A$ 的上界，则它包含所有偶数，因而不是有限集。这迫使 $\mathbb N\setminus U$ 有限。奇数有无穷多个，故可以选一个属于 $U$ 的奇数 $k$。删去 $k$ 后，$U\setminus\{k\}$ 仍有有限补集，仍包含所有偶数，却是严格更小的上界。因此没有哪个上界是最小的，$\mathcal A$ 没有上确界，$\mathcal F$ 不是完备格。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 解。** 任取 $A\subseteq P$，令
$$
B=\{b\in P:\forall a\in A,\ b\le a\}.
$$
这是 $A$ 的全部下界组成的集合。按假设，$s=\sup_P B$ 存在，此处不必预先知道 $B$ 非空。对每个 $a\in A$，由 $B$ 的定义，$a$ 是 $B$ 的上界，故 $s\le a$。因此 $s$ 是 $A$ 的下界；若 $A$ 为空，这个条件自动成立。另一方面，因为 $s$ 是 $B$ 的上界，每个 $A$ 的下界 $b$ 都满足 $b\le s$。故 $s$ 是 $A$ 的最大下界。这样每个子集都有下确界，再加上假设中的上确界，由定义 2.11 得 $P$ 是完备格。

只要求非空子集有上确界则不够。取 $P=\{0,-1,-2,\ldots\}$，用通常的大小顺序。任取非空子集 $A\subseteq P$，集合 $\{-a:a\in A\}$ 有最小元：从中任选一个数 $m$，只需在其中不超过 $m$ 的有限个候选数里取最小的。将这个最小元取负，就得到 $A$ 的最大元。最大元本身是上界，而且作为 $A$ 的成员不超过任何上界，故它是 $A$ 的上确界。但 $P$ 没有最小元，因为对每个 $x\in P$，都有 $x-1\in P$ 且 $x-1<x$。所以空集在 $P$ 中没有上确界，$P$ 不完备。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 解。** 使用实数的确界性质：非空且在实数中有上界的集合有实数上确界，非空且在实数中有下界的集合有实数下确界。若 $B$ 是 $L_1$ 的任意非空子集，则 $0$、$1$ 分别是它的实数下界和上界。任取 $b\in B$，有
$$
0\leq \inf_{\mathbb R} B\leq b\leq \sup_{\mathbb R} B\leq 1.
$$
因此这两个实数确界都在 $L_1$ 中。它们在整个实数序中已经分别是最大的下界和最小的上界，限制到 $L_1$ 后仍然如此。由命题 3.2，$L_1$ 的空上确界是 $0$，空下确界是 $1$。所以 $L_1$ 是完备格。

令 $A=(0,1)$。在两个偏序集中，$0$ 都是 $A$ 的下界，而任何 $x>0$ 都不是下界，因为 $x/2\in A$ 且 $x/2<x$。所以 $A$ 在两者中的下确界都是 $0$。在 $L_1$ 中，$1$ 是 $A$ 的上界，而每个 $x<1$ 都不是上界，因为 $(x+1)/2\in A$ 且 $(x+1)/2>x$。故 $A$ 在 $L_1$ 中的上确界是 $1$，在 $L_2$ 中则根本没有上界。

$L_2$ 有最小元素 $0$，但没有最大元素，因为对每个 $x\in L_2$，$(x+1)/2$ 都是更大的成员。由命题 3.2，$L_2$ 的空上确界是 $0$，空下确界不存在。由定义 3.1，$L_2$ 不是完备格。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 解。** 空交是 $\mathbb N$，它的补集为空，故属于 $\mathcal C$。对非空的有限子族，若其中有一个有限集，交集包含于该有限集，因而有限。若各成员都余有限，则交集的补集是各成员补集的并，是有限多个有限集的并，因而有限。故 $\mathcal C$ 对有限交封闭。

对每个 $n\in\mathbb N$，集合 $\mathbb N\setminus\{2n+1\}$ 都余有限，但
$$
\bigcap_{n\in\mathbb N}\bigl(\mathbb N\setminus\{2n+1\}\bigr)=E.
$$
偶数集 $E$ 和它的补集都无限，故 $E\notin\mathcal C$，任意交封闭性失败。

再直接检查上界。$U\in\mathcal C$ 是 $\{\{e\}:e\in E\}$ 的上界，当且仅当 $E\subseteq U$。这样的 $U$ 不能是有限集，所以必为余有限集。由于 $\mathbb N\setminus U$ 有限而奇数有无限多个，$U$ 含某个奇数 $o$。删去 $o$ 后，$U\setminus\{o\}$ 仍余有限，也仍包含 $E$，是一个严格更小的上界。因此这个子族有上界（例如 $\mathbb N$），却没有最小上界。由定义 3.1，$(\mathcal C,\subseteq)$ 不是完备格。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 解。** 由 $X\subseteq c(X)\subseteq X$ 得 $c(X)=X$，所以空交 $X$ 属于 $\mathcal C$。设 $\mathcal A$ 是 $\mathcal C$ 的非空子族，记 $D=\bigcap\mathcal A$。对每个 $C\in\mathcal A$，有 $D\subseteq C$，从而由单调性得 $c(D)\subseteq c(C)=C$。因此 $c(D)\subseteq D$。又由题设有 $D\subseteq c(D)$，故 $c(D)=D$。所以 $D\in\mathcal C$，任意交封闭性得证。

现在取任意 $A\subseteq X$。由 $c(c(A))=c(A)$ 可知 $c(A)\in\mathcal C$，且 $c(A)$ 包含 $A$。若 $C\in\mathcal C$ 也包含 $A$，则单调性给出 $c(A)\subseteq c(C)=C$。因此 $c(A)$ 是包含 $A$ 的最小成员。由命题 3.6，对这个任意交封闭族，最小成员正是 $\bigcap\{C\in\mathcal C:A\subseteq C\}$。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 解。** 两个映射都是完备格上的单调自映射，故定理 3.10 保证所需的不动点存在。由于
$$
F(p_G)\leq G(p_G)=p_G,
$$
$p_G$ 属于 $\{x\in L:F(x)\leq x\}$。按定理 3.10，$p_F$ 是这批元素的下确界，故 $p_F\leq p_G$。同样，
$$
q_F=F(q_F)\leq G(q_F),
$$
所以 $q_F$ 属于 $\{x\in L:x\leq G(x)\}$。按同一定理，$q_G$ 是这批元素的上确界，故 $q_F\leq q_G$。

两式可以同时取等号。取三元素链 $L=\{0,1,2\}$，用通常次序。非空子集的最大、最小元素就是上、下确界，空上确界为 $0$、空下确界为 $2$，故它是完备格。令两个映射都固定 $0$ 和 $2$，并令 $F(1)=0$、$G(1)=2$。按输入 $0,1,2$ 的顺序，两个映射的输出分别为 $0,0,2$ 和 $0,2,2$，都不下降，所以都单调。它们逐点满足 $F(x)\leq G(x)$，且在 $1$ 处严格，但最小不动点都是 $0$，最大不动点都是 $2$。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 解。** 若 $A\subseteq A'$，则从 $A\cap\mathbb N$ 中的数取后继所得到的每个数，也能从 $A'\cap\mathbb N$ 中得到。若 $\mathbb N\subseteq A$，则也有 $\mathbb N\subseteq A'$，所以 $B(A)\subseteq B(A')$；若 $\mathbb N$ 不包含于 $A$，则 $B(A)=\varnothing$，同一包含关系仍成立。再加上两边共有的 $\{0\}$，得到 $F(A)\subseteq F(A')$。

对每个 $k\in\mathbb N$，有 $A_k=\{n\in\mathbb N:n<k\}$。当 $k=0$ 时右边是空集。若公式对 $k$ 成立，则 $k\notin A_k$，所以 $B(A_k)=\varnothing$。取这些自然数的后继再添入 $0$，所得恰是 $\{n\in\mathbb N:n<k+1\}$，归纳完成。由命题 3.4，这一族的上确界是并集。每个 $A_k$ 都包含于 $\mathbb N$，而每个 $n\in\mathbb N$ 都属于 $A_{n+1}$，所以这个并集是 $\mathbb N$。然而 $F(\mathbb N)=X$：$0$ 与所有自然数的后继合起来是 $\mathbb N$，而 $B(\mathbb N)=\{\ast\}$。故所得上确界不是不动点。

若 $A=F(A)$，则 $0\in A$，并且每当 $n\in A\cap\mathbb N$，都有 $n+1\in F(A)=A$。由归纳，$\mathbb N\subseteq A$，于是 $\ast\in B(A)\subseteq F(A)=A$。所以 $A=X$。反过来，$F(X)$ 含 $0$、所有自然数的后继以及 $\ast$，因此 $F(X)=X$。唯一的不动点是 $X$。

</div>

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1 解。** 在 $P$ 的三个生成比较 $a<c$、$b<c$、$c<d$ 下，像分别满足 $u\le_Q w$、$v\le_Q w$、$w\le_Q w$。传递性保证由这些比较生成的其余比较也被保持，反身性则保证相等时的比较被保持。因此 $f$ 单调。

按命题 4.4 的记号，
$$
S_u=\{a\},\qquad S_v=\{b\},\qquad S_w=P.
$$
前两个集合的最大元分别为 $a,b$；第三个的最大元是 $d$，因为 $a,b,c$ 都在 $d$ 下方。因此右伴随存在且唯一，由
$$
g(u)=a,\qquad g(v)=b,\qquad g(w)=d
$$
给出。

$\{a,b\}$ 在 $P$ 中的上界是 $c,d$，最小的是 $c$。像集 $\{u,v\}$ 在 $Q$ 中唯一的上界是 $w$。因为 $f(c)=w$，所以 $f$ 保持了 $\{a,b\}$ 的上确界。最后，$a,b$ 在 $P$ 中没有共同下界，$u,v$ 在 $Q$ 中也没有共同下界，故两边都没有最小元。空集的上界是所在偏序集的所有元素，所以两边都没有空集的上确界。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2 解。** 由闭包算子的幂等性，$c(c(x))=c(x)$，所以 $c(x)\in K$，从而 $r$ 的值确实在 $K$ 中。$r$ 单调，因为 $c$ 单调且 $K$ 沿用 $P$ 中的序；$i$ 单调也是因为两边的比较相同。

任取 $x\in P$ 与 $z\in K$。若 $r(x)\le_K z$，则由扩张性，
$$
x\le_P c(x)\le_P z=i(z).
$$
反之，若 $x\le_P i(z)=z$，则由 $c$ 的单调性和 $z$ 是不动点，有 $c(x)\le_P c(z)=z$，即 $r(x)\le_K z$。由定义 4.1，$r\dashv i$。

若 $S\subseteq K$ 在 $P$ 中有上确界 $p$，命题 4.8 应用于左伴随 $r$，给出 $r[S]$ 在 $K$ 中的上确界 $r(p)=c(p)$。由于 $r$ 固定 $S$ 的每个成员，$r[S]=S$，所以这正是所求的上确界。

例如，在按包含排序的 $\mathcal{P}(\{a,b,d\})$ 上定义 $c$：若 $A$ 同时包含 $a,b$，就令 $c(A)=A\cup\{d\}$；否则令 $c(A)=A$。两种情况都有 $A\subseteq c(A)$。若 $A\subseteq B$ 且 $A$ 同时包含 $a,b$，则 $B$ 也包含它们，所以 $A\cup\{d\}\subseteq B\cup\{d\}$；若 $A$ 不同时包含 $a,b$，则 $c(A)=A\subseteq B\subseteq c(B)$。这证明了单调性。第一次应用 $c$ 不改变 $a,b$ 是否都在集合中；当需要加入 $d$ 时，第一次已经将它加入。因此 $c$ 幂等，是闭包算子。现在取 $S=\{\{a\},\{b\}\}$，两个成员都是不动点，但它们在原幂集中的上确界 $\{a,b\}$ 不是不动点。在 $K$ 中，上确界是 $\{a,b,d\}$。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3 解。** 令 $q=\bigwedge_Q T$。按前章关于上下界的定义，下确界是所有下界中的最大元。对每个 $t\in T$，有 $q\le_Q t$，故由 $g$ 的单调性得 $g(q)\le_P g(t)$。因此 $g(q)$ 是 $g[T]$ 的下界。

任取 $g[T]$ 的下界 $x\in P$。对每个 $t\in T$，由 $x\le_P g(t)$ 和定义 4.1 得 $f(x)\le_Q t$。所以 $f(x)$ 是 $T$ 的下界，满足 $f(x)\le_Q q$。再次使用伴随不等式，得到 $x\le_P g(q)$。因此 $g(q)$ 是 $g[T]$ 的最大下界，所求的等式成立。

若 $T=\varnothing$，每个元素都是空集的下界。因此结论是：若 $Q$ 有最大元，则 $P$ 也有最大元，且 $g$ 把前者送到后者。

在练习 4.1 中，$\{u,v\}$ 在 $Q$ 中的上确界是 $w$，且 $g(w)=d$。但 $g[\{u,v\}]=\{a,b\}$ 在 $P$ 中的上确界是 $c$，不等于 $d$。可见右伴随未必保持上确界。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4 解。** 若 $f$ 有右伴随，由命题 4.8，$f$ 保持所有在 $P$ 中已存在的上确界。

反之，若 $f$ 保持所有这些上确界，则每个 $p_y=\bigvee_P S_y$ 都满足
$$
f(p_y)=\bigvee_Q f[S_y]\le_Q y.
$$
最后的不等式是因为 $S_y$ 的定义保证 $y$ 是 $f[S_y]$ 的上界；即使 $S_y$ 为空，这个上界条件也成立。因此 $p_y\in S_y$。它又是 $S_y$ 的上界，故是 $S_y$ 的最大元。由命题 4.4，右伴随存在且由 $g(y)=p_y$ 给出。

作为反例，设 $P=\mathcal{P}(\{a,b\})$ 按包含排序，$Q=\{0,1\}$ 按 $0<1$ 排序。令 $f(\{a,b\})=1$，其余子集的像一律为 $0$。若 $A\subseteq B$ 且 $f(A)=1$，则 $A=B=\{a,b\}$；若 $f(A)=0$，则 $0\le_Q f(B)$。所以 $f$ 单调。此时
$$
S_0=\{\varnothing,\{a\},\{b\}\},\qquad S_1=P.
$$
二者都非空，上确界也都是 $\{a,b\}$：任何上界都必须同时包含 $a$ 和 $b$。但 $\{a,b\}\notin S_0$，所以 $S_0$ 没有最大元。命题 4.4 因而排除了右伴随。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5 解。** 若 $A\subseteq A'$，则 $A'$ 中每件物品都有的特征，$A$ 中每件物品也有，所以 $\alpha(A')\subseteq\alpha(A)$。若 $B\subseteq B'$，一件物品只要具备 $B'$ 中的全部特征，就具备 $B$ 中的全部特征，所以 $\beta(B')\subseteq\beta(B)$。两个映射都反单调。

对任意 $A\subseteq X$、$B\subseteq Y$，$B\subseteq\alpha(A)$ 与 $A\subseteq\beta(B)$ 都是在说：$A$ 中每件物品都具有 $B$ 中每项特征。$A$ 或 $B$ 为空时，这一断言仍成立，因为没有违反条件的物品与特征对。所以定义 4.11 的等价式成立。

没有物品需要检查时，每个特征都满足要求，故 $\alpha(\varnothing)=Y$。没有特征需要满足时，每件物品都符合要求，故 $\beta(\varnothing)=X$。由于 $\alpha(\{3\})=\{b\}$，且物品 $1,3$ 都具有 $b$，得到 $\beta(\alpha(\{3\}))=\{1,3\}$。

由命题 4.12，$\beta\circ\alpha$ 的不动点恰好是 $\beta$ 的像。按题给特征逐项筛选，例如同时具有 $a,b$ 的只有物品 $1$，同时具有 $b,c$ 的物品则没有。各个输入的结果为
$$
\begin{array}{c|c}
B & \beta(B)\\ \hline
\varnothing & X\\
\{a\} & \{1,2\}\\
\{b\} & \{1,3\}\\
\{c\} & \{2\}\\
\{a,b\} & \{1\}\\
\{a,c\} & \{2\}\\
\{b,c\} & \varnothing\\
\{a,b,c\} & \varnothing
\end{array}
$$
去掉重复值，全部不动点是 $\varnothing,\{1\},\{2\},\{1,2\},\{1,3\},X$。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 题解。** 全部理想是
$$
\{a\},\qquad \{b\},\qquad \{a,b,c\},\qquad \{a,b,d\}.
$$
它们分别是 $a,b,c,d$ 的主理想，由命题 5.4 都是理想。为说明没有遗漏，设 $I$ 是理想。若 $c\in I$，则下闭性要求 $a,b\in I$，而 $c,d$ 在 $P$ 中没有共同上界，所以 $d\notin I$。这时 $I=\{a,b,c\}$。若 $d\in I$，也必须有 $a,b\in I$ 且 $c\notin I$，故 $I=\{a,b,d\}$。若 $c,d$ 都不在 $I$ 中，则 $I$ 是 $\{a,b\}$ 的非空子集；它不能同时含有 $a,b$，因为这两个元素没有留在 $\{a,b\}$ 内的共同上界。

$\downarrow a$ 与 $\downarrow b$ 的共同上界恰为 $\{a,b,c\}$ 和 $\{a,b,d\}$。这两个上界互不包含，所以其中没有最小者，二者没有上确界。

按第三章命题 3.2，每个理想都是空族的上界。若空族有上确界，它就必须是最小理想，从而同时包含在 $\{a\}$ 和 $\{b\}$ 中。二者交集为空，而理想非空，所以空族也没有上确界。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 题解。** 对非空有限子集的元素个数作归纳。若子集只有一个元素，该元素就是属于 $I$ 的共同上界。设 $\{x_1,\ldots,x_n\}\subseteq I$ 已有共同上界 $u\in I$，再加入 $x_{n+1}\in I$。按定义 5.1，由 $I$ 的有向性可取 $v\in I$ 使 $u\le v$ 且 $x_{n+1}\le v$。由传递性，前 $n$ 个元素也都不超过 $v$，因此 $v$ 是新子集的共同上界，归纳完成。

若 $I$ 本身有限，它是自己的一个非空有限子集，因而有共同上界 $u\in I$。这就是说 $u$ 是 $I$ 的最大元。由命题 5.4，$I=\downarrow u$。若 $P$ 有限，则它的每个理想都有限，故每个理想都是主理想嵌入的像，嵌入为满射。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 题解。** 在链 $Q$ 中，每个非空子集都是有向的。设 $D\subseteq Q$ 非空。若 $t\in D$，则 $t$ 是 $D$ 的最大元，也是上确界。若 $D\subseteq\mathbb{N}_0$ 且在 $\mathbb{N}_0$ 中有上界，则 $D$ 包含在某个有限初段内，有最大元，该最大元仍是 $D$ 在 $Q$ 中的上确界。若 $D\subseteq\mathbb{N}_0$ 且在 $\mathbb{N}_0$ 中没有上界，则 $t$ 是它在 $Q$ 中的唯一上界。三种情形都存在上确界，所以 $Q$ 是 dcpo。

特别地，$\bigvee_Q\mathbb{N}_0=t$。但没有 $n\in\mathbb{N}_0$ 满足 $t\le n$。以 $D=\mathbb{N}_0$ 检验定义 5.9，可知 $t$ 在 $Q$ 中不紧。

在 $Q$ 中计算主理想时，$\downarrow n=\{0,\ldots,n\}$，这些主理想按包含排成非空链。由命题 5.6，
$$
\bigvee_{\operatorname{Idl}(Q)}\{\downarrow n:n\in\mathbb{N}_0\}
=\bigcup_{n\in\mathbb{N}_0}\downarrow n
=\mathbb{N}_0
\subsetneq \downarrow t=Q.
$$
由定理 5.10，$\downarrow t$ 是紧元，尽管它是无限集。这也说明，主理想嵌入虽保留原来的次序，却未必保留原来已有的有向上确界。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 题解。** 由于 $I$ 非空，两个投影都非空。若 $a\in A$ 且 $a'\le a$，取 $b$ 使 $(a,b)\in I$。由 $(a',b)\le(a,b)$ 和 $I$ 的下闭性，$(a',b)\in I$，故 $a'\in A$。若 $b\in B$ 且 $b'\le b$，取 $a$ 使 $(a,b)\in I$；由 $(a,b')\le(a,b)$ 得 $(a,b')\in I$，故 $b'\in B$。因此两个投影都是非空下集，而 $\mathbb{N}_0$ 中任意两数的较大者仍是这两数之一，故两个投影都是理想。

按投影的定义，$I\subseteq A\times B$。任取 $(a,b)\in A\times B$，可在 $I$ 中分别找到 $(a,b_0)$ 与 $(a_0,b)$。由 $I$ 的有向性，存在 $(r,s)\in I$ 同时在这两点上方，于是 $a\le r$、$b\le s$。所以 $(a,b)\le(r,s)$，由下闭性得 $(a,b)\in I$，从而 $I=A\times B$。

反过来，若 $A,B$ 都是 $\mathbb{N}_0$ 的理想，则 $A\times B$ 非空，且由两个坐标各自的下闭性可知它是下集。给定 $(a_1,b_1),(a_2,b_2)\in A\times B$，点 $(\max\{a_1,a_2\},\max\{b_1,b_2\})$ 仍在 $A\times B$ 中，且同时在两点上方。故 $A\times B$ 是理想。

沿用例题 5.2 的记号 $I_m=\{0,\ldots,m\}$。对任意 $(m,n)\in P$，有 $\downarrow(m,n)=I_m\times I_n$。由定理 5.10，紧元恰为这些 $I_m\times I_n$，其中 $m,n$ 可取任意非负整数。

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**练习 5.5 题解。** 对每个 $S\subseteq\mathbb{N}_0$，$I_S$ 都含有元素 $\varnothing$，所以 $I_S$ 本身不是空集。若 $F\in I_S$ 且 $G\in P$ 满足 $G\subseteq F$，则 $G\subseteq S$，故 $G\in I_S$。若 $F,G\in I_S$，则 $F\cup G$ 仍是 $S$ 的有限子集，并且同时包含 $F,G$。按定义 5.1，$I_S$ 是理想。

给定理想 $I$，令 $S=\bigcup_{G\in I}G$。每个 $G\in I$ 都是 $S$ 的有限子集，因此 $I\subseteq I_S$。反过来，任取 $F\in I_S$。若 $F=\varnothing$，因为 $I$ 非空且是下集，故 $F\in I$。若 $F\ne\varnothing$，则每个 $x\in F$ 都在某个 $G\in I$ 中，因而 $\{x\}\in I$。对由这些单点集组成的非空有限子集使用练习 5.2，得到一个共同上界 $H\in I$。这里的次序是包含，所以 $F\subseteq H$。由下闭性，$F\in I$，从而 $I=I_S$。

若 $S\subseteq T$，则每个 $S$ 的有限子集也是 $T$ 的有限子集，因此 $I_S\subseteq I_T$。若 $I_S\subseteq I_T$，则对每个 $x\in S$，都有 $\{x\}\in I_S\subseteq I_T$，故 $x\in T$。于是 $I_S\subseteq I_T$ 当且仅当 $S\subseteq T$，这也给出表示的唯一性。

若 $S$ 有限，则 $S\in P$ 且 $I_S=\downarrow S$，由定理 5.10 知 $I_S$ 紧。若 $I_S$ 紧，则由同一定理，$I_S=\downarrow F=I_F$，其中 $F\in P$ 是有限集。表示的唯一性给出 $S=F$。因此紧元恰好是以有限 $S$ 得到的那些 $I_S$，其中也包括 $I_\varnothing=\{\varnothing\}$。

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**练习 6.1 题解。** 在链中，二元并是两者中较大的一个，二元交是较小的一个。例 6.9 的全序计算说明这两种运算满足分配律，所以定理 6.8 适用。

若 $c_i=a\vee b$，则 $c_i$ 必等于 $a,b$ 中的一个。由定义 6.1，除去最小元 $c_0$ 后，其余都是并不可约元素，故 $J(L)=\{c_1,\ldots,c_n\}$。在这条有限链中，每个非空下闭集都有最大元，若该最大元是 $c_k$，由下闭性，该集合正是 $\{c_1,\ldots,c_k\}$。反过来，这样的每个初段都下闭。它的原像是 $c_k$，因为 $J_{c_k}=\{c_1,\ldots,c_k\}$；空集的原像是 $c_0$。共得到 $n+1$ 个下闭集。若 $n=0$，则 $J(L)=\varnothing$，唯一的下闭集是空集，对应唯一的元素 $c_0$。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**练习 6.2 题解。** 下闭性的全部要求是：若选 $r$，必须选 $p,q$；若选 $s$，必须选 $q$。这是全部要求，因为题中已经列出所有严格比较。先决定选哪些极小元素，再决定能否添加 $r,s$：

- $p,q$ 都不选，只能得到 $\varnothing$；
- 只选 $p$，只能得到 $\{p\}$；
- 只选 $q$，可以得到 $\{q\}$、$\{q,s\}$；
- 同时选 $p,q$，则 $r,s$ 可分别选或不选，得到 $\{p,q\}$、$\{p,q,r\}$、$\{p,q,s\}$、$\{p,q,r,s\}$。

共八个下闭集。由命题 6.7，题给两个集合的并是并集 $\{p,q,r,s\}$，交是交集 $\{q\}$。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**练习 6.3 题解。** 由[第二章练习 2.3](02_lattices_and_distributivity.md#习题)，不可比的两对 $\{a,c\}$、$\{b,c\}$ 的交为 $0$、并为 $1$；可比元素的并是较大者。

$a,c$ 的严格下方各只有 $0$；$b$ 的严格下方只有 $0,a$，其中任意两个元素的并至多为 $a$。故 $a,b,c$ 都并不可约。$0$ 被定义 6.1 排除，而 $1=a\vee c$ 不是并不可约。所以 $J(N_5)=\{a,b,c\}$。

若 $x,y$ 都不在 $a$ 的上方，也不等于 $a$，则二者都属于 $\{0,c\}$，其并至多为 $c$，仍不在 $a$ 的上方，也不等于 $a$。因此，只要 $a\le x\vee y$，就有 $a\le x$ 或 $a\le y$，所以 $a$ 并素。同样，若 $c\not\le x$ 且 $c\not\le y$，则 $x,y\in\{0,a,b\}$，其并至多为 $b$，故 $c\not\le x\vee y$，所以 $c$ 并素。至于 $b$，虽然 $b\le a\vee c=1$，却有 $b\not\le a$ 和 $b\not\le c$，故 $b$ 不并素。

在 $J(N_5)$ 中，唯一的严格比较是 $a<b$，所以 $\{a,c\}$ 下闭。若它等于 $J_x$，则 $x$ 同时在 $a,c$ 上方，故 $x=1$，这又会使 $b\in J_x$，矛盾。直接合并也得到 $a\vee c=1$；把这个并重新写成清单，就被迫补上标签 $b$。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**练习 6.4 题解。** 由传递性，每个 $\downarrow p$ 都下闭；由自反性，它包含 $p$，所以不是最小元 $\varnothing$。若 $\downarrow p=A\cup B$，其中 $A,B$ 都下闭，则 $p$ 至少属于 $A,B$ 中的一个。若属于 $A$，下闭性给出 $\downarrow p\subseteq A$，再由 $A\subseteq\downarrow p$ 得到 $A=\downarrow p$；若属于 $B$，同样得到 $B=\downarrow p$。由命题 6.7，并集是这个格的并，所以定义 6.1 给出 $\downarrow p$ 并不可约。

反过来，设 $D$ 是 $\mathcal{D}(P)$ 中的并不可约元素。对每个 $p\in D$，有 $\downarrow p\subseteq D$，且 $p\in\downarrow p$。因此
$$
D=\bigcup_{p\in D}\downarrow p.
$$
按命题 6.7，右边是有限分配格 $\mathcal{D}(P)$ 中的有限并。命题 6.4 说明 $D$ 在该格中并素，于是引理 6.5 给出某个 $p\in D$，使 $D\subseteq\downarrow p$。结合反向包含，得到 $D=\downarrow p$。

若 $p\le_P q$，则由传递性，$\downarrow p\subseteq\downarrow q$；若 $\downarrow p\subseteq\downarrow q$，则 $p\in\downarrow p\subseteq\downarrow q$，所以 $p\le_P q$。这既给出保序与反映序，也由反对称性给出单射。结合已经证明的满射，得到序同构。若 $P$ 为空，则 $\mathcal{D}(P)$ 只有最小元，没有并不可约元素，此时两边都是空偏序集。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**练习 6.5 题解。** 对给定的 $D$，令 $u=\bigvee_L D$。由于 $D$ 的每个元素都是不超过 $u$ 的并不可约元素，所以 $D\subseteq J_u$。若 $D\subseteq J_x$，则 $x$ 是 $D$ 在 $L$ 中的上界，故 $u\le x$。由传递性，$J_u\subseteq J_x$，这就证明了 $J_u$ 的最小性。若 $D$ 为空，则 $u=0$，同一个论证仍成立。这里实际用到的等价是 $\bigvee_L D\le x$ 当且仅当 $D\subseteq J_x$；两边的映射都是单调的，故按[第四章](04_galois_connections_and_closures.md)定义 4.1 与命题 4.7，$D\mapsto J_{\bigvee_L D}$ 也可看成伴随复合给出的闭包，恰好把一份清单补成能由原格元素实现的清单。

若 $L$ 分配，由定理 6.8，$\mathcal{F}=\mathcal{D}(P)$，再由命题 6.7，$\mathcal{F}$ 对二元并集封闭。

反过来，假设 $\mathcal{F}$ 对二元并集封闭。取 $x,y\in L$，令 $D=J_x\cup J_y$。一个元素是 $D$ 的上界，当且仅当它同时是 $J_x,J_y$ 的上界。由引理 6.2，后一个条件等价于它同时在 $x,y$ 上方。因此 $\bigvee_L D=x\vee y$。按第一问，$J_{x\vee y}$ 是 $\mathcal{F}$ 中包含 $D$ 的最小成员；因为 $D$ 本身就在 $\mathcal{F}$ 中，故 $J_{x\vee y}=D$。

对交则不需要封闭性的假设：由最大下界的定义，$J_{x\wedge y}=J_x\cap J_y$。又由引理 6.2，若 $J_x=J_y$，取并便得 $x=y$。因此 $x\mapsto J_x$ 是到 $\mathcal{F}$ 的双射，并把 $L$ 的并、交分别对应到并集、交集。命题 6.7 证明中列出的两条集合分配式在 $\mathcal{F}$ 中都成立，通过这份对应带回 $L$，便得到 $L$ 的两条分配律。

</div>

## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**练习 7.1　解。** 由命题 7.2，全部理想是 $\downarrow_L c_t$，全部滤子是 $\uparrow_L c_t$，两处均有 $0\le t<n$。在链中，交是两项中较小的一项，并是两项中较大的一项。所以若交属于某个理想，就已有一项属于它；若并属于某个滤子，就已有一项属于它。由定义 7.3，这里每个真理想和每个真滤子都是素的。

全部互补素对是
$$
\bigl(\downarrow_L c_{s-1},\ \uparrow_L c_s\bigr),
\qquad 1\le s<n.
$$
确实，一个元素不超过 $c_{s-1}$，当且仅当它没有达到 $c_s$。若 $n=1$，这个指标范围为空，没有素对。若 $j<k$，则 $\uparrow_L c_s$ 含 $c_k$ 而不含 $c_j$ 当且仅当 $j<s\le k$，所以共有 $k-j$ 个。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**练习 7.2　解。** 若 $p\le q$，任何含 $q$ 的下闭集也含 $p$，所以 $F_q\subseteq F_p$。反过来，若 $F_q\subseteq F_p$，则下闭集 $\downarrow_P q$ 因为含 $q$ 而在 $F_q$ 中，于是它也含 $p$，即 $p\le q$。取补集使包含方向反转，因此 $F_q\subseteq F_p$ 等价于 $I_p\subseteq I_q$。

若 $p$ 不是极大元，则存在 $q>p$。由刚证的包含关系和定理 7.5 的单射性，有 $I_p\subsetneq I_q$，且 $I_q$ 是真理想，故 $I_p$ 不极大。

若 $p$ 是极大元，设 $K$ 是任一包含 $I_p$ 的真理想。$K$ 不含顶元 $P$，所以它与主滤子 $\{P\}=\uparrow_{\mathcal D(P)}P$ 不交。由定理 7.7，$K$ 包含在某个素理想中；按定理 7.5，将它写作 $I_q$。现在 $I_p\subseteq K\subseteq I_q$，故 $p\le q$。由 $p$ 的极大性知 $p=q$，从而 $K=I_p$。这证明了 $I_p$ 在真理想中极大。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**练习 7.3　解。** 若 $S=P$，任取 $A\setminus B$ 中的一点即可，因为 $A\nsubseteq B$ 正是说这个差集非空。反过来，固定任意 $p\in P$，取
$$
A=\downarrow_P p,\qquad B=\downarrow_P p\setminus\{p\}.
$$
$A$ 下闭。若 $y\in B$ 且 $x\le y$，则 $x\le p$；若 $x=p$，就有 $p\le y\le p$，这会推出 $y=p$，与 $y\in B$ 矛盾。因此 $x\in B$，证明了 $B$ 也下闭。

这对下闭集满足 $A\setminus B=\{p\}$，所以能从 $S$ 中找到所需的点，就必须有 $p\in S$。对每个 $p$ 都如此，故 $S=P$。当 $P=\varnothing$ 时并无这样的点需要检查，且唯一的 $S$ 已等于 $P$。按定理 7.5，每个素滤子都是某个 $F_q$；它含 $A$ 而不含 $B$ 当且仅当 $q\in A\setminus B$。因此本题构造的这一对只能用 $F_p$ 来分开。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**练习 7.4　解。** 充要条件是
$$
\bigwedge U\nleq\bigvee V.
$$
设 $G$ 是素滤子。若 $U\subseteq G$，则由于 $U$ 有限，反复用交封闭性可得 $\bigwedge U\in G$；若 $U$ 为空，则用 $1\in G$。反过来，每个 $u\in U$ 都在 $\bigwedge U$ 上方，所以只要 $\bigwedge U\in G$，上闭性就给出 $U\subseteq G$。

由命题 7.4，$J=L\setminus G$ 是素理想。要求 $G$ 不含 $V$ 中的任何元素，就是要求 $V\subseteq J$。若 $V\subseteq J$，反复用并封闭性得到 $\bigvee V\in J$；若 $V$ 为空，则用 $0\in J$。反过来，$\bigvee V\in J$ 时由下闭性得 $V\subseteq J$。所以所求恰是一个含 $\bigwedge U$ 而不含 $\bigvee V$ 的素滤子，定理 7.7 给出上述条件。

在例题 7.6 中取 $U=\{A,B\}$、$V=\{O\}$。$A$ 和 $B$ 都不小于或等于 $O$，但 $\bigwedge U=A\cap B=O=\bigvee V$。任何同时含 $A,B$ 的滤子都要含它们的交 $O$，因而不可能满足排除 $O$ 的要求。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**练习 7.5　解。** 候选理想至少有 $I$，并且它们都是有限集 $L$ 的子集，所以只有有限多个。取基数最大的一个就得到按包含关系极大的候选。以下论证适用于任意这样的极大元 $M$。因为 $1\in F$ 且 $M\cap F=\varnothing$，所以 $1\notin M$，即 $M$ 为真理想。

由命题 7.2，写 $M=\downarrow_L m$、$F=\uparrow_L f$。对任意 $x\in L$，$\downarrow_L(m\vee x)$ 是同时包含 $M$ 和 $x$ 的最小理想：它本身是理想且包含二者，而任何包含 $M$ 和 $x$ 的理想都必须含 $m\vee x$，进而含其下方的所有元素。

若 $x\notin M$，则 $\downarrow_L(m\vee x)$ 严格包含 $M$。它仍包含 $I$，所以按 $M$ 的极大性，它必与 $F$ 相交。交集中任一元素都在 $f$ 上方、在 $m\vee x$ 下方，于是 $f\le m\vee x$。若 $y\notin M$，同样得到 $f\le m\vee y$。由交的最大下界性质和分配律，
$$
f\le (m\vee x)\wedge(m\vee y)=m\vee(x\wedge y).
$$
如果还有 $x\wedge y\in M$，则 $x\wedge y\le m$，右端等于 $m$。这样 $f\le m$，所以 $f\in M\cap F$，矛盾。因此 $x\wedge y$ 在 $M$ 中时，$x,y$ 至少有一项在 $M$ 中。按定义 7.3，$M$ 是素理想。

</div>

## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**练习 8.1　解。** 非空子格沿用原格的交、并与序，所以对子格内 $x\le z$，模律在原格中成立，且两端都在子格内，故在子格中仍成立。特别地，每个非空区间是子格，因而也是模格。

对偶格交换 $\vee,\wedge$ 并反向排列。若 $x\le_{\mathrm{op}}z$，则原格中 $z\le x$。在原格中对 $(z,y,x)$ 使用模律，得 $z\vee(y\wedge x)=(z\vee y)\wedge x$。交换二元运算的参数并调换等式左右，得到 $x\wedge(y\vee z)=(x\wedge y)\vee z$，正是所求的对偶格模律。

若每个因子满足模律，则在直积中 $x\le z$ 蕴含各坐标分别成立 $x_i\le z_i$；左右两端的第 $i$ 个坐标按该因子的模律相等。因此整个直积满足模律。反过来，固定其余每个因子中的任意一点，通过只改变第 $i$ 个坐标，把第 $i$ 个因子嵌成直积的子格。应用第一部分，即得每个因子满足模律。零个因子的直积按一元格理解，此时结论也成立。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**练习 8.2　解。** $360=2^3\cdot3^2\cdot5$。把因数 $2^i3^j5^k$ 对应到坐标 $(i,j,k)$，其中 $0\le i\le3$、$0\le j\le2$、$0\le k\le1$。整除当且仅当三个坐标分别不减，因此这是三个有限链的积。交、并分别按坐标取最小、最大；一个全序对这两项运算满足分配律，因为比较另外两项后，较大（或较小）的那项控制两端。按坐标使用分配律，积也是分配格，因此是模格。

覆盖恰是某一坐标增加一，其他不变：若增加的总量至少为二，可以先只把其中一个坐标增加一，插出中间元素；若总量为一则不能插入。底元对应 $(0,0,0)$，故 $\rho(2^i3^j5^k)=i+j+k$。

$a=72,b=30$ 的最大公因数为 $6$，最小公倍数为 $360$。区间 $[6,72]$ 的因数取 $k=0$、$1\le i\le3$、$1\le j\le2$；区间 $[30,360]$ 取同样的 $i,j$，但 $k=1$。转置的正向映射是取和 $30$ 的最小公倍数，逐项为
$$
6\mapsto30,\quad12\mapsto60,\quad24\mapsto120,\qquad
18\mapsto90,\quad36\mapsto180,\quad72\mapsto360.
$$
反向取和 $72$ 的最大公因数，逐项返回。左区间内从 $(1,1,0)$ 到 $(3,2,0)$，每条极大链必须有两次增加 $i$、一次增加 $j$；三步里选择哪一步增加 $j$ 得恰好三条链。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**练习 8.3　解。** $U\cap W=\mathbb Re_2$，$U+W=\mathbb R^4$。在 $U$ 中除去公共方向 $e_2$，任何严格介于 $\mathbb R e_2$ 与 $U$ 的子空间必是二维，其中另一独立方向可取 $a e_1+b e_3$，且 $(a,b)\ne(0,0)$：先从第二个生成向量减去其 $e_2$ 分量即可。若 $a\ne0$，可除以 $a$ 后写作 $e_1+t e_3$，其中 $t=b/a$；若 $a=0$，则取 $e_3$。因此全部中间子空间和它们的像是
$$
\begin{aligned}
\operatorname{span}(e_2,e_1+t e_3)&\longmapsto
   \operatorname{span}(e_2,e_4,e_1+t e_3),\qquad t\in\mathbb R,\\
\operatorname{span}(e_2,e_3)&\longmapsto \operatorname{span}(e_2,e_4,e_3).
\end{aligned}
$$
各参数给出不同的方向。定理 8.5 表明右边没有遗漏，也可将每个像与 $U$ 取交，逐一恢复左边。

线性映射 $u\mapsto u+W$ 的核是 $U$ 中同时属于 $W$ 的向量，即 $U\cap W$。两个 $u,u'$ 的像相等当且仅当 $u-u'\in U\cap W$，因此在 $U/(U\cap W)$ 上给出定义良好的单射。对于任意 $(u+w)+W\in(U+W)/W$，有 $(u+w)+W=u+W$，故还满射。所得向量空间同构解释了两个格区间相比其底端恰好具有同样数量的可选方向。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**练习 8.4　解。** 固定 $x\le z$，记 $s=x\vee(y\wedge z)$、$t=(x\vee y)\wedge z$。任意格都有 $s\le t$。由公式和 $x\wedge z=x$，
$$
\begin{aligned}
r(s)
&=r(x)+r(y\wedge z)-r(x\wedge y)\\
&=r(x)+r(y)+r(z)-r(y\vee z)-r(x\wedge y),\\
r(t)
&=r(x\vee y)+r(z)-r((x\vee y)\vee z)\\
&=r(x)+r(y)-r(x\wedge y)+r(z)-r(y\vee z).
\end{aligned}
$$
第一行用 $x\wedge(y\wedge z)=x\wedge y$；最后一行用 $(x\vee y)\vee z=y\vee z$。所以 $r(s)=r(t)$。若 $s<t$，严格保序会给出 $r(s)<r(t)$，矛盾，故 $s=t$。证明未使用链长。严格性不可只改为单调性：取任何格的常值函数，它单调且满足相同的加法公式，但并不能保证原格满足模律。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**练习 8.5　解。** 同链元素的交、并分别是较小、较大者；跨链的两个内点唯一共同下界是 $0$，唯一共同上界是 $1$。因此交、并总存在。若区间不同于 $[0,1]$，其端点至少有一项是内点，或者两端相同。这样的区间本身是链，故极大链唯一。在整个区间 $[0,1]$ 内，极大链必须任选一边并把该边两个内点都包含进去，因此两条链都长三步。

取 $x=a_1,y=b_1,z=a_2$，则 $x\le z$，且
$$
x\vee(y\wedge z)=a_1\vee0=a_1,\qquad
(x\vee y)\wedge z=1\wedge a_2=a_2 .
$$
所以不满足模律。取秩为从 $0$ 出发的极大链长度，$\rho(a_1)=\rho(b_1)=1$，但 $a_1\wedge b_1=0$、$a_1\vee b_1=1$，故秩公式的两边分别为 $2$ 与 $3$。可见所有区间的极大链等长并不自动给出模格的维数式。

</div>

## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**练习 9.1　解。** 对 $A\subseteq X$，令 $I_A=\{F:F\subseteq A,\ F\text{ 有限}\}$；它含空集且对取有限并封闭，是下闭的，故是理想。对理想 $I$，令 $A_I=\bigcup_{F\in I}F$。显然 $I\subseteq I_{A_I}$；反向，设有限集 $F\subseteq A_I$。若 $F$ 非空，对每个 $x\in F$ 取到一个含 $x$ 的 $G_x\in I$，则 $\bigcup_{x\in F}G_x\in I$，再用下闭性得 $F\in I$。若 $F$ 为空，则直接用 $\varnothing\in I$。故 $I=I_{A_I}$。另一方面，$A_{I_A}=A$：一侧由所有 $F\subseteq A$ 得到，另一侧由每个 $x\in A$ 都给出 $\{x\}\in I_A$ 得到。

这些构造都保序，互为逆映射，因而为完备格同构。定理 9.5 说明理想格的紧元是 $\downarrow_{\operatorname{Fin}(X)}F$，它们恰对应有限子集 $F$。若 $X=\varnothing$，两侧都是一元格，唯一元素就是空集（或主理想 $\{\varnothing\}$），当然紧。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**练习 9.2　解。** 先设 $L_1,L_2$ 为两非空完备格。若 $k_1\in L_1,k_2\in L_2$ 都紧，且 $(k_1,k_2)\le\bigvee D$，$D$ 为直积中的有向子集，则两个坐标投影都是有向集，且 $\bigvee D$ 由两投影的上确界逐项组成。分别用紧性在 $D$ 中找到第一坐标不低于 $k_1$ 的一项和第二坐标不低于 $k_2$ 的一项，再在 $D$ 中取一个同时压住两项的元素。这个元素盖住 $(k_1,k_2)$，所以后者紧。

反过来，设 $(k_1,k_2)$ 紧。对任意有向 $E\subseteq L_1$ 满足 $k_1\le\bigvee E$，取 $D=\{(e,k_2):e\in E\}$。它有向，且 $(k_1,k_2)\le(\bigvee E,k_2)=\bigvee D$。紧性给出一个 $e\in E$ 盖住 $k_1$，故 $k_1$ 紧；同理 $k_2$ 紧。

由练习 9.1 与例题 9.3，本题的紧元恰是 $(F,0)$，其中 $F$ 有限。任取 $A\subseteq X$ 和 $t>0$，$(A,t)$ 下方的全部紧元之并是 $(A,0)$，因为有限子集的并集是 $A$，所以 $(A,t)$ 无法由它们恢复。乘积完备格不是代数格。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**练习 9.3　解。** 保并使 $f$ 保序：若 $s\le u$，由 $s\vee u=u$ 得 $f(s)\vee f(u)=f(u)$。集合 $\widehat f(I)$ 含 $0$ 且下闭。若 $t,t'$ 分别在 $f(s),f(s')$ 下方，其中 $s,s'\in I$，则
$$
t\vee t'\le f(s)\vee f(s')=f(s\vee s'),
$$
而 $s\vee s'\in I$，所以 $\widehat f(I)$ 是理想。又因 $f$ 保序，$\widehat f(\downarrow_S s)=\downarrow_T f(s)$，因此它保持紧元。

令 $\mathcal A$ 为一族理想。任何 $I\in\mathcal A$ 都包含于 $\bigvee\mathcal A$，所以 $\bigvee_{I\in\mathcal A}\widehat f(I)\subseteq \widehat f(\bigvee\mathcal A)$。对反方向，若 $t\le f(s)$ 且 $s\in\bigvee\mathcal A$，定理 9.5 给出有限 $F\subseteq\bigcup_{I\in\mathcal A}I$ 满足 $s\le\bigvee F$。于是 $t\le\bigvee_{u\in F}f(u)$，并且每个 $f(u)$ 都属于某个 $\widehat f(I)$。再用定理 9.5，得 $t\in\bigvee_{I\in\mathcal A}\widehat f(I)$。若 $F=\varnothing$，用 $f(0)=0$，论证仍然给出 $t=0$，覆盖空族情形。

反过来，令 $H:\operatorname{Idl}(S)\to\operatorname{Idl}(T)$ 保持任意上确界和紧元。按定理 9.5，$H(\downarrow_S s)$ 唯一写作 $\downarrow_T f(s)$。底理想分别为 $\downarrow_S0$、$\downarrow_T0$，用空并可知 $f(0)=0$。两个主理想的并是其生成元的并所生成的主理想，对这个等式用 $H$，得 $f(s\vee u)=f(s)\vee f(u)$。对任意理想 $I$，
$$
H(I)=\bigvee_{s\in I}H(\downarrow_S s)=\bigvee_{s\in I}\downarrow_T f(s).
$$
因 $I$ 有向且 $f$ 保序，最后一族有向，其上确界是并集。这个并集就是 $\widehat f(I)$。主理想的生成元唯一，故 $f$ 也唯一。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**练习 9.4　解。** $R$ 交换，理想就是其正则模的子模。每个 $I_n$ 由 $n$ 个元素生成，由命题 9.8 知它紧。对每个 $n$，取环同态 $\phi_n:R\to\mathbb R[t]$，令 $\phi_n(x_{n+1})=t$，令其他 $x_j$ 都映到 $0$，实系数不变。每个多项式只含有限变量，按这些值代入便有定义，代入保持加、乘及单位。$I_n$ 的所有生成元都在核内，所以 $I_n\subseteq\ker\phi_n$；但 $x_{n+1}$ 的像为 $t\ne0$，故它不在 $I_n$。

全体 $I_n$ 递增，且 $I=\bigcup_{n\ge1}I_n$：$I$ 的每个元素按生成理想的定义是有限项 $r_j x_j$ 之和，只需把所有所用指标压在同一个 $n$ 内。其余方向是每个 $I_n\subseteq I$。因此 $I$ 是该有向族的上确界，并且其中没有一项包含 $I$。这证明 $I$ 不紧，由命题 9.8 也不有限生成。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**练习 9.5　解。** 在 $M=R\oplus R/I$ 中取 $A=R(1,0)$ 与 $B=R(1,1+I)$。它们分别由 $(r,0)$ 和 $(r,r+I)$ 类型的元素组成，故是循环子模。若某个元素同时在两者之内，第一坐标强制两种表示用的是同一个 $r$；第二坐标相等当且仅当 $r+I=0+I$，即 $r\in I$。反之，任意这样的 $r$ 确实给出公共元素。因此
$$
A\cap B=\{(r,0):r\in I\}\cong I
$$
为 $R$ 模同构，映射为第一坐标投影及其逆 $r\mapsto(r,0)$。若交有限生成，其有限生成元投影会生成 $I$，违反练习 9.4。故按命题 9.8，$A,B$ 都紧，但 $A\cap B$ 不紧。于是代数格的紧元一般只保证含底元、对有限并封闭，并不保证对原格的二元交封闭；这说明定理 9.6 使用的是并半格，不应要求紧元在原格中构成子格。

</div>

## 第十章

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

**练习 10.1 题解。** 记 $U_1=\{1\}$、$U_b=\{b,1\}$、$U_c=\{c,1\}$、$U_{bc}=\{b,c,1\}$。上集若含 $0$ 就是 $Q$；若不含 $0$ 但非空就必须含 $1$，这时是否纳入 $b,c$ 可分别决定。所以
$$
L=\{\varnothing,U_1,U_b,U_c,U_{bc},Q\}.
$$
逐点取值给出四个素滤子：
$$
P_0=\{Q\},\quad P_b=\{U_b,U_{bc},Q\},\quad
P_c=\{U_c,U_{bc},Q\},\quad
P_1=\{U_1,U_b,U_c,U_{bc},Q\}.
$$
它们穷尽全部：任一素滤子有非空的最小成员 $A$，可把 $A$ 写成 $\bigcup_{q\in A}\uparrow q$。由有限并的素性，有某个 $\uparrow q$ 属于滤子；最小性与 $\uparrow q\subseteq A$ 合起来给出 $A=\uparrow q$。这个滤子正是 $P_q$。由列表知包含序为 $P_0<P_b,P_c<P_1$，$P_b,P_c$ 不可比。$\widehat{U_1}=\{P_1\}$ 含 $P_1$ 而不含 $P_b$，是所需的闭开上集。反向不能分开两者，因为所有含 $P_b$ 的上集都含 $P_1$。

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

**练习 10.2 题解。** 写 $v=(1_L,0_M)$、$w=(0_L,1_M)$。它们的交为底、并为顶，所以有界格同态 $g:L\times M\to\mathbf 2$ 在这两点恰好取一个 $1$。若 $g(v)=1$，则 $g(w)=0$，由 $(0_L,b)\le w$ 得 $g(0_L,b)=0$；再用 $(a,b)=(a,0_M)\vee(0_L,b)$，有 $g(a,b)=g(a,0_M)$。映射 $a\mapsto g(a,0_M)$ 保持格运算和两界，在 $1_L$ 的取值由 $g(v)=1$ 保证。反向每个 $L$ 的二值同态复合第一投影，都给出这一类。$g(w)=1$ 的一类由同样的计算对应 $M$。

在滤子表述中，两类恰是闭开集 $\widehat v$ 和 $\widehat w$。在第一类内，$(a,b)$ 的测试等于 $a$ 的测试；每个 $a$ 测试也由 $(a,0_M)$ 恢复。因此对应在两边都连续。第二类的拓扑同理。比较包含关系同样可逐坐标还原；跨类时一边含 $v$ 不含 $w$，另一边相反，所以不可能包含。若某因子是一元格，其谱为空，对应部分自然消失。

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

**练习 10.3 题解。** 先设每个元素 $a$ 都有补元 $a'$。若不同素滤子满足 $P\subsetneq Q$，取 $a\in Q\setminus P$。因 $a\vee a'=1\in P$，必有 $a'\in P\subseteq Q$。于是 $a,a'\in Q$，会迫使 $0=a\wedge a'\in Q$，矛盾。

反之，设谱的序是反链。对任意 $a$，$\widehat a$ 的补集是闭开集，也自动是上集。由定理 10.3，这个补集是某个 $\widehat{a'}$。用表示的单射性和并交公式得到 $a\vee a'=1$、$a\wedge a'=0$。故 $L$ 为有补的有界分配格，即 Boolean 代数。谱为空时，表示表明 $L$ 只有一个元素；按本书允许 $0=1$ 的约定，这是一元 Boolean 代数，结论仍成立。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

**练习 10.4 题解。** 若 $h$ 单射，则它反映序：从 $h(a)\le h(b)$ 得 $h(a\wedge b)=h(a)$，由单射得 $a\wedge b=a$、即 $a\le b$。给定素滤子 $P$，令 $I=L\setminus P$，于 $M$ 中取
$$
F'=\{m:\exists p\in P,\ h(p)\le m\},\qquad
I'=\{m:\exists i\in I,\ m\le h(i)\}.
$$
前者为含 $h[P]$ 的最小滤子：它上闭，含顶；两项取交可用 $p\wedge q\in P$ 作见证；任一含 $h[P]$ 的滤子都由上闭性包含它。后者由同样的并运算论证为含 $h[I]$ 的最小理想。若二者相交，则有 $h(p)\le h(i)$，反映序给出 $p\le i$，会使 $i\in P$，矛盾。用定理 10.1 取含 $F'$ 且避开 $I'$ 的素滤子 $Q$。于是 $h^{-1}(Q)$ 含 $P$ 且避开 $I$，恰等于 $P$。

反过来，若 $X_h$ 满射，且 $h(a)=h(b)$，则对每个 $P\in X_L$ 可写 $P=h^{-1}(Q)$。此时 $a\in P$ 当且仅当 $h(a)\in Q$，也当且仅当 $b\in P$。因此 $\widehat a=\widehat b$，由表示的单射性得 $a=b$。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

**练习 10.5 题解。** 若 $h$ 满射，且 $h^{-1}(P)\subseteq h^{-1}(Q)$，对每个 $m\in P$ 取 $a$ 使 $h(a)=m$，便有 $a\in h^{-1}(P)\subseteq h^{-1}(Q)$，即 $m\in Q$。因此 $X_h$ 反映序，加上它原本保序，所以是序嵌入。

现证提示中的延拓。$Y$ 是闭子空间，故紧；设 $U$ 是 $Y$ 的闭开上集，则 $U$ 与 $Y\setminus U$ 均紧。给定 $x\in U$，对每个 $y\in Y\setminus U$ 有 $x\nleq y$（$Y$ 沿用原序）。由 Priestley 分离性，所有含 $x$ 的闭开上集之补覆盖 $Y\setminus U$。取有限子覆盖，令 $W_x$ 为对应闭开上集之交，便有 $x\in W_x$ 和 $W_x\cap Y\subseteq U$；当 $Y\setminus U$ 为空时可取 $W_x=X_L$。这些 $W_x$ 覆盖 $U$，取有限子覆盖并为 $W$，则 $W$ 是闭开上集且 $W\cap Y=U$。若 $U=\varnothing$，取 $W=\varnothing$。

若 $X_h$ 是序嵌入，则它单射，由紧到 Hausdorff，故其像 $Y$ 闭，且 $X_M\to Y$ 为同胚和序同构。给任意 $m\in M$，将 $\widehat m$ 放到 $Y$ 上得到闭开上集 $U$；按上段延拓为 $X_L$ 的闭开上集，由表示可写为 $\widehat a$。拉回到 $X_M$ 得 $\widehat{h(a)}=\widehat m$，所以 $h(a)=m$。

仅是集合双射不够。取 $L=\{\varnothing,\{v\},\{u,v\}\}$、$M=\mathcal P(\{u,v\})$，令 $h$ 为包含。$M$ 的素滤子是两个单点取值滤子（$\{u\},\{v\}$ 的并为顶、交为底，恰有一项被滤子接纳）；$L$ 的两个素滤子由非底元各生成一个，其最小成员分别为 $\{u,v\}$、$\{v\}$。$X_h$ 送两个单点取值滤子到这两个不同的滤子，故为双射；在 $M$ 的谱里两点不可比，在 $L$ 的谱里却可比，因此不反映序。$h$ 漏掉 $\{u\}$，不满射。

</div>

## 第十一章

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

**练习 11.1 题解。** 有限偏序集的任一有向子集 $A$ 也是有限的。枚举其元素，用有向性把前两项换成 $A$ 内一个共同上界，再把这个上界和下一项同时盖住，直至得到 $A$ 的最大元。它就是 $\bigvee A$，因此偏序集是 dcpo。若 $x\le \bigvee A$，这一个最大元已盖住 $x$，故每个 $x$ 都紧。对每个 $x$，其下方的紧元就是 $\downarrow x$，有最大元 $x$，满足代数性。若一个上集 $U$ 含 $\bigvee A$，这个确界本就在 $A$ 内，故 $A$ 命中 $U$，每个上集都开。

若有 $x<y$，任何含 $x$ 的上集都含 $y$，二者无法用不交开邻域分开。若没有不相等的可比点，每个子集都是上集，所以拓扑离散且 Hausdorff。这也包含空偏序集的情形。

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

**练习 11.2 题解。** 任一非空上集 $U$ 取 $s=\inf U$。没有 $x<s$ 在 $U$ 中；每个 $x>s$ 则必在 $U$ 中，因为有一项 $u\in U$ 满足 $u<x$。如果 $s\in U$ 且 $s>0$，递增列 $s(1-1/n)$ 的上确界在 $U$，却没有任何项在 $U$，不能开。如果 $s=0$ 且 $s\in U$，便有 $U=[0,1]$，是开集。对 $U=(s,1]$，一旦 $\sup A>s$ 就必有 $a\in A$ 满足 $a>s$，否则 $s$ 已是上界。因此所有 Scott 开集就是 $[0,1]$ 和 $(s,1]$（$0\le s\le1$，$s=1$ 给空集）。

二点链唯一非平凡的开集是 $\{1\}$。严格不等号的指标函数把它拉回 $(t,1]$，所以连续；$t=1$ 时这就是常零函数。非严格不等号的指标函数把它拉回 $[t,1]$，因 $t>0$ 不开，所以不连续；特别是 $t=1$ 时，$\{1\}$ 在定义域中并不开。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

**练习 11.3 题解。** 若一个子集含 $1$ 或同时含两条链各一项，则它的并为 $1$，因为后一情形的唯一共同上界就是 $1$。若其非零元素只来自一条链且不含 $1$，标号有上界时非空标号集有最大项，此项就是并；若标号无界，则任何有限标号都不能盖住它，而另一条链无可比上界，并仍为 $1$。仅有 $0$ 或空集时并为 $0$。因此任意子集都能取并，任意子集也能取交：取其所有下界的并，这个并仍被子集每项控制，并且支配所有下界。故它是完备格。

$0\ll1$，因为任意有向集非空。对 $a_i$ 使用整条 $b$ 链作测试；其确界为 $1$，但没有一项盖住 $a_i$，故 $a_i\not\ll1$。换两条链得到 $b_j\not\ll1$。$1$ 也不远小于自身，因为 $a$ 链上确界为 $1$，却不含 $1$。所以 $B_1=\{0\}$、$\bigvee B_1=0\ne1$，不是连续格。

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

**练习 11.4 题解。** 有向集 $H\subseteq D\times E$ 的两个坐标投影 $H_D,H_E$ 都有向，因为给定两项的坐标可从 $H$ 中取对应的原像，再在 $H$ 中找共同上界。于是 $(\bigvee H_D,\bigvee H_E)$ 盖住 $H$；任何共同上界都在各坐标盖住投影，故该点是 $\bigvee H$。

若 $(a,b)\ll(x,y)$，给定 $D$ 中满足 $x\le\bigvee A$ 的有向集，用 $A\times\{y\}$ 测试，得到某个 $u\in A$ 满足 $a\le u$，故 $a\ll x$。用 $\{x\}\times A'$ 测试得 $b\ll y$。反过来，若两个坐标各自远小于，且 $(x,y)\le\bigvee H$，由投影各找 $H$ 的一项使第一坐标盖住 $a$、另一项使第二坐标盖住 $b$。$H$ 中这两项的共同上界盖住 $(a,b)$，得所需关系。

因子连续时，乘积中 $(x,y)$ 的全部逼近元正是 $B_x\times B_y$，它非空且有向，确界按坐标算为 $(x,y)$。乘积连续，按定理 11.7，其开基 $U_{(a,b)}$ 由刚证的公式恰等于 $U_a\times U_b$，这也是因子拓扑的乘积开基。若某因子为空，乘积为空，关于点的条件无实例，两种拓扑都只有空集。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

**练习 11.5 题解。** 给出 Scott 连续的 $f$，限制到有限集得到保序的 $\phi$。每个 $A$ 都是它的全体有限子集的有向并（它们含空集，二元并仍有限），由定理 11.8 得到题中公式，因而 $\phi$ 唯一决定 $f$。反向由任一保序 $\phi$ 按公式定义 $f$，明显保序。对有限 $F$，公式中有 $\phi(F)$，其余项又都包含在 $\phi(F)$ 内，故确实延拓 $\phi$。

若 $\mathcal A$ 是有向集合族，记 $A=\bigcup\mathcal A$。对每个有限 $F\subseteq A$，逐点找 $\mathcal A$ 的成员容纳，并用有向性取一个成员 $B$ 使 $F\subseteq B$；若 $F=\varnothing$，任取一个成员即可。于是 $\phi(F)\subseteq f(B)$，得到 $f(A)\subseteq\bigcup_{B\in\mathcal A}f(B)$。反向由保序立刻得到。按定理 11.8，$f$ 连续。

不要求 $\phi(\varnothing)=\varnothing$，因为这里只保存非空有向族的上确界；例如 $T$ 非空时可取恒为 $T$ 的连续映射。再取 $S=\{a,b\}$、$T=\{*\}$，定义 $f(A)=\{*\}$ 当且仅当 $\{a,b\}\subseteq A$，否则为 $\varnothing$。它由保序的有限观察规则给出，因而 Scott 连续。但 $f(\{a\})\cup f(\{b\})=\varnothing\ne f(\{a,b\})$，不是二元并同态。这里的两个单元素集合本来也不构成有向族。

</div>


## 第十二章

<div data-mb-solution="ch12-ex01-answer" data-mb-for="ch12-ex01">

**练习 12.1 题解。** $U=\{o,p\}$、$V=\{o,q\}$。对 $U\Rightarrow V$，$o,q$ 的所有下方元素与 $U$ 相交至多得到 $\{o\}$；$p,t$ 的下方都含 $p$，而 $p$ 在 $U$ 却不在 $V$，故不合格。这样得到 $U\Rightarrow V=V$。交换 $p,q$ 得 $V\Rightarrow U=U$。任一点的下方都含 $o$，且 $o\in U$，所以没有点可以进入 $U\Rightarrow\varnothing$，即 $\neg U=\varnothing$；接着 $\neg\neg U=P$，因为与空集的交恒空。最后 $U\vee V=\{o,p,q\}$，还不是顶元 $P$。

若直接取集合补，$P\setminus U=\{q,t\}$，它不是下闭集：包含 $t$ 就不能漏掉 $o,p$。逐点的集合判断对 $t$ 给出“本人不在 $U$”，而下闭集中的蕴含还要查它下面的点，结果不同。

</div>

<div data-mb-solution="ch12-ex02-answer" data-mb-for="ch12-ex02">

**练习 12.2 题解。** 在 $M_3$ 中，能与 $a$ 相交为零的是 $0,b,c$。其中 $b,c$ 不可比，唯一同时盖住它们的元素是 $1$，而 $a\wedge1=a$。所以没有合格最大元，$a\Rightarrow0$ 不存在。就分配律而言，$b\vee c=1$，故 $a\wedge(b\vee c)=a$，而 $(a\wedge b)\vee(a\wedge c)=0$。

在任意完备链中，$x\wedge a=\min(x,a)$。若 $a\le b$，每个 $x$ 都合格，最大为 $1$。若 $a>b$，当 $x\le b$ 时最小值至多为 $b$；当 $x>b$ 时，$x,a$ 都大于 $b$，它们的最小值仍大于 $b$。故合格元恰是所有不超过 $b$ 的元素，最大为 $b$。根据命题 12.2，这也验证了每条完备链都是框架。

</div>

<div data-mb-solution="ch12-ex03-answer" data-mb-for="ch12-ex03">

**练习 12.3 题解。** 由 (12.5)，$(0,2)\Rightarrow(1,3)=\mathbb R\setminus\overline{(0,1]}=(-\infty,0)\cup(1,+\infty)$。取右侧为 $\varnothing$ 得 $\neg(0,2)=(-\infty,0)\cup(2,+\infty)$。记 $W=(0,1)\cup(1,2)$，则 $\overline W=[0,2]$，所以 $\neg W$ 也是 $(-\infty,0)\cup(2,+\infty)$。它的闭包是 $(-\infty,0]\cup[2,+\infty)$，再取补得 $\neg\neg W=(0,2)$，中间缺少的点 $1$ 被补进来。

集合交 $\bigcap_{n\ge1}(-1/n,1/n)=\{0\}$：非零点 $x$ 取充分大的 $n$ 使 $1/n\le|x|$ 即被排除，而 $0$ 在每个开区间里。只在开集里取下界时，$\{0\}$ 的内部是空集，故开集格的下确界是 $\varnothing$。

</div>

<div data-mb-solution="ch12-ex04-answer" data-mb-for="ch12-ex04">

**练习 12.4 题解。** 令 $x=(a\Rightarrow b)\wedge(b\Rightarrow c)$。由 $x\le a\Rightarrow b$ 得 $x\wedge a\le b$；又因为 $x\wedge a\le x\le b\Rightarrow c$，所以
$$
x\wedge a\le b\wedge(b\Rightarrow c)\le c.
$$
再用伴随得 $x\le a\Rightarrow c$。在两元格取 $a=c=0,b=1$，左边为 $1\wedge0=0$，右边为 $1$，严格不等。

在三点偏序上，$U\vee V=A$，所以 $A\Rightarrow(U\vee V)=A\Rightarrow A=P$。算 $A\Rightarrow U$ 时，$p$ 的下方与 $A$ 相交仅得 $p$，而 $q,t$ 的下方均含不合格点 $q$，故结果为 $U$。交换得到 $A\Rightarrow V=V$。两者的并为 $A$，不含顶点 $t$，比左边小。这说明第一式 (12.3) 中的交不能换成并。

</div>

<div data-mb-solution="ch12-ex05-answer" data-mb-for="ch12-ex05">

**练习 12.5 题解。** 框架同态保序，因为 $u\le v$ 时 $u\vee v=v$，取像给 $h(u)\vee h(v)=h(v)$。把 $(a\Rightarrow b)\wedge a\le b$ 用 $h$ 保序、保交搬到 $M$，得到 $h(a\Rightarrow b)\wedge h(a)\le h(b)$。由 $M$ 中的伴随，$h(a\Rightarrow b)\le h(a)\Rightarrow h(b)$。

从单点空间取连续映射 $f:\{*\}\to\mathbb R$，规定 $f(*)=0$。令 $U=\mathbb R\setminus\{0\}$、$V=\varnothing$。$U$ 稠密，所以 $U\Rightarrow V=\neg U=\varnothing$，其逆像为空；但 $f^{-1}(U)=f^{-1}(V)=\varnothing$，故 $f^{-1}(U)\Rightarrow f^{-1}(V)=\{*\}$。这给出严格不等。

若 $f$ 还开，对任意 $C\subseteq Y$，$f^{-1}(\operatorname{int}C)$ 是包含在 $f^{-1}(C)$ 中的开集，因而包含于 $\operatorname{int}(f^{-1}(C))$。反过来，若 $x$ 有开邻域 $N\subseteq f^{-1}(C)$，则 $f(N)$ 是含 $f(x)$ 的开集且包含于 $C$，故 $f(x)\in\operatorname{int}C$。所以逆像与取内部交换。又逆像保持集合补和并，把这两点用到 (12.5) 的集合 $(Y\setminus U)\cup V$，就得相等。

</div>

<div data-mb-solution="ch12-ex06-answer" data-mb-for="ch12-ex06">

**练习 12.6 题解。** 若 $a<b$ 且 $b\le\bigvee S$，则 $S$ 不能全由严格小于 $a$ 的点组成，因为那样 $a$ 就是一个上界，给出 $\bigvee S\le a<b$。故有 $s\in S$ 满足 $a\le s$，得到 $a\triangleleft b$。若 $a>b$，$\{b\}$ 立即排除。若 $a=b>0$，取 $S=[0,b)$，其上确界是 $b$，其中没有任何点盖住 $b$。在 $a=b=0$ 时取空集也排除。因此恰在 $a<b$ 时有 $a\triangleleft b$。对 $b>0$，完全低于它的点的并是 $b$，在 $b=0$ 时为 $0$ 的空并。定理 12.7 给出完全分配。

在有限链上，任何 $b>0$ 都有直接前驱 $p<b$。若 $S$ 中没有一个元素至少为 $b$，它的所有元素都不超过 $p$，故 $\bigvee S\le p<b$。所以这时 $b\triangleleft b$。底元仍因空覆盖而不满足此关系。

</div>

<div data-mb-solution="ch12-ex07-answer" data-mb-for="ch12-ex07">

**练习 12.7 题解。** 固定 $n$，每个 $x\in\mathbb R$ 距离某个格点 $k2^{-n}$ 至多 $2^{-n-1}$，因此落入对应的开区间。每行的并都是 $\mathbb R$，左边为 $\mathbb R$。任取一个逐行选择 $f$，所选区间的长度依次是 $2^{1-n}$。若两个不同的点同时落在所有区间，它们的距离就小于所有这些长度，矛盾。故集合交最多有一个点，其内部必为空。开集格的任意交正取这个内部，所以对每个 $f$ 都有 $\bigwedge_n f(n)=\varnothing$，右边的并就是 $\varnothing$。

</div>

<div data-mb-solution="ch12-ex08-answer" data-mb-for="ch12-ex08">

**练习 12.8 题解。** 设 $0<a\triangleleft b$。用单元素覆盖得 $a\le b$。若 $0<c<a$，则 $(b\wedge c)\vee(b\wedge\neg c)=b$，而 $b\wedge c$ 不能盖住 $a$，$b\wedge\neg c$ 也不能盖住含有 $c$ 的 $a$。所以 $a$ 必是原子。

反过来，设 $a$ 是不超过 $b$ 的原子。完备 Boolean 代数满足框架律，因为 $x\wedge a\le y$ 当且仅当 $x\le\neg a\vee y$，可用命题 12.2。对 $b\le\bigvee S$，有 $a=a\wedge\bigvee S=\bigvee_{s\in S}(a\wedge s)$。由于 $a$ 非零，其中至少有一项非零，而原子下方的非零元只能是 $a$，故有 $a\le s$，得到 $a\triangleleft b$。

由定理 12.7，完全分配性恰要求每个 $b$ 是其下方原子的并，底元是空并。这使每个非零的 $b$ 下方都有一个原子。反过来，若每个非零元下方都有原子，记 $b$ 下方全部原子的并为 $c$。若 $c<b$，则 $b\wedge\neg c$ 非零，其下的原子在 $b$ 下却不在 $c$ 下，矛盾。因此 $c=b$。

[第十三章](13_frame_nuclei_and_regular_opens.md)的 $\operatorname{RO}(\mathbb R)$ 是完备 Boolean 代数。任何非空正则开集都含有一个严格更小的非空开区间，而该区间自身是正则开集。故它没有原子，且顶元非零，所以不完全分配。

</div>

## 第十三章

<div data-mb-solution="ch13-ex01-answer" data-mb-for="ch13-ex01">

**练习 13.1 题解。** 链上取并就是取较大者。练习 12.2 已给出蕴含公式，特别地 $x>0$ 时 $\neg x=0$，而 $\neg0=1$。于是三种规则的表为
$$
\begin{array}{c|cccc|c}
x&0&a&b&1&\text{不动点框架的底}\\\hline
b\vee x&b&b&b&1&b\\
b\Rightarrow x&0&a&1&1&0\\
\neg\neg x&0&1&1&1&0 .
\end{array}
$$
不动点依次是 $\{b,1\}$、$\{0,a,1\}$、$\{0,1\}$。第一种把 $\{0,a,b\}$ 识别为 $b$；第二种把 $\{b,1\}$ 识别为 $1$；第三种把所有非零元素 $\{a,b,1\}$ 识别为 $1$。各行未提到的元素仍与别的等值类区分开。

</div>

<div data-mb-solution="ch13-ex02-answer" data-mb-for="ch13-ex02">

**练习 13.2 题解。** 若 $m$ 极小，则 $\downarrow m=\{m\}$，故 $m\in\neg U$ 当且仅当 $m\notin U$。若 $M_p$ 含有一个 $m\notin U$，则 $m\in\downarrow p\cap\neg U$，由 (12.4) 得 $p\notin\neg\neg U$。反过来若 $p\notin\neg\neg U$，则有 $y\le p$ 且 $y\in\neg U$。在有限非空的 $\downarrow y$ 中可取极小元 $m$；它也是 $P$ 的极小元，因为任何更小的点仍在 $\downarrow y$。$\neg U$ 下闭，故 $m\in\neg U$，所以 $m\notin U$，而 $m\in M_p$。这证明了所求公式。

对 $D\subseteq\operatorname{Min}(P)$，令 $W_D=\{p:M_p\subseteq D\}$。从 $y\le p$ 得 $M_y\subseteq M_p$，故 $W_D$ 下闭；又 $M_m=\{m\}$ 对每个极小元成立，故 $W_D\cap\operatorname{Min}(P)=D$。由刚证的公式，$\neg\neg W_D=W_D$。任一不动点 $U$ 满足 $U=W_{\,U\cap\operatorname{Min}(P)}$。这两个互逆的对应都保序，故是框架同构。同样的公式在 $P=\varnothing$ 时给出两个一元框架之间的同构。

</div>

<div data-mb-solution="ch13-ex03-answer" data-mb-for="ch13-ex03">

**练习 13.3 题解。** 对一族核 $(j_\lambda)$，写 $k(a)=\bigwedge_\lambda j_\lambda(a)$。单调与扩张从逐项不等式得到。对每个 $\lambda$，
$$
k(k(a))\le j_\lambda(k(a))
\le j_\lambda(j_\lambda(a))=j_\lambda(a).
$$
故 $k(k(a))\le k(a)$，反向来自扩张，得幂等。保持二元交是因为 $k(a\wedge b)=\bigwedge_\lambda(j_\lambda(a)\wedge j_\lambda(b))$，而右侧与 $k(a)\wedge k(b)$ 同为两批元素合在一起的最大下界。空族给常值 $1$，它同样是核。因此逐点下确界确实留在核之中。

对三元链，按 $0,c,1$ 排值，令 $p(x)=c\vee x$、$q(x)=c\Rightarrow x$，则 $p=(c,c,1)$、$q=(0,1,1)$。因此 $p\circ q=(c,1,1)$，$q\circ p=(1,1,1)$。前者在 $0$ 处先给 $c$，再用一次给 $1$，不幂等；后者是常值 $1$ 的核。即使两规则分别稳定，交替一次也不保证稳定。

</div>

<div data-mb-solution="ch13-ex04-answer" data-mb-for="ch13-ex04">

**练习 13.4 题解。** 写 $q(U)=U\cap Y$。按子空间拓扑定义，$q$ 取值于 $\Omega(Y)$，而每个相对开集都有这样的原像，故满射。交上 $Y$ 保持集合并和有限交；源与目标的空交分别为 $X,Y$，且 $X\cap Y=Y$，所以确为框架同态。

给定 $W\in\Omega(Y)$，$U\cap Y\subseteq W$ 等价于 $U\subseteq(X\setminus Y)\cup W$。右边的最大开集是 $r(W)=\operatorname{int}_X((X\setminus Y)\cup W)$，这正是右伴随。因而
$$
r(q(U))=\operatorname{int}_X((X\setminus Y)\cup (U\cap Y))
=\operatorname{int}_X((X\setminus Y)\cup U).
$$
若 $Y$ 开，由 (12.5) 这是 $Y\Rightarrow U$。若 $Y$ 闭，$X\setminus Y$ 与 $U$ 都开，二者的并不必再取内部，直接是 $(X\setminus Y)\cup U$。两条公式在 $Y=\varnothing$ 或 $Y=X$ 时也成立。

</div>

<div data-mb-solution="ch13-ex05-answer" data-mb-for="ch13-ex05">

**练习 13.5 题解。** 两个区间的闭包分别为 $[-2,0]$、$[0,2]$，取内部返回原区间，故都正则。它们的交为空，已经是正则开集；原来的并漏掉 $0$，其闭包是 $[-2,2]$，故在正则开集框架中 $U\vee V=(-2,2)$。$U$ 的补是在开集格取伪补，得到 $(-\infty,-2)\cup(0,+\infty)$。它与 $U$ 的集合并为 $\mathbb R\setminus\{-2,0\}$，先闭包再取内部得到 $\mathbb R$，这才是正则框架的并，也就是顶元。

每个 $(-1/n,1/n)$ 正则。按 (13.1)，下确界在原开集格求，是这些区间集合交 $\{0\}$ 的内部，即 $\varnothing$。取交时没有另加一次 $U\mapsto\operatorname{int}\overline U$；但原开集格里的无穷交本身就不是简单的集合交。对于并，原开集格直接取并集，但进到正则框架就要再做补全。

</div>

## 第十四章

<div data-mb-solution="ch14-ex01-answer" data-mb-for="ch14-ex01">

**练习 14.1 解答。** 有限偏序中的非空有向子集含有它的最大元，故保序函数自动保持有向上确界。三点链到二点链的保序值列为 $(0,0,0),(0,0,1),(0,1,1),(1,1,1)$，按逐点序正好照此排成一条链。所有输入点和输出点都紧，后三个分别是 $s_{1,1},s_{a,1},s_{0,1}$，第一个是常底空并；由定理 14.3，四个都紧。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

**练习 14.2 解答。** $f_n=s_{\{n\},1}$，有限集合 $\{n\}$ 紧，所以连续。逐点交在且仅在 $A=\mathbb N$ 时为一；用所有有限子集作为有向族，其并为 $\mathbb N$，而每项的交值为零，故不连续。任何连续共同下界在每个有限集上都不超过逐点交，因而为零。由连续性，它在 $\mathbb N$ 处也为零，且保序使它处处为零。所以函数格的下确界是常零函数。

</div>

<div data-mb-solution="ch14-ex03-answer" data-mb-for="ch14-ex03">

**练习 14.3 解答。** $f=s_{\{2\},1}\vee s_{\{1,3\},1}$，是两个紧阶梯的并，故本身紧。再取 $g_k=\bigvee_{n\le k}s_{\{n\},1}$，它们组成递增链，其逐点并是 $g$。由命题 14.1，$g$ 连续。但任意 $k$ 都有单点 $\{k+1\}$ 上 $g=1,g_k=0$，因此 $g$ 不在任何一项下方。这条有向链见证它不是紧元。

</div>

<div data-mb-solution="ch14-ex04-answer" data-mb-for="ch14-ex04">

**练习 14.4 解答。** 取 $x_n=a(1-1/n)$（$n\ge1$），递增且上确界为 $a$，各 $s(x_n)=0$ 而 $s(a)=1$，故不连续。若改作 $h(x)=\mathbf1_{\{a<x\}}$，它保序。对有向族若 $\sup A>a$，不可能每项都 $\le a$，故某项的 $h$ 为一；若 $\sup A\le a$ 则各项均为零。两种情况下都保持上确界，包含 $a=1$ 时恒零的情形。

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

**练习 14.5 解答。** 在三元乘积上看 $(g,f,x)\mapsto g(f(x))$。先对 $(f,x)$ 求值，再把结果和 $g$ 组成一对求值。两处求值均由定理 14.2 连续；保序投影和配对也按坐标保持有向上确界，故整个三元映射连续。把 $(g,f)$ 视为一个参数，用定理 14.2 柯里化便得 $(g,f)\mapsto g\circ f$ 的连续性。

</div>

## 第十五章

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

**练习 15.1 解答。** $x_0\le x_1=f(x_0)$，由保序归纳得到迭代链有向，所以上确界 $u$ 存在。连续性给 $f(u)=\bigvee_{n\ge0}x_{n+1}=u$，去掉首项不改上确界。如果不动点 $y\ge x_0$，逐步应用 $f$ 得 $x_n\le y$ 对所有 $n$ 成立，故 $u\le y$。这个证明只用 $x_0\le f(x_0)$ 保证起步向上，不使用全局底元。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**练习 15.2 解答。** $X_0=\varnothing$，归纳得 $X_n=\{0,\ldots,n-1\}$ 对 $n\ge1$ 成立。每步只添一个整数，而有限步从无全部 $\mathbb N$ 作为前提，所以不添 $\star$。有向链的并是 $\mathbb N$，此时触发无限前提，下一次得到 $U$。因此 $T_B(\bigcup_n X_n)=U$，而 $\bigcup_nT_B(X_n)=\mathbb N$，两者不同。有限前提情形的一项命中论证不能用于整组 $\mathbb N$。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

**练习 15.3 解答。** $H$ 逐坐标非减。设有向族的坐标上确界为 $p_*,x_*$。对每个 $\delta>0$，分别取一项的第一坐标大于 $p_*-\delta$、一项的第二坐标大于 $x_*-\delta$，再用有向性找到同一个项同时满足两条。因此 $H$ 值的上确界不低于 $(p_*+x_*)/2-\delta$；反向上界来自保序。令 $\delta$ 任意小，得到连续性。从零开始 $x_0=0$，归纳得 $x_n=p(1-2^{-n})$。上确界为 $p$，它确实满足固定点方程 $x=(p+x)/2$。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

**练习 15.4 解答。** 每个 $\operatorname{Cl}(B)$ 都在总闭包内，因为总闭包含 $B$ 且对规则封闭。反向取总闭包中的元素，按有限推导树表述，它只用了有限多个属于 $\bigcup\mathcal B$ 的种子。因 $\mathcal B$ 有向，这些种子集中在某个 $B\in\mathcal B$ 中，同一推导树即给出该元素属于 $\operatorname{Cl}(B)$。若未用种子，任选一个 $B$ 即可。为反例，取唯一规则 $\{p,q\}\Rightarrow r$，两种种子分别为 $\{p\},\{q\}$。各自的闭包都不含 $r$；联合的闭包含 $r$，故对非有向族此式不成立。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

**练习 15.5 解答。** 定理 15.2 给 $\eta$ Scott 连续，故 $x\mapsto f(x,\eta(x))$ 连续，可以应用定理 15.1。按定义，第一个坐标满足 $f(x_*,\eta(x_*))=x_*$，第二个坐标满足 $g(x_*,\eta(x_*))=\eta(x_*)$，所以所得对是固定点。若 $(a,b)$ 满足 $f(a,b)\le a$、$g(a,b)\le b$，则 $\eta(a)\le b$。于是 $f(a,\eta(a))\le f(a,b)\le a$，得 $x_*\le a$；又由 $\eta$ 保序，$\eta(x_*)\le\eta(a)\le b$。特别地，所得对不超过任意固定点，故为最小。

</div>

## 第十六章

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

**练习 16.1 解答。** 反链上每个主下集是一个单点。任意非空的同一单点的交仍是该单点，不同单点的交为空，空交为 $P$，故当 $n\ge2$ 时共有 $n+2$ 个切割。若 $n=3$，记三个单点切割为 $x,y,z$。有 $y\vee z=P$，但 $x\wedge y=x\wedge z=\varnothing$，故 $x\wedge(y\vee z)=x$ 而 $(x\wedge y)\vee(x\wedge z)=\varnothing$，分配律失败。$n=1$ 时唯一主下集正好等于 $P$，又没有两个不同单点可取交，所以只有一个切割（空集不闭）。$n=0$ 时空交就是 $\varnothing=P$，也只有一个切割。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

**练习 16.2 解答。** 新主下集 $\downarrow t$ 已等于全体 $P$；与其相交不改变其他集合。因此切割的完整清单是
$$
\varnothing,\ \{a\},\ \{b\},\ \{a,b\},\ \{a,b,u\},\ \{a,b,v\},\ \{a,b,u,v,t\}.
$$
$a,b$ 的主下集的并 $\{a,b\}$ 本来就是 $\downarrow u\cap\downarrow v$，已闭，所以 $j(a)\vee j(b)=\{a,b\}=j(u)\wedge j(v)$。$u,v$ 在原偏序的上确界为 $t$，所以 $j(u)\vee j(v)=\downarrow t=P$。也可直接看闭包：$\{a,b,u,v\}$ 的上界只有 $t$，往回取其所有下界就添入 $t$。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

**练习 16.3 解答。** $I$ 非空且下闭，任意两点中较大的还在 $I$，所以 $I$ 有向，是第五章的理想。$I^u=\{q:q\ge0\}$：若 $q<0$，在 $q$ 和 $0$ 之间还有一个有理数，反驳它是上界。往回取下界就是 $\downarrow0$，故 $c(I)=\downarrow0\ne I$。$\{\downarrow q:q<0\}$ 是理想偏序中的非空有向族，其上确界由第五章的有向并公式计算，为 $I$。在 $\operatorname{DM}(\mathbb Q)$ 中同一族的并必须再取闭包，结果为 $\downarrow0$。差别在于前者保留严格切割的理想，后者按上下界识别到旧有上确界 $0$。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

**练习 16.4 解答。** 二元反链既无最小、最大元，整个二元集也无共同上界或下界。因此它已有的上、下确界仅是单点集本身；$i$ 自动保持。由练习 16.1，$\operatorname{DM}(P)$ 的最大元 $P$ 是 $j(a)\vee j(b)$。若 $F$ 保持二元并，则 $F(P)=i(a)\cup i(b)=\{1,2\}$；若它还保持空交，则 $P$ 作为原格最大元必须送到 $L$ 的最大元 $\{1,2,3\}$。两式矛盾，故无所求延拓。这不反驳存在序嵌入：定理 16.4 后的构造送 $P$ 到 $\{1,2\}$，只不保空交。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

**练习 16.5 解答。** 在 $P^{\mathrm{op}}$ 中的切割就是原 $P$ 中满足 $B=(B^\ell)^u$ 的集合。若 $A$ 是 $\operatorname{DM}(P)$ 的切割，置 $B=A^u$，则 $B^\ell=A$，所以 $B=(B^\ell)^u$，确实是对偶中的切割。反之任何这样的 $B$ 取 $B^\ell$ 都得到 $P$ 的切割，且两个操作互逆。它们分别对包含反单调，故给出反序同构。$(\downarrow p)^u=\uparrow p$，恰为 $P^{\mathrm{op}}$ 的主下集。反序同构把所有上界换成所有下界、把最小者换成最大者，所以任意上确界在这里变为相应的下确界。

</div>

## 第十七章

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

**练习 17.1 解答。** 对象概念的外延是所属行的属性在表中回读的结果，分别为
$$
\gamma(a):\{a\},\quad
\gamma(b):\{b\},\quad
\gamma(c):\{a,c\}.
$$
属性概念则直接读列：$\eta(u):\{a,c\}$、$\eta(v):\{a,b\}$、$\eta(w):\{b\}$。$\gamma(a),\gamma(b)$ 的外延相交为空，得到最小概念，其内涵是 $\{u,v,w\}$。它们外延的并 $\{a,b\}$ 的共同属性为 $v$，回读后仍为 $\{a,b\}$，故并概念是 $\eta(v)$。$\gamma(b),\gamma(c)$ 的外延并为 $\{a,b,c\}$，共同属性为空，又回读到全部对象，所以格并是最顶概念。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

**练习 17.2 解答。** 因 $R_d=\{v\}=\{u,v\}\cap\{v,w\}=R_a\cap R_b$，按删行规则，$d$ 的对象概念是 $a,b$ 对象概念的并。因此去掉这个冗余生成元仍由剩下的行、原列表示同一个格。若从原表删去 $c$，只剩行 $a,b$，可能的内涵是从空集、单行、两行取到的 $\{u,v,w\},\{u,v\},\{v,w\},\{v\}$，恰有四个；原表有六个。因此删去 $c$ 使格的基数改变，必非同构。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

**练习 17.3 解答。** 链中的每个非最小元都并不可约，因为二元并就是较大者；对偶地每个非最大元都交不可约。故行依次为 $a,b,1$，列依次为 $0,a,b$，表按 $p\le q$ 填为
$$
\begin{array}{c|ccc}
 &0&a&b\\\hline
a&0&1&1\\
b&0&0&1\\
1&0&0&0
\end{array}
$$
外延是行中位于该链元素下方的所有标签，故从小到大为 $\varnothing,\{a\},\{a,b\},\{a,b,1\}$。最空的外延对应 $0$，其上方属性是全部三列；最大外延对应 $1$，其共同属性为空。两个空条件不是表中另造的行或列，而来自格的两个端点。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

**练习 17.4 解答。** 给 $A\subseteq X$，其共同属性是 $\{F\in\mathscr F:A\subseteq F\}$。回读这些属性的共同对象得
$$
A^{\triangleright\triangleleft}
=\bigcap_{\substack{F\in\mathscr F\\A\subseteq F}}F .
$$
这族非空，因为 $X\in\mathscr F$，按交封闭性结果在 $\mathscr F$ 内。若 $A$ 本身在 $\mathscr F$，交的每项包含 $A$，且被交项中有 $A$ 自己，所以结果就是 $A$。故不动点恰是 $\mathscr F$ 的所有元素；每个概念由其不动的外延唯一决定，概念的序是外延包含，遂得同构。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

**练习 17.5 解答。** 对对象族 $A$，共同属性就是 $A$ 的所有上界 $A^u$；对属性族 $B$，共同对象就是 $B^\ell$，所以概念外延恰满足 $A=(A^u)^\ell$，为 MacNeille 切割，排序也是包含。对象 $p$ 的共同属性为 $\uparrow p$，回读为 $\downarrow p$，故 $\gamma(p)=(\downarrow p,\uparrow p)$。属性 $p$ 的共同对象为 $\downarrow p$，再取上界也是 $\uparrow p$，所以 $\eta(p)$ 与 $\gamma(p)$ 相等。转置后，$(A,B)$ 合乎原条件恰当 $(B,A)$ 合乎转置条件；原概念的 $A\subseteq C$ 等价于 $D\subseteq B$，这正是交换两坐标后序反转。因此转置表的概念格是原格的对偶。

</div>

## 第十八章

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

**解答 18.1。** 五元链可看成四元链 $p_1<\cdots<p_4$ 的下闭集格，$c_i$ 对应前 $i$ 项。第一对相差 $p_1$，第二对相差 $p_3$，所以最小同余恰删去 $\{p_1,p_3\}$。其三个类是 $\{c_0,c_1\}$、$\{c_2,c_3\}$、$\{c_4\}$，按这个顺序排成三元链。一般 $n$ 元链有 $n-1$ 条相邻门槛；一个 $k$ 元的商恰保留 $k-1$ 条。所求数目就是 $\binom{n-1}{k-1}$，包括 $k=1$ 的全合并与 $k=n$ 的不合并。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

**解答 18.2。** 全部下闭集为 $\varnothing,\{p\},\{q\},\{p,q\},\{p,q,r\}$：若含 $r$ 就必须同时含 $p,q$。删掉 $q$，每个集合限制到 $\{p,r\}$，得到三个类
$$
\{\varnothing,\{q\}\},\qquad \{\{p\},\{p,q\}\},\qquad
\{\{p,q,r\}\}.
$$
保留的序是 $p<r$，故商是下闭集 $\varnothing\subset\{p\}\subset\{p,r\}$ 所组成的三元链。特别地，不因为原来 $r$ 也依赖 $q$ 就必须把 $r$ 删掉；在诱导序中仍记录它和 $p$ 的关系。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

**解答 18.3。** 由 (18.3) 删点集为 $I\triangle J=\{a,b,c\}$，只保留 $d$，故商是 $\mathcal D(\{d\})$，即二元链。$a,b,c$ 组成一个下闭集，因此 $\varnothing$ 与 $\{a,b,c\}$ 可比较，且二者的差异同样为 $\{a,b,c\}$。这对状态通过 (18.3) 生成完全一样的同余。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

**解答 18.4。** $D_1,D_2$ 各是一段连续区间，故都序凸，对应同余都为主同余。交对应 $D_1\cap D_2=\varnothing$，即恒等同余，可由任一相等的配对生成。并对应 $\{p_1,p_2,p_4,p_5\}$；它缺少处于 $p_2,p_4$ 中间的 $p_3$，不序凸，因此不是主同余。这个并仍是合法同余，并不是“不能合并”，只是不能由单独一对生成。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

**解答 18.5。** 由同余和删点集的双射，选择同余等于从第一条链选择 $r$ 个保留点、第二条选择 $s$ 个保留点，故有 $\binom mr\binom ns$ 种。诱导序仍是不相交的两条链（分别有 $r,s$ 点）；其下闭集须在每条链上独立取一个前缀，因此商同构于 $(r+1)$ 元链与 $(s+1)$ 元链的直积。当 $r=0$ 时，第一条链只允许取空前缀，直积的第一个因子是一元格，不影响第二个因子；$s=0$ 同理，两个都为零时商为一元格。

</div>

[返回第十八章习题](18_finite_distributive_congruences_and_convex_deletion.md#习题)

## 第十九章

<div data-mb-solution="ch19-ex01-answer" data-mb-for="ch19-ex01">

**解答 19.1。** $D_n$ 的补集是前 $n-1$ 个孤立点，每个单点都闭开，所以 $D_n$ 闭开。它们的交为 $\{0\}$，内部为空，因为含 $0$ 的任何相对开邻域都包含充分靠后的 $1/k$。因此开集格中的交是 $\varnothing$，定理 19.2 给出 $\bigwedge_n\theta_{D_n}=\theta_\varnothing$，即恒等同余。$\{0\}$ 不是开集，不可直接作为删点空间；保留全部 $1/k$ 的连续判断也已经确定了在 $0$ 处的值。

</div>

<div data-mb-solution="ch19-ex02-answer" data-mb-for="ch19-ex02">

**解答 19.2。** 对每个奇数 $n$，$\{1/n\}$ 是一个闭开单点，且在平凡序下也是上集。用它与 $\varnothing$ 的配对生成单点删除同余。对这些同余取并，按 (19.2) 恰删除 $D=\{1/n:n\text{ 奇}\}$。$D$ 开却不闭，因为 $0$ 是其极限点但不在 $D$，所以该同余不能有限生成。它若有补，删除集的补必须是开集，但 $X\setminus D$ 不是开集，故没有补。商的判断空间是 $C=\{0\}\cup\{1/(2k):k\ge1\}$，带继承拓扑和平凡序；其闭开集不含 $0$ 时只有有限个点，含 $0$ 时补集有限。

</div>

<div data-mb-solution="ch19-ex03-answer" data-mb-for="ch19-ex03">

**解答 19.3。** $X$ 是紧 Hausdorff 空间。若 $x\nleq y$，即 $x>y$，可选 $y<a<x$ 且 $a\notin X$。$X\cap(a,\infty)$ 为闭开上集，含 $x$ 不含 $y$，所以 $X$ 是 Priestley 空间。删去 $\{1\}$ 的同余由 $(\varnothing,\{1\})$ 生成；删去 $\{1/3\}$ 的同余由 $(\{1,1/2\},\{1,1/2,1/3\})$ 生成；这些集合都是闭开的上集。两同余的并删掉 $\{1,1/3\}$，该集合虽然闭开，但漏掉介于两点之间的 $1/2$，所以不序凸，不是主同余。

</div>

<div data-mb-solution="ch19-ex04-answer" data-mb-for="ch19-ex04">

**解答 19.4。** 两个保留集合都是有限闭集，子空间都是离散的，故其中每个上集都闭开。对 $C$，诱导序是 $0<1$，上集为 $\varnothing,\{1\},\{0,1\}$，故商为三元链。对 $C'$，$1$ 与 $\ast$ 不可比，每个子集都是上集，故商格是四元 Boolean 格；两个不同的单点在其中不可比。相同的点数不保证相同的商格，因为限制还保留了原空间的序。

</div>

<div data-mb-solution="ch19-ex05-answer" data-mb-for="ch19-ex05">

**解答 19.5。** $(U,V)$ 的删除集是 $U\triangle V$；$(U\cap V,U)$ 和 $(U\cap V,V)$ 的删除集分别是 $U\setminus V$ 与 $V\setminus U$。两集不交，并恰为对称差，因此按定理 19.2，后两同余的交对应空删除（恒等同余），并就等于前一个同余。不能对任意主同余作同样推论：在离散拓扑的三点链 $p<q<r$ 中，删去单点 $p$ 与删去单点 $r$ 分别是主同余，但并删去 $\{p,r\}$，缺少中间点 $q$，所以不是主同余。

</div>

[返回第十九章习题](19_priestley_closed_subspaces_and_principal_congruences.md#习题)

## 第二十章

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

**练习 20.1。** 对角项是一；相邻的 $x_i<x_{i+1}$ 只有一条一步链，系数为 $-1$。若 $j>i+1$，在同一个起点下递推，前面的一和负一抵消，更远比 $x_j$ 小的项按归纳全为零，所以 $\mu(x_i,x_j)=0$。反向非可比项按定义为零。累计量 $g(x_i)=\sum_{j\le i}f(x_j)$ 的逆就成为 $f(x_0)=g(x_0)$，$f(x_i)=g(x_i)-g(x_{i-1})$（$i\ge1$），没有更远的总和参与。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

**练习 20.2。** 记三个中间点为 $a,b,c$。从底到各中间点无非平凡中间点，故系数各为 $-1$；底到底为一。递推给 $\mu(\hat0,\hat1)=-(1-3)=2$。从链数看，一步链有一条、两步链有三条，无更长链，故交替和 $-1+3=2$。对以顶为上端的反演，三个相邻的中间点到顶的系数同为 $-1$，故
$$
f(\hat1)=g(\hat1)-g(a)-g(b)-g(c)+2g(\hat0).
$$

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

**练习 20.3。** 对目标集 $T$ 的子集 $S$，令 $f(S)$ 为像恰好为 $S$ 的映射数，$g(S)$ 为像包含于 $S$ 的映射数。则 $g(S)=\sum_{R\subseteq S}f(R)$。由于五个输入的像可各自从 $S$ 选取，$g(S)=|S|^5$。对子集格反演，在 $\lvert T\rvert=3$ 时得到
$$
f(T)=\sum_{S\subseteq T}(-1)^{|T\setminus S|}|S|^5
=3^5-3\cdot2^5+3\cdot1^5=150 .
$$
空集的项是零，因为定义域非空。所求满射正是像为整个 $T$ 的那些映射。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

**练习 20.4。** 网格是两条有限链的积，且两坐标下方累计正是题给矩形和。每坐标的逆系数只有同指标一和上一指标负一。用积公式相乘得
$$
f(i,j)=g(i,j)-g(i-1,j)-g(i,j-1)+g(i-1,j-1).
$$
当 $i=0$ 或 $j=0$，带负下标的累计和按空和零处理，余下就是单边差分；在 $(0,0)$ 没有前三个较小矩形，只剩 $f(0,0)=g(0,0)$。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

**练习 20.5。** 一跳只有 $\hat0<\hat1$。两跳可经过 $a,b,c$ 中任意一个，共三条。三跳恰经过 $a,c$ 或 $b,c$，共两条；由于 $a,b$ 互不可比，不能同时经过它们，故没有更长链。于是 $\mu=-1+3-2=0$。开区间上的单纯复形有三个顶点 $a,b,c$、两条边 $a<c,b<c$，无三角面。普通 Euler 示性数是 $3-2=1$，扣去空面所对应的一，约化 Euler 示性数为零，与严格链交替和相同。

</div>

## 第二十一章

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

**练习 21.1。** 这族集合对交封闭，故交是最大下界。两集合的并若仍在族中，就是最小上界；若并不在族中，只可能是 $\{1,3\}$，这时族内唯一能容纳它的是顶，所以具有最小上界。三个单元素集恰是原子，顶是三者的并。能并成顶的原子子集只有 $\{\{1\},\{3\}\}$ 和所有三个原子的集合，因此式（21.1）给 $1-1=0$。原子生成顶这一事实只保证有贡献项，并不保证交替和非零。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

**练习 21.2。** $x\cup\{1\}=\{1,2,3\}$ 而 $x$ 必含 $\{2,3\}$，除此之外可选加一，所以 $x$ 恰为 $\{2,3\}$ 和 $\{1,2,3\}$。子集格系数分别为 $(-1)^2=1$、$(-1)^3=-1$，之和为零，正是 Weisner 公式在这个格里的两项抵消。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

**练习 21.3。** 在 $q=2,n=3$ 代入式（21.3），$\mu(0,V)=(-1)^3 2^{3}=-8$。一维空间有七个，因为每个非零向量本身就是所在直线的唯一非零代表。二维空间也有七个，因为它是某个非零线性泛函的核，而对 $\mathbb F_2$，不同非零泛函不会有同一个核：相同的核会将两泛函都降为一维商上的非零泛函，而这只有一个。各维子空间的下区间分别由维数零、一、二、三决定，其系数为 $1,-1,2,-8$。因此 $1+7(-1)+7(2)-8=0$，与式（20.2）在非平凡区间上的零和相符。也可先对二维空间直接算 $1+3(-1)+2=0$，由递推得到二维系数二。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

**练习 21.4。** 取一份直和分解 $V=A\oplus W$。若 $X$ 是补空间，其向 $W$ 的投影因 $X\cap A=0$ 而单射，因 $X+A=V$ 而满射。于是 $X$ 正是一个线性映射 $W\to A$ 的图像；反过来每个这样的图像确是补空间。用基表示该映射，矩阵有 $r(n-r)$ 个任取的域元素，数为 $q^{r(n-r)}$。但式（21.2）只要求 $X+A=V$，并不要求交为零。例如 $X=V$ 总有贡献项；更一般地若 $A$ 有非零的真子空间 $A_0$，则 $X=W\oplus A_0$ 是另一份满足并到顶的真子空间，却并非补空间。固定一维 $A$ 的特殊处在于除 $V$ 外，所有这些 $X$ 都不得不与 $A$ 无交。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

**练习 21.5。** 展开 $\prod_{j=0}^2(1-q^j t)$ 得
$$
1-(1+q+q^2)t+(q+q^2+q^3)t^2-q^3t^3 .
$$
各系数分别是零、一、二、三维子空间的 Möbius 贡献总和：一维数 $1+q+q^2$、系数各 $-1$；二维数同样为 $1+q+q^2$、系数各 $q$；唯一顶的系数是 $-q^3$。在 $t=1$，最先的因子 $1-t$ 为零，四个贡献相消。三元素子集格的累计则由 $(1-t)^3=1-3t+3t^2-t^3$ 给出：每一层贡献仍交替，但只依赖该层的二项式计数，而子空间格还要乘各维不同的 $q$ 幂权。

</div>

## 第二十二章

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

任一超滤子在相补元中恰含一个，且若含有限并则至少含其中一项。因为单位元是 $m$ 个单点的并，所以超滤子一定含某个单点，互不相交的两个单点又不能同时含。若含 $\{j\}$，它恰是所有含 $j$ 的集合构成的主超滤子。每个点由相应的 $[\{j\}]$ 单独开出，故 Stone 空间是 $m$ 点离散空间。它的任意开集已经闭，因而极端不连通。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

若超滤子含一个非空有限集，则包含其中某个单点，因而是主超滤子；否则它排除所有有限集并纳入所有余有限集，得到唯一的额外点 $\infty$。基本邻域表明自然数点孤立，$\infty$ 的邻域包含除有限多个之外的自然数，正是一点紧化。

一个开闭上界要含所有偶数点，因此不可能是有限的，只能是某个余有限集。这样的上界还含无穷多个奇数，删去其中任一仍为开闭上界，所以没有最小上界。全部偶数点的闭包是在偶数点上再加 $\infty$，它不包含 $\infty$ 的任何邻域，因为无穷多个奇数仍缺席，故这个闭包不开。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

设 $i:B\to D$ 序稠密。若 $a$ 是 $D$ 的原子，取 $0<i(b)\le a$，原子性强迫 $i(b)=a$，而 $b$ 也是原子，否则它的真非零下界会映入 $a$ 下方。若 $b$ 是 $B$ 原子而 $0<d\le i(b)$，再取 $0<i(c)\le d$。于是 $0<c\le b$，所以 $c=b$，从而 $d=i(b)$；这证明 $i(b)$ 仍是原子。

Cantor 空间每个非空开集都含一个有限前缀所定的开闭柱集，而该柱集可以按下一位二分成两个非空开闭集。任何非空正则开集因而都有两个不交的非零正则开子集，不能是原子。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

取 $B=\{0,1\}$，其恒等嵌入 $D=B$ 显然序稠密而且 $D$ 完备。也可将 $B$ 嵌入 $E=\mathcal P(\{1,2\})$，只把 $0,1$ 分别送到空集、全集；$E$ 同样完备，却在每个单点下面没有非零的源元素。且两个完备代数的元素个数分别为二和四，不同构。故仅有完备性并不决定完备化，序稠密性排除这些从原代数看不见的额外部分。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

$[\{n\}]$ 恰是第 $n$ 个主超滤子，普通并只包含全部主超滤子。所有余有限集有有限交性质，生成一个真滤子，可延拓成超滤子；因为它含所有单点的补，所得超滤子不含任何单点，因而非主。它属于单位元对应的 $[\mathbb N]$，不属于那族开闭集的普通并。这样的剩余点恰是全部自由（非主）超滤子；定义上它们不含有限集且包含所有余有限集。定理中的闭包仍是 $[\mathbb N]$，这不与普通并严格较小矛盾。

</div>

## 第二十三章

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

由 (23.1)，$\pi([U])\subseteq\overline U$。又 $\pi$ 满射，且每个 $U$ 中的点的全纤维都在 $[U]$，故 $U\subseteq\pi([U])$。因为 $[U]$ 紧，$\pi([U])$ 闭，包含 $\overline U$，两边相等。若 $x$ 孤立，$\{x\}$ 是开闭集，在 $\operatorname{RO}(X)$ 中是原子；$[\{x\}]$ 恰含其主超滤子。由 (23.1) 左右两侧相等，$[\{x\}]=\pi^{-1}(\{x\})$，故纤维为单点。

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

$\mathbb N$ 在 $X$ 中稠密，对任意正则开集 $U$，$A=U\cap\mathbb N$ 在 $U$ 中稠密，故 $\overline U=\overline A$，$U=\operatorname{int}\overline A$。反过来，对任意 $A\subseteq\mathbb N$，$A$ 是 $X$ 的开集，$\operatorname{int}\overline A$ 正则，并在每个孤立点的取值仍与 $A$ 相同。因此取交 $\mathbb N$ 与取 $\operatorname{int}\overline A$ 是互逆的序同构，也是布尔同构。各自然数 $n$ 的唯一原像是主超滤子。非主超滤子不是其中任一个，而 $\pi$ 的值只能是自然数或 $\infty$，所以它恰映到 $\infty$。故该纤维为全部非主超滤子。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

取相对拓扑中的 $U=[0,1/2)$ 与 $V=(1/2,1]$。二者都正则开并互为正则补，因此基本开闭集 $[U],[V]$ 不交。又 $1/2$ 在两个闭包中，由第 1 题的像公式，它分别有原像位于 $[U]$ 和 $[V]$。这两个原像因不交而确实不同；无需构造或全分类这个点上的超滤子。

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

令 $U$ 为偶数点组成的开集，它是正则的：闭包加了 $\infty$，但 $\infty$ 不是内点。其基本开闭集的像是偶数点加 $\infty$，并不开，所以 $\pi$ 不是开映射。不可约只说每个非空开集含某条完整纤维，并不保证开集的像仍开。

若有连续截面，其像紧闭且映满 $X$，不可约性会使截面的像等于全部 $G(X)$。这样 $X$ 会与极端不连通的 $G(X)$ 同胚，却与上面偶数开集的闭包不开矛盾。这里的投射对象是 $G(X)$，不是 $X$；要把 $X$ 上的恒等映射提升，恰需要后者投射，不能套用前者的投射性。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

由 $P$ 投射，令 $p:P\to X$ 穿过 $q:Q\to X$ 提升得到 $h$。它的像紧闭且在 $q$ 下仍映满 $X$，故由 $q$ 不可约，$h$ 满射。若某真闭集 $F\subsetneq P$ 能在 $h$ 下映满 $Q$，则 $p(F)=X$，和 $p$ 不可约矛盾；故 $h$ 也不可约。由 $Q$ 投射知它极端不连通，上一引理推出 $h$ 为同胚。

若两个提升 $h_1,h_2$ 在 $y$ 不同，取 $Q$ 中分离 $h_1(y),h_2(y)$ 的不交开集。由连续性有一个非空开的 $W\subseteq P$，其两像分别落在这两个开集内。不可约性给 $x\in X$ 使 $p^{-1}(x)\subseteq W$。每个 $h_i$ 都满射且满足 $qh_i=p$，故都把这整条纤维映满 $q^{-1}(x)$。一个非空纤维不能同时落在两个不交开集内，得到矛盾。故覆盖上的同胚唯一。

</div>

## 第二十四章

[返回章末习题](24_join_semidistributivity_and_canonical_lower_cover_labels.md#习题)

<div data-mb-solution="ch24-ex01-answer" data-mb-for="ch24-ex01">

每个 $p\in I$ 在有限下集 $I$ 内可延伸到某个极大点，故极大点的主下集之并为 $I$。若删 $\downarrow p$，点 $p$ 不在其他极大点的主下集中，所以不可删。对任意用下集并成 $I$ 的表示，每个极大点 $p$ 必在某个成员下集中，该成员既是下集就包含整个 $\downarrow p$。因此这些主下集细化全部表示，给规范并表示。$I=\varnothing$ 时取空族。

</div>

<div data-mb-solution="ch24-ex02-answer" data-mb-for="ch24-ex02">

取 $u=a,v=b,w=c$ 得 $a\vee b=a\vee c=1$，但 $a\vee(b\wedge c)=a$。直接看顶元，若规范表示存在，它既须细化 $\{a,b\}$、$\{a,c\}$，也须细化 $\{b,c\}$。这三个集合的向下闭包的交只剩 $0$，所以其成员都只能为零，不能并成 $1$，矛盾。

</div>

<div data-mb-solution="ch24-ex03-answer" data-mb-for="ch24-ex03">

链中非底元 $x$ 只有一个下覆盖 $q$，要使 $\max(q,z)=x$，只能取 $z=x$，故规范表示为 $\{x\}$。在布尔格，非空集合 $S$ 的下覆盖为 $S\setminus\{i\}$（$i\in S$）；在它上面并到 $S$ 的最小补足是 $\{i\}$，故规范表示就是 $S$ 中各单点。两个格的底元都取空表示。

</div>

<div data-mb-solution="ch24-ex04-answer" data-mb-for="ch24-ex04">

固定 $u$ 时，(24.1) 等价于 $z\mapsto u\vee z$ 的每个非空纤维对交封闭。$u=0,1$ 时分别为单点纤维和全格，性质成立。$u=a$ 时纤维为 $\{0,a\},\{b\},\{c,1\}$；$u=b$ 时为 $\{0,a,b\},\{c,1\}$；$u=c$ 时为 $\{0,c\},\{a,b,1\}$。所列各纤维都是链，必对交封闭。顶元的下覆盖是 $b,c$；与 $b$ 并到顶的最小补足是 $c$，与 $c$ 并到顶的最小补足是 $a$。所以 $\{a,c\}$ 规范；$\{b,c\}$ 虽不可删，却不细化 $\{a,c\}$，因为 $b$ 既不小于等于 $a$，也不小于等于 $c$。

</div>

<div data-mb-solution="ch24-ex05-answer" data-mb-for="ch24-ex05">

直积里并交逐坐标做，(24.1) 逐坐标成立便给积的半分配。设 $A_i$ 是 $x_i$ 的规范表示，候选为 $\{(a,0_2):a\in A_1\}\cup\{(0_1,b):b\in A_2\}$。它显然并到 $(x_1,x_2)$，删一项会使对应坐标的并降低。把任意积中的表示投影到各坐标，得到 $x_i$ 的表示；由 $A_i$ 的细化性，第一类候选的第一坐标被某个原成员第一坐标支配，第二坐标 $0_2$ 则自动小于等于该成员第二坐标，第二类同理。所以候选细化每个表示，确是所求。

</div>

## 第二十五章

[返回章末习题](25_kappa_pairing_and_flag_canonical_join_complex.md#习题)

<div data-mb-solution="ch25-ex01-answer" data-mb-for="ch25-ex01">

并不可约元为单点 $\{i\}$，其唯一下覆盖是空集。与之交为空的最大集合是 $[n]\setminus\{i\}$，故 $\kappa(\{i\})=[n]\setminus\{i\}$。集合 $S$ 的规范并项是其中的单点，所以取各自补集的交得到 $\operatorname{Row}(S)=[n]\setminus S$，空集也送到全集。对覆盖 $S\setminus\{i\}\lessdot S$，标签是 $\{i\}$，而 $S\cap([n]\setminus\{i\})=S\setminus\{i\}$，确是 (25.2)。

</div>

<div data-mb-solution="ch25-ex02-answer" data-mb-for="ch25-ex02">

在五边形中 $a_\ast=c_\ast=0$，$b_\ast=a$。与 $a$ 交零的最大元是 $c$，与 $c$ 交零的最大元是 $b$，与 $b$ 交为 $a$ 的最大元是 $a$，所以 $\kappa(a)=c,\kappa(b)=a,\kappa(c)=b$。格关于反向交换 $0,1$ 和 $a,b$ 而固定 $c$，因此由上一章验证的并半分配性也得交半分配性。对三对顶点，只有 $a\le\kappa(c)=b$ 和 $c\le\kappa(a)=c$ 同时成立，所以唯一的边是 $\{a,c\}$。对有序对 $(b,c)$ 有 $b\le\kappa(c)$，反方向却要求 $c\le\kappa(b)=a$，不成立。

</div>

<div data-mb-solution="ch25-ex03-answer" data-mb-for="ch25-ex03">

$j=\downarrow p$ 的唯一下覆盖为 $\downarrow p\setminus\{p\}$。下集与 $j$ 的交若要恰为该下覆盖，既要含 $p$ 的所有严格前驱，又要不含 $p$。所有不含 $p$ 的下集都避开 $\uparrow p$，其最大者 $P\setminus\uparrow p$ 又确实含全体严格前驱，故是 $\kappa(j)$。两个不同主下集 $\downarrow p,\downarrow q$ 相容，等价于 $q\not\le p$ 且 $p\not\le q$；故规范并复形的面恰是 $P$ 的反链。由于 $I$ 的规范并项对应其极大点，(25.4) 在这里成为 $\operatorname{Row}(I)=P\setminus\uparrow(\operatorname{Max}I)$，其中向上闭包按全体极大点取并。

</div>

<div data-mb-solution="ch25-ex04-answer" data-mb-for="ch25-ex04">

$(j,0_2)$ 的唯一下覆盖为 $(j_\ast,0_2)$。要使它与 $(v_1,v_2)$ 的交等于 $(j_\ast,0_2)$，只需 $j\wedge v_1=j_\ast$，第二坐标任意。所以最大解为 $(\kappa_{L_1}(j),1_2)$，互换两边给 $(0_1,k)$ 的像 $(1_1,\kappa_{L_2}(k))$。这两种并不可约元总相容：$(j,0_2)\le(1_1,\kappa_{L_2}(k))$，且 $(0_1,k)\le(\kappa_{L_1}(j),1_2)$，分别由顶元、底元的性质得到。

</div>

<div data-mb-solution="ch25-ex05-answer" data-mb-for="ch25-ex05">

底元的规范并表示为空，故送到顶元。顶元的规范并项是 $a,c$，由前题 $\kappa(a)=c,\kappa(c)=b$，故送到 $c\wedge b=0$。三个并不可约元各由自身单项表示，所以沿 $a\to c\to b\to a$ 得到另一循环。周期分别为二、三；它取决于配对，而不仅是某条最大链的长度。若错误地用 $\{b,c\}$ 代替顶元的规范并项，会得到 $\kappa(b)\wedge\kappa(c)=a\wedge b=a$，并不是顶元正确的像，说明不可删本身不够。

</div>

## 第二十六章

<div data-mb-solution="ch26-ex01-answer" data-mb-for="ch26-ex01">

**26.1** 逐对比较得 $I(3142)=\{(1,3),(2,3),(2,4)\}$，而 $I(3421)=\{(1,2),(1,3),(1,4),(2,3),(2,4)\}$。先交换相邻的 $1,4$ 得 $3412$，再交换 $1,2$ 得 $3421$。两步都交换上升对，只会增加一对；目标比起点多两对，所以没有更短的链。

</div>

<div data-mb-solution="ch26-ex02-answer" data-mb-for="ch26-ex02">

**26.2** 对三标签 $1<2<3$，已经有 $(1,3)$ 时，余传递性要求添 $(1,2)$ 或 $(2,3)$。分别添一个都已满足两条三标签条件，给 $\{(1,2),(1,3)\}=I(231)$ 及 $\{(1,3),(2,3)\}=I(312)$。同时添两者并不极小。若只取传递闭包，单条边已经传递，不会补出任一条；问题恰在缺少余传递性。

</div>

<div data-mb-solution="ch26-ex03-answer" data-mb-for="ch26-ex03">

**26.3** 三个给定排列的逆序分别为 $I(2134)=\{(1,2)\}$、$I(1324)=\{(2,3)\}$、$I(1243)=\{(3,4)\}$。第一对的并需把递增路径 $1\to2\to3$ 的端点也添上，所以并为 $3214$，比输入逆序集的并集多 $(1,3)$。第二对不能串接，故并为 $2143$，没有超出并集的新增逆序。两对的公共逆序集均空，所以交均为 $1234$。

</div>

<div data-mb-solution="ch26-ex04-answer" data-mb-for="ch26-ex04">

**26.4** 取 $213$、$132$，它们单独限制到 $\{1,3\}$ 时都读成 $13$，重命名后为 $12$，并也仍为 $12$。但二者原来的并为 $321$，限制后读成 $31$，重命名为 $21$。因为构造 $(1,3)$ 的路径需要标签 $2$，而该保留集并不连续，所以不符合推论的假设。

</div>

<div data-mb-solution="ch26-ex05-answer" data-mb-for="ch26-ex05">

**26.5** 没有跨段逆序意味着较早标签段的所有标签都在较晚段的标签之前，故这些字正是各段独立排列再依段拼接。包含关系对每段分别判断，所以区间同构于弱序乘积。其最大元是每一段内完全降序、段之间仍依次拼接；比它小的逆序集只能含段内逆序，由此得到从递增字至该最大元的整个区间。对一段大小 $m$，将最大标签插入任一 $m-1$ 标签的字，增加的逆序数就是它之后的标签数，恰取 $0,1,\ldots,m-1$ 各一次。逐次插入并按段相乘，秩生成多项式为
$$
\prod_{h=1}^s\ \prod_{j=1}^{m_h}(1+q+\cdots+q^{j-1}),
$$
其中 $q$ 只是记秩的形式变量。

</div>

## 第二十七章

<div data-mb-solution="ch27-ex01-answer" data-mb-for="ch27-ex01">

**27.1** 最早达到 $5$ 的节点是 $4$，故根是 $4$，其右孩子为 $5$。左段 $[1,3]$ 最早达到其右端的是 $1$；它没有左孩子，右子树根为 $3$，而 $3$ 有左叶子 $2$。前缀逆序集是 $\{(1,2),(1,3),(4,5)\}$：第一段把 $2,3$ 依次放在 $1$ 之前，第二段把 $5$ 放在 $4$ 之前，且无跨段逆序。这给字 $23154$，由前缀条件必避开 $312$。

</div>

<div data-mb-solution="ch27-ex02-answer" data-mb-for="ch27-ex02">

**27.2** 初始是一条向左的链，父子依次为 $4,3,2,1$。在 $3$ 处右旋抬高其左孩子 $2$，得 $(1,3,3,4)$；此时 $2$ 是 $4$ 的左孩子。在 $4$ 处再抬高 $2$，得 $(1,4,3,4)$，并使 $2$ 成为整树根，它的左孩子仍是 $1$。最后在 $2$ 处抬高 $1$，得 $(4,4,3,4)$。每步只改被抬高节点的行右端，且取父节点原来的右端。

</div>

<div data-mb-solution="ch27-ex03-answer" data-mb-for="ch27-ex03">

**27.3** 交逐项取小，得 $(1,2,3,4)$。并集有三条边 $(1,2),(2,3),(3,4)$，闭包由整条链给出全部递增标签对，所以并是 $(4,4,4,4)$。逐项最大值 $(2,3,4,4)$ 不满足嵌套条件，例如 $2\le r_1=2$ 时却有 $r_2=3>2$，故它甚至不是一个右端向量。

</div>

<div data-mb-solution="ch27-ex04-answer" data-mb-for="ch27-ex04">

**27.4** $I(312)=\{(1,3),(2,3)\}$，$I(231)=\{(1,2),(1,3)\}$，交集只有 $(1,3)$，所以弱序交为 $123$。向上投影时，$312$ 必添 $(1,2)$ 补全第一行，变成 $321$；$231$ 已有前缀，不变。因此两个向上像的交是 $231$，而原交的向上像仍是 $123$，不保交。向下的 $P$ 对 $312$ 删除第一行缺口之后的 $(1,3)$，得到 $I(132)=\{(2,3)\}$；$231$ 不变。两下像无共同逆序，其交是 $123$，正是原交的向下像。

</div>

<div data-mb-solution="ch27-ex05-answer" data-mb-for="ch27-ex05">

**27.5** 设根左、右子树大小为 $l,r$，$l+r=n-1$。字的最后一个标签必须是根，之前的 $n-1$ 个标签由两边各自的合格字交错，任意交错只要保持各自内部顺序都可以。因此纤维大小为 $\binom{n-1}{l}$ 乘两份较小纤维的大小。递归代入，$l!$、$r!$ 约去，得 $(n-1)!/\prod_{i\ne\text{根}} b_i=n!/\prod_i b_i$，其中根的 $b_i=n$，空树取空积 $1$。所给树必须依次以 $2,4$ 收尾，前面 $1,3$ 可任意排序，故纤维为 $\{1324,3124\}$。计数公式同样给 $4!/(4\cdot3)=2$。

</div>

## 第二十八章

<div data-mb-solution="ch28-ex01-answer" data-mb-for="ch28-ex01">

**28.1。** 对链的一条边 $i\lessdot i+1$，与 $w\le i$ 取并或与 $w\ge i+1$ 取交保留原边；另外的平移使它退化成点。故四条边是四个互不可比的单点类，同余总数 $2^4=16$。合并 $1,3$ 恰收缩 $1\lessdot2$、$2\lessdot3$，分支是 $\{0\},\{1,2,3\},\{4\}$。

</div>

<div data-mb-solution="ch28-ex02-answer" data-mb-for="ch28-ex02">

**28.2。** 从 $0\lessdot a$ 分别同 $b,c$ 取并，得到 $b\lessdot1,c\lessdot1$。与 $c$ 取交把 $b\lessdot1$ 送至 $0\lessdot c$；与 $b$ 取交把 $c\lessdot1$ 送至 $0\lessdot b$。最后 $0\lessdot b$ 同 $a$ 取并得到 $a\lessdot1$。原子的对称性给其他两条底边同样的结论；任一顶边与不同原子取交给一条底边，故也能迫使全部。迫使偏序为一个点，同余只有等号、全等两个。

</div>

<div data-mb-solution="ch28-ex03-answer" data-mb-for="ch28-ex03">

**28.3。** 由例 28.3，第一种收缩 $0\lessdot a,a\lessdot b,c\lessdot1$，得到两类 $\{0,a,b\},\{c,1\}$；第二种收缩 $0\lessdot c,a\lessdot b,b\lessdot1$，得到 $\{0,c\},\{a,b,1\}$。交只收缩 $a\lessdot b$，所以仅 $\{a,b\}$ 非平凡。并收缩五条边，等于全等关系。也可直接看前两组分割的交给上述类，而连通闭包确使全体相连。

</div>

<div data-mb-solution="ch28-ex04-answer" data-mb-for="ch28-ex04">

**28.4。** 直积的一条边只变一个坐标：两坐标都严格改变时，先只改变其中一个会插进中间元素；若只变一项，则其因子中必须是覆盖，且这也足够。对第一类边 $(a,k)\lessdot(b,k)$，平移后的区间仍恒定第二坐标，所以不迫使第二类边，在第一坐标上的迫使正来自 $L$。若在固定第二坐标时需要实现 $L$ 中的一次并平移，取翻译元 $(w,0_K)$；一次交平移用 $(w,1_K)$。同一条第一因子边能到达任意第二坐标：先用 $(1_L,0_K)$ 取交把第二坐标降至 $0_K$，再用 $(0_L,k')$ 取并到 $k'$。故同一第一因子边的各副本双向等价，任何因子的迫使路径都能提升，而投影任何直积迫使路径都是因子的迫使路径。第二类完全对偶于交换两因子，得到不交和。

</div>

<div data-mb-solution="ch28-ex05-answer" data-mb-for="ch28-ex05">

**28.5。** 在 $\{x\le b:x\nleq a\}$ 中选极小的 $j$（该集合含 $b$）。所有严格下于 $j$ 的元素都 $\le a$。若 $j=x\vee y$ 且 $x,y<j$，则右边 $\le a$，矛盾，所以 $j$ 并不可约。又 $j\ne0$，有限格中它有唯一的下覆盖 $j_*$，且 $j_*\le a$。由于 $a\lessdot b$ 且 $j\nleq a$，有 $a\vee j=b$；$a\wedge j<j$ 又 $j_*\le a\wedge j$，所以 $a\wedge j=j_*$. 因此把 $j_*\lessdot j$ 同 $a$ 取并得到 $a\lessdot b$，把后者同 $j$ 取交得到 $j_*\lessdot j$。

</div>

## 第二十九章

<div data-mb-solution="ch29-ex01-answer" data-mb-for="ch29-ex01">

**29.1。** 两个端点 $0,3$ 仍分别小于、大于所有区间副本；在区间内 $(1^-,1^+,2^-,2^+)$ 形成四元素钻石，唯一不可比的一对是 $1^+,2^-$. 其并投到 $2$ 且有上层操作数，故为 $2^+$；其交投到 $1$ 且有下层操作数，故为 $1^-$. 原链的并不可约元是 $1,2,3$，加倍后为 $1^-,2^-,3,1^+$. 对偶地交不可约元为 $0,1^+,2^+,2^-$. 也可由图检查：恰是各有一个下覆盖或上覆盖的元素。

</div>

<div data-mb-solution="ch29-ex02-answer" data-mb-for="ch29-ex02">

**29.2。** 在加倍 $\{0\}$ 的格里，两原子 $p,q$ 都是区间外元素，交投影为 $0$，且无下层操作数，所以 $p\wedge q=0^+$. 然而 $\ell(p\wedge_L q)=0^-$，故 $\ell$ 不保交。在加倍 $\{1\}$ 的格里，两原子之并投影为 $1$，且无上层操作数，所以 $p\vee q=1^-$. 而 $h(p\vee_L q)=1^+$，故 $h$ 不保并。

</div>

<div data-mb-solution="ch29-ex03-answer" data-mb-for="ch29-ex03">

**29.3。** 所得格的比较为 $0<p^-<p^+<1$ 与 $0<q<1$，$q$ 和 $p^-,p^+$ 均不可比，所以是五边形 $N_5$. 核的唯一非平凡类是 $\{p^-,p^+\}$. 按 (29.2)，包含核的同余对应原四元素 Boolean 格的同余。后者是两条二元素链的直积，两迫使类互不可比，故包括核本身与全等关系一共四个。

</div>

<div data-mb-solution="ch29-ex04-answer" data-mb-for="ch29-ex04">

**29.4。** 没有区间外元素，比较全部是直积序，所以 $D=L\times C_2$，其中 $C_2$ 为二元素链。习题 28.4 给 $\mathcal P(D)=\mathcal P(L)\sqcup\{\nu\}$，$\nu$ 是任一竖边的类。下闭集格因此为 $\operatorname{Con}L\times C_2$，第二因子记录是否含 $\nu$。核是收缩所有竖边、不收缩横边，所对应的元素为 $(0_{\operatorname{Con}L},1)$。

</div>

<div data-mb-solution="ch29-ex05-answer" data-mb-for="ch29-ex05">

**29.5。** 按一端在加倍集合之外就只看其投影的规则，$x^+<y<z^-$. 但按两层直积的规则，$x^+\nleq z^-$，因为上层不低于下层。因此传递性已经矛盾。若要求上述两处原比较对所有副本仍适用，就必须由传递性补上 $x^+\le z^-$；这又恰好违反直积要求，故不能兼得。

</div>

## 第三十章

### 序复形、删点与下纤维

<div data-mb-solution="ch30-ex01-answer" data-mb-for="ch30-ex01">

**解 30.1。** $c$ 保序且 $S\subseteq c(S)$，再加一次 $\{1\}$ 不改变结果，所以它是扩张型闭包。其像是所有包含 $1$ 的集合，最小元为 $\{1\}$；像的任意链都可以加上这个最小元，故像的序复形是一座锥。逐点比较给出 $|P|$ 与闭包像的同伦等价，故 $|P|$ 可缩。即使原偏序另有可直接发现的极值，这个证明仍明确构造了经过闭包像的缩减。

</div>

<div data-mb-solution="ch30-ex02-answer" data-mb-for="ch30-ex02">

**解 30.2。** 设严格下集合的最大元是 $m$。该集合任何链都可以添上 $m$，所以它的序复形是以 $m$ 为锥顶的锥。链接是该复形与严格上复形的连接；上侧非空时收缩下侧为一点得到锥，上侧为空时链接就是这个下侧原锥。两种都可缩，故删点包含是同伦等价。不需要严格上集合有最小元。

</div>

<div data-mb-solution="ch30-ex03-answer" data-mb-for="ch30-ex03">

**解 30.3。** 设源为互不比较的 $x,y$，目标为 $a<b$，并令 $f(x)=a,f(y)=b$。普通点纤维分别为 $\{x\},\{y\}$，各是一个点；但下集 $\{a\}$ 的原像是一点，下集 $\{a,b\}$ 的原像是两个离散点，不可缩。源的序复形也是两个离散点，目标的序复形是一条线段；连通分支数已不同，所以不可能同伦等价。

</div>

<div data-mb-solution="ch30-ex04-answer" data-mb-for="ch30-ex04">

**解 30.4。** 覆盖关系为 $u<v,\ u<a,\ v<b,\ a<b$。此外 $u<b$ 由传递性得到，$v$ 与 $a$ 不可比，所以这是菱形。删 $a$ 时它的严格下集合为 $\{u\}$；删去 $a$ 之后再删 $b$，此时的严格下集合为链 $\{u<v\}$。二者的序复形都可缩，所以这两次删点各自保持同伦类型，最后剩下原来的链 $P$。

</div>

<div data-mb-solution="ch30-ex05-answer" data-mb-for="ch30-ex05">

**解 30.5。** 由于伴随关系，$f^{-1}(Q_{\le q})=P_{\le g(q)}$，有最大元 $g(q)$，其序复形是锥，所以定理 30.1 已给结论。也可直接由伴随得到 $\mathrm{id}_P\le gf$ 与 $fg\le\mathrm{id}_Q$：分别在不等式 $f(p)\le f(p)$、$g(q)\le g(q)$ 中作转换。逐点可比映射诱导同伦，故 $|g|$ 直接是 $|f|$ 的同伦逆。

</div>

## 第三十一章

### 覆盖神经与 Dowker 关系复形

<div data-mb-solution="ch31-ex01-answer" data-mb-for="ch31-ex01">

**解 31.1。** 每块是一条闭边，独自可缩。相邻两边的公共部分是一个顶点，可缩；相对两边无交，三块也无非空公共部分。因此神经有四个顶点和按原次序的四条边，没有三角面；它是一个四边圈，故同伦等价于圆周。原边界与这个神经在此例恰能对应成同型的抽象圈，不过神经引理通常只给同伦等价。

</div>

<div data-mb-solution="ch31-ex02-answer" data-mb-for="ch31-ex02">

**解 31.2。** 记三角形的两边路径为 $K_1$，剩下一边为 $K_2$。交只含这条剩余边的两个端点，不含边；神经仍有 $\{1,2\}$ 这条边，因为交非空。在面偏序映射中，$\{1,2\}$ 的主下纤维就是这两个端点的非空面偏序，即两个离散点，不能收缩为一点。单块验证只检查了 $\{1\}$ 和 $\{2\}$ 的条件，没有检查二元交；故不能把神经的一条边读作原空间可缩。

</div>

<div data-mb-solution="ch31-ex03-answer" data-mb-for="ch31-ex03">

**解 31.3。** 对象侧极大面为 $\{a,b,c\},\{b,c,d\},\{a,d\}$，任何面须在其中一个里面。属性侧中，$AB$ 有见证 $b,c$，$AC$ 有见证 $a$，$BC$ 有见证 $d$，但没有对象同时属于三列，所以三个二元组恰是极大面。属性侧是三角边界 $S^1$；对象侧由神经引理也同伦等价于 $S^1$。对象侧的两个三角面不能被错当成属性侧已填满三角形，因为三元交为空。

</div>

<div data-mb-solution="ch31-ex04-answer" data-mb-for="ch31-ex04">

**解 31.4。** $b$ 与 $A,B$ 相邻、不与 $C$ 相邻，所以 $\{b\}^\perp=\{A,B\}$，其垂直是 $\{b,c\}$。对象集 $\{b\}$ 未闭合。属性 $\{A,C\}$ 的共同对象只有 $a$，而 $a$ 的属性恰是 $A,C$，故其双垂直仍为 $\{A,C\}$，已经闭合。两次操作分别在两个不同地集上进行，不应把 $A$ 当成对象或把 $b$ 当成属性。

</div>

<div data-mb-solution="ch31-ex05-answer" data-mb-for="ch31-ex05">

**解 31.5。** 每个非空对象子集都以 $y_0$ 为共同见证，故对象侧是整张对象单纯形。对任意属性面 $\tau$，选它的共同对象 $x$；因 $xRy_0$，$x$ 还是 $\tau\cup\{y_0\}$ 的共同见证。因此属性复形是以 $y_0$ 为顶点的锥，亦可缩。两侧各自的收缩给出了此特别情形的同伦等价，与式 (31.3) 一致，而一般关系并不一定有这种单一顶点的收缩。

</div>

## 第三十二章　Lawson 坐标与共同上界的有限检验

<div data-mb-solution="ch32-ex01-answer" data-mb-for="ch32-ex01">

整数的非空下集只有有限初段 $I_n=\{0,\ldots,n\}$ 和全体 $I_\infty=\mathbb N_0$，它们都有向。有限初段由 $U_n\cap(X\setminus U_{n+1})$ 隔离。$I_\infty$ 的所有坐标都为一，所以它的基本邻域至多要求包含有限个整数；用其中最大者 $m$，等价于要求 $I_m\subseteq I$。因此这些邻域恰给包含充分大一切 $I_n$ 的尾部基，拓扑为一个收敛序列及其极限。

</div>

<div data-mb-solution="ch32-ex02-answer" data-mb-for="ch32-ex02">

两个不相容的前缀没有共同扩张，不能同在一个理想中；于是每个理想中的词按前缀排成链。长度有上界时有一个最长词，理想就是它的所有前缀；长度无上界时各段词相容，恰构成一条无限二进制词的所有有限前缀。若两词可比，较长词是最小共同上界；不可比时没有共同上界。所以有限判据成立，Lawson 紧。若要隔离有限词 $w$ 的主理想，只需肯定 $w$ 而否定 $w0,w1$，这排除了每个更长的扩张；下闭性仍保留所有更短前缀。

</div>

<div data-mb-solution="ch32-ex03-answer" data-mb-for="ch32-ex03">

$U_a\cap U_b=\bigcup_n U_{c_n}$，其中每个 $U_{c_n}$ 只含 $\downarrow c_n$。用 $X\setminus(U_a\cap U_b)$ 加上所有 $U_{c_n}$ 得一份 Lawson 开覆盖。少任何一个 $U_{c_n}$，就漏掉对应的主理想，所以不存在有限子覆盖。每个子列在 $0,a,b$ 坐标上恒为一，在任一 $c_n$ 坐标上最终为零，故其唯一可能的坐标极限仍是 $\{0,a,b\}$，不是 $X$ 的点。

</div>

<div data-mb-solution="ch32-ex04-answer" data-mb-for="ch32-ex04">

$a,b$ 的两个共同上界 $c,d$ 互不可比，没有最小的一个，故没有并。但是 $\{c,d\}$ 自身就是有限下共尾列表，因而 $U_a\cap U_b=U_c\cup U_d$。有限非空有向集有最大元：逐个把已经比较过的元素与下一个送到同一内部上界即可。因此每个理想均为主理想，恰为 $\{0\},\{0,a\},\{0,b\},\{0,a,b,c\},\{0,a,b,d\}$。

</div>

<div data-mb-solution="ch32-ex05-answer" data-mb-for="ch32-ex05">

从理想 $I$ 取 $S=\bigcup_{F\in I}F$。若 $T\subseteq S$ 有限，对其每个元素挑一个包含它的 $I$ 成员；迭代有向性得到同时含这批元素的一个 $I$ 成员，故 $T\in I$。所以 $I$ 恰是 $S$ 的全体有限子集，反过来每个 $S$ 都给一个这样的理想。有限集合属于理想，可以逐个询问其单元素坐标；于是 Lawson 收敛恰是对 $E$ 的成员逐坐标最终一致。全体 $E$ 的任一基本邻域只要求几项有限集合都已纳入，其有限并自己就是该邻域里的有限点。可是一列有限子集的并至多可数，选一个不在其中的 $E$ 元素，其坐标从未出现。因此不存在这样的收敛序列。

</div>

## 第三十三章　Scott 谱空间与紧开集的素滤子

<div data-mb-solution="ch33-ex01-answer" data-mb-for="ch33-ex01">

若 $V=U_p\subseteq W_1\cup W_2$，其中一项必含 $\downarrow p$；该项为上集，故包含整个 $U_p$。反过来，不空紧开集可写成有限非空并 $V=U_{p_1}\cup\cdots\cup U_{p_m}$。逐步使用题设的二元性质，必有一个 $U_{p_i}$ 已经包含 $V$，故等于 $V$。又 $U_q\subseteq U_p$ 等价于 $p\le q$：充分性来自下闭性，必要性在 $\downarrow q$ 上测试。因此将这些元素按反向包含排序，$p\mapsto U_p$ 恰是原偏序的同构。

</div>

<div data-mb-solution="ch33-ex02-answer" data-mb-for="ch33-ex02">

点为 $I_0=\{0\},I_a=\{0,a\},I_b=\{0,b\}$。紧开集为 $\varnothing,U_a=\{I_a\},U_b=\{I_b\},U_a\cup U_b,X$。一个素滤子若不含 $U_a\cup U_b$，就只含 $X$，对应 $I_0$；若含这一并，则因素性至少一项进滤子，且不能同时进（它们的交为空）。所以还恰有 $\{U_a,U_a\cup U_b,X\}$ 与 $\{U_b,U_a\cup U_b,X\}$ 两个，分别对应 $I_a,I_b$。每一个都可直接由点成员判据核对。

</div>

<div data-mb-solution="ch33-ex03-answer" data-mb-for="ch33-ex03">

各个单独的肯定坐标 $U_a,U_b$ 紧，是因为含它的最小理想 $\downarrow a$ 或 $\downarrow b$ 的开覆盖成员已经盖住该坐标集。然而 $U_a\cap U_b$ 被两两不同的单点开集 $U_{c_n}$ 覆盖，任何有限子族都遗漏另一个 $c_n$ 的主理想，所以交不紧。谱空间里的任意两个紧开集，其交也紧，因为可分别作有限谱基分解，再逐对取交。故此例不是谱空间。但定理 33.2 的清醒性只用理想有向性和闭集不可约性，未用有限上界列表，因此仍然成立。

</div>

<div data-mb-solution="ch33-ex04-answer" data-mb-for="ch33-ex04">

单调性使 $f[I]$ 有向，其下闭包仍非空有向，故映射定义良好。在目标用 $U_q^Q$、在原空间用 $U_p^P$ 记肯定坐标。直接判断 $q\in\downarrow f[I]$ 给
$$
\widehat f^{-1}(U_q^Q)=
\bigcup_{\{p:q\le f(p)\}}U_p^P .
$$
这就是 Scott 开集，故 Scott 连续。若参数集有有限下共尾集 $F_q$，上式可把下标缩为 $F_q$，因为较小的 $p$ 给较大的 $U_p^P$。于是原像是 Lawson 开闭集，肯定及否定坐标原像都开，故 Lawson 连续。反向，若 Lawson 连续，则该原像 Lawson 闭且原空间紧，因而紧；以显示的并作开覆盖取有限子族。对任一 $p$ 在原参数集中，$\downarrow p$ 也在该原像中，必含某个被选出的 $r$，即 $r\le p$。所以这些 $r$ 正给有限下共尾集。

</div>

<div data-mb-solution="ch33-ex05-answer" data-mb-for="ch33-ex05">

若 $F\subseteq G$ 且 $F$ 非空，则 $G$ 也非空，所以 $f$ 单调并由上一题给 Scott 连续。令 $I_n=\downarrow\{n\}$；对任一固定的非空有限集 $F$，仅当它是对应单点时才可属于 $I_n$，所以该坐标最终为零；空集坐标始终为一。故 $I_n\to\downarrow\varnothing$ 于 Lawson 拓扑。可是每个 $\widehat f(I_n)$ 都是 $\downarrow1$，极限点的像却是 $\downarrow0$。目标 Lawson 拓扑离散，这个像序列不可能趋于 $\downarrow0$，故映射不 Lawson 连续。

</div>

## 第三十四章

<div data-mb-solution="ch34-ex01-answer" data-mb-for="ch34-ex01">

记最小点为 $u$，最大点为 $v$，中间为 $a,b$。两份扩张可取 $u<a<b<v$ 和 $u<b<a<v$。两者保留原比较，中间两点的朝向相反，故交出原偏序。由于存在不可比对，一份全序不可能足够。位置映射依次给 $u\mapsto(1,1)$、$a\mapsto(2,3)$、$b\mapsto(3,2)$、$v\mapsto(4,4)$，其中中间两向量关于逐坐标比较仍不可比。

</div>

<div data-mb-solution="ch34-ex02-answer" data-mb-for="ch34-ex02">

在第一、二项同时翻转时可取 $c<b<a$；选第二、三项时可取 $a<c<b$；选第三、一项时可取 $b<a<c$。所以两项都可翻转。三项同时翻转会要求 $b<a<c<b$。按顺序 $(a,b),(c,a),(b,c)$ 排这三项，则 $x_1=y_2$、$x_2=y_3$、$x_3=y_1$，恰满足 (34.2)。这也说明交替圈的条件不能把弱比较换成严格比较。

</div>

<div data-mb-solution="ch34-ex03-answer" data-mb-for="ch34-ex03">

不可比的无序对是 $\{a,b\},\{c,d\},\{a,d\}$。严格前驱集依次为 $\varnothing,\varnothing,\{a,b\},\{b\}$；严格后继集依次为 $\{c\},\{c,d\},\varnothing,\varnothing$。代入 (34.3)，临界对恰为 $(b,a),(d,c),(a,d)$。扩张 $a<b<c<d$ 翻转前两对，扩张 $b<d<a<c$ 翻转最后一对。它们都是原偏序的扩张，故为实现族；偏序不是链，最低需要两份。

</div>

<div data-mb-solution="ch34-ex04-answer" data-mb-for="ch34-ex04">

实现族限制到任一 $P_i$ 仍为实现族，得到下界 $\max_i\dim P_i$；任取不同块各一点又给维数至少二。反过来，设 $d=\max(2,\dim P_1,\ldots,\dim P_r)$，每块选 $d$ 份扩张，其中允许重复。第 $j$ 个全扩张用各块的第 $j$ 份扩张作为块内顺序。第一份把块按 $1,\ldots,r$ 排，第二份反过来排，其余份的块顺序任取。跨块的两种朝向在前两份均出现，块内则由原实现族精确还原。因此 $d$ 份同时足够。

</div>

<div data-mb-solution="ch34-ex05-answer" data-mb-for="ch34-ex05">

把子集映到 $n$ 个成员指示坐标，包含关系等价于逐坐标比较，所以维数至多 $n$。若 $n\ge3$，取 $a_i=\{i\}$、$b_i=[n]\setminus\{i\}$。这 $2n$ 个集合互异，同层大小相等所以不可比，$a_i\subset b_j$ 恰在 $i\ne j$ 时成立。它们诱导本章的标准例 $S_n$，任一全格实现族限制到它仍是实现族，因此维数至少 $n$。$n=2$ 时两单点集不可比，故至少二；$n=1$ 时就是一条链。各情形都达到上界。

</div>

[返回第三十四章习题](34_order_dimension_critical_pairs_and_alternating_cycles.md#习题)

## 第三十五章

<div data-mb-solution="ch35-ex01-answer" data-mb-for="ch35-ex01">

严格前驱集按次序为 $D_1=\varnothing,D_2=\{b\},D_3=\{a,b\}$。于是 $s(a)=s(b)=1$、$s(c)=3$、$s(d)=2$，而 $t(a)=3,t(b)=2,t(c)=t(d)=4$。由 (35.2)，依次得到
$$
 I_a=[1,5/2],\quad I_b=[1,3/2],\quad
 I_c=[3,7/2],\quad I_d=[2,7/2].
$$
直观上，$a$ 的右端点落在 $d$ 的区间内，所以 $a,d$ 不比；$b$ 在 $c,d$ 都开始前已经结束，而 $a$ 只在 $c$ 开始前结束。另三对 $\{a,b\},\{a,d\},\{c,d\}$ 的区间均相交。两种检查合起来给出恰好指定的三个严格比较。

</div>

<div data-mb-solution="ch35-ex02-answer" data-mb-for="ch35-ex02">

任选两个不同指标 $i,j$。在 $a_i,a_j,b_i,b_j$ 上，严格比较只有 $a_i<b_j$ 与 $a_j<b_i$，所以诱导了 $2+2$。定理 35.2 排除这种表示。区间序中维数很大的例子 $P_N$ 并不靠含有标准例建立下界，而是靠许多三元移位彼此不能同时翻转；禁止某一种下界证书不等于禁止所有其它门槛。

</div>

<div data-mb-solution="ch35-ex03-answer" data-mb-for="ch35-ex03">

原区间仅在端点相接，所以 $x,y$ 在偏序中不可比，选 $y<_L x$ 合法。但是从原区间任取 $p_x,p_y$，都有 $p_x\le1\le p_y$，无法令 $p_y<p_x$。将左、右端点依次按 $\ell_x,\ell_y,r_x,r_y$ 排列并编号为 $1,2,3,4$，得到 $I'_x=[1,3],I'_y=[2,4]$，仍不可比。可取 $p_y=9/4,p_x=11/4$，这两个点分别在新段中且次序正确。

</div>

<div data-mb-solution="ch35-ex04-answer" data-mb-for="ch35-ex04">

若用 $q$ 色，命题 35.3 给 $N\le2^q$，故 $q\ge\lceil\log_2 N\rceil$。设 $t=\lceil\log_2 N\rceil$，把每个 $i-1$ 写成固定长 $t$ 的二进制串，按最高位到最低位比较。令 $(i,j)$ 的颜色为两串第一次不同的位置。在这个位置，由 $i<j$ 知前者的位为 $0$、后者的位为 $1$。若相邻的 $(i,j)$ 与 $(j,k)$ 有同色，则 $j-1$ 在同一位置又必须从第二对得到位 $0$，矛盾。故 $t$ 色足够。

</div>

<div data-mb-solution="ch35-ex05-answer" data-mb-for="ch35-ex05">

若 $\dim P_{17}\le2$，由 (35.3) 会有 $17\le 2^{2^2}=16$，矛盾，因此至少三份。一般给正整数 $d$，可取 $N(d)=2^{2^d}+1$。如果 $\dim P_{N(d)}\le d$，仍会与 (35.3) 矛盾。推理中只使用了从实现族到染色的方向，没有反过来由染色造实现族，因此只能得到严格下界，不能说这就是维数的精确值。

</div>

[返回第三十五章习题](35_interval_orders_and_shift_graph_dimension_bound.md#习题)

## 第三十六章

### 链划分、反链与匹配证书

<div data-mb-solution="ch36-ex01-answer" data-mb-for="ch36-ex01">

**解 36.1。** 由序关系可知互不可比较的异点对恰为 $\{a,b\},\{b,d\},\{c,d\}$。没有三个点能两两不可比（逐一看四个三点子集，每个都含某个已给严格序对），所以这三对就是全部最大反链，宽度为二。最少链数二，且高度为二；若两条链划分四个点，两条都必须含两点。由于 $b$ 只能与 $c$ 组成双点链，剩下只能是 $a<d$，故忽略链的外部排列后唯一最优链划分为
$$
\{a,d\},\qquad\{b,c\}.
$$
按最长链长度分层，第一层 $\{a,b\}$、第二层 $\{c,d\}$ 各是一条反链，覆盖全部点。最长链含两点，至少要两份反链，故此划分最优。

</div>

<div data-mb-solution="ch36-ex02-answer" data-mb-for="ch36-ex02">

**解 36.2。** 只用覆盖边时，二部图中的边为 $a_{\rm L}u_{\rm R},b_{\rm L}u_{\rm R},u_{\rm L}c_{\rm R},u_{\rm L}d_{\rm R}$。其中前两条共享 $u_{\rm R}$，后两条共享 $u_{\rm L}$，因此任意匹配最多取两条。取 $a_{\rm L}u_{\rm R}$ 和 $u_{\rm L}c_{\rm R}$ 即达到二，于是若误用 (36.1) 会给五减二等于三的链数。真正的严格比较图还含传递边 $a<c,a<d,b<c,b<d$。例如匹配
$$
a_{\rm L}c_{\rm R},\qquad b_{\rm L}u_{\rm R},\qquad
u_{\rm L}d_{\rm R}
$$
大小为三，给出两条链 $a<c$ 与 $b<u<d$。反链 $\{a,b\}$ 说明至少要两条链，故两条才是正确的最少链数，相应最大匹配大小确为三。第一条链中跳过了 $u$；不必因为 $a,c$ 之间存在中间点就把它归入这条链。

</div>

<div data-mb-solution="ch36-ex03-answer" data-mb-for="ch36-ex03">

**解 36.3。** 不妨 $m\le n$。固定第一坐标，可用 $m$ 条完整的第二坐标方向链划分全格。另一边
$$
\{(i,m+1-i):1\le i\le m\}
$$
是 $m$ 点反链，因为一坐标增大时另一严格减小。所以宽度及最少链数都恰为 $m$。若 $m>n$ 则交换两坐标，统一结果是 $\min(m,n)$。沿严格链，整数坐标和 $i+j$ 每步至少增加一，而总范围是二到 $m+n$，故链最多含 $m+n-1$ 个点。先让第一坐标从一逐步增加到 $m$，再让第二坐标从一逐步增加到 $n$，达到这个长度。固定 $i+j$ 的各层是反链，并且二到 $m+n$ 的每个和都能出现，所以给出最优的 $m+n-1$ 层反链划分。

</div>

<div data-mb-solution="ch36-ex04-answer" data-mb-for="ch36-ex04">

**解 36.4。** 不交并中跨部分的点皆不可比，因此原两最大反链的并仍为反链，且任何新反链限制到各部分都不超过原宽度；任一链则完全位于一部分。于是
$$
w(P\sqcup Q)=w(P)+w(Q),\quad
h(P\sqcup Q)=\max(h(P),h(Q)).
$$
最优链划分直接合并两份；最优反链划分可把两部分各自的反链依次配对求并，较短的列表在末尾用空集补足。

序和中跨部分的点皆可比，故任一反链只位于一部分；链则可由两边各取一条链并接起来。得到
$$
w(P\oplus Q)=\max(w(P),w(Q)),\quad
h(P\oplus Q)=h(P)+h(Q).
$$
链划分将原两份链列表按任意次序配对、每对链首尾接起，较短列表补空链；反链划分必须把两部分的列表直接拼接。全部构造都达到各自的宽度或高度下界。

</div>

<div data-mb-solution="ch36-ex05-answer" data-mb-for="ch36-ex05">

**解 36.5。** 两个非空闭区间不可比恰表示它们有交点，所以一份反链就是一族两两相交的闭区间。设这族的最大左端为 $l$、最小右端为 $r$。取达到这两个端点的区间；它们相交，故 $l\le r$，且每个区间都包含任意 $t\in[l,r]$。因此一组反链恰可看成同时覆盖某个公共点的若干区间，最大重叠数就是宽度 $w$。

按左端从小到大考察新区间 $[s,t]$，若已有某链最后一个区间的右端严格小于 $s$，就接在这条链之后，否则开一条新链。若已经有 $w$ 条链却不能再接，则每条链的末区间左端都不大于 $s$，右端又不小于 $s$，所以它们与新区间一起都覆盖 $s$，形成 $w+1$ 点反链，矛盾。这证明所需链数不会超过宽度。因使用闭区间及严格小于，右端等于新区间左端时旧区间仍覆盖该点，不能把新区间接到其后。

</div>

## 第三十七章

### 均匀等级、归一匹配与强 Sperner

<div data-mb-solution="ch37-ex01-answer" data-mb-for="ch37-ex01">

**解 37.1。** 取下层 $S=\{a,b\}$，上邻集只有 $\{x\}$，比例分别是 $2/3$ 与 $1/2$，违反归一匹配。集合 $\{a,b,y\}$ 中各点互不可比，是反链，却有 LYM 和
$$
2/3+1/2=7/6>1.
$$
实际上 $\{a,b,c\}$ 也是三点反链，宽度至少三；链 $\{a,x\}$、$\{b\}$、$\{c,y\}$ 给出三条链的划分，故宽度最多三，恰为三。这个例子仍满足最大反链大小等于最大等级大小，但相邻层无法实现所要求的均匀随机链；所以一般 Sperner 性不能推出归一匹配性质。

</div>

<div data-mb-solution="ch37-ex02-answer" data-mb-for="ch37-ex02">

**解 37.2。** 按行 $a,b$ 与列 $x,y,z$ 排列，取
$$
\pi=\begin{pmatrix}
1/3&1/6&0\\
0&1/6&1/3
\end{pmatrix}.
$$
非边上的项都为零，每行和为 $1/2$，每列和为 $1/3$，因此引理 37.1 保证归一匹配。把第一行乘下层大小二，得到从 $a$ 到 $x,y$ 的条件概率分别为 $2/3,1/3$；同理从 $b$ 到 $y,z$ 的概率为 $1/3,2/3$。若先给 $a,b$ 各 $1/2$ 的概率，则 $x,z$ 都以 $1/3$ 被选，$y$ 从两侧各接受 $1/6$，也以 $1/3$ 被选。这直接验证了上层均匀。

</div>

<div data-mb-solution="ch37-ex03-answer" data-mb-for="ch37-ex03">

**解 37.3。** 一维子空间数为 $(2^3-1)/(2-1)=7$；二维子空间都是非零线性泛函的核，在 $\mathbb F_2$ 上同核的非零泛函就是同一个，故也有七个。等级大小为 $(1,7,7,1)$，相邻上下度数可逐对列成
$$
(a_0,b_0)=(7,1),\qquad
(a_1,b_1)=(3,3),\qquad
(a_2,b_2)=(1,7).
$$
这些度数可由商空间中的一维子空间数和固定上层子空间中的超平面数直接算得。定理 37.2 给最大反链大小七，取所有一维子空间即可；不含三点链的最大子集大小十四，取一、二维全部子空间；不含四点链时最大大小十五，取上述十四个子空间再加入零子空间。各例都用恰好对应数目的等级，因而没有更长链。

</div>

<div data-mb-solution="ch37-ex04-answer" data-mb-for="ch37-ex04">

**解 37.4。** 初始 $n_0=1$，用比值公式有
$$
\begin{aligned}
n_1&=(3^4-1)/(3-1)=40,\\
n_2&=40(3^3-1)/(3^2-1)=130,\\
n_3&=130(3^2-1)/(3^3-1)=40,\\
n_4&=40(3-1)/(3^4-1)=1 .
\end{aligned}
$$
所以最大反链是一百三十，取全二维子空间。禁止三点链时取全二维和一维子空间得到 $130+40=170$，定理给这是准确最大值。把一百三十乘二仅是「每条链至多两点」给出的一个可能较松的总量估计，没有用到除了中间层外所有等级都明显较小的事实；强 Sperner 结论则将各层比例的约束与各层真实大小一起使用，因而不是二百六十。

</div>

<div data-mb-solution="ch37-ex05-answer" data-mb-for="ch37-ex05">

**解 37.5。** 在含 $n$ 个元素的布尔格，第 $i$ 层由 $i$ 元子集组成，其上邻点数 $a_i=n-i$，第 $i+1$ 层每点下邻数 $b_i=i+1$。对下层点集 $S$，出边数 $(n-i)|S|$ 不超过 $(i+1)|\Gamma_i(S)|$。两层之间的总边数又给 $(n-i)\binom ni=(i+1)\binom n{i+1}$。相除即为归一匹配。于是反链 $A$ 满足
$$
\sum_{i=0}^{n}\frac{|A\cap P_i|}{\binom ni}\le1.
$$
$n=2m$ 时二项式系数的相邻比值 $(n-i)/(i+1)$ 严格地先大于一再小于一，所以 $\binom{2m}{m}$ 是唯一最大层大小，记为 $M$。若最大反链大小 $M$ 却含非中间层的点，其该点对上式贡献严格大于 $1/M$，而其余每一点至少贡献 $1/M$，总和就严格大于 $M/M=1$，矛盾。故最大反链只在中间层，大小恰为全层大小，所以必须是整个中间层。若 $n=2m+1$，最大层恰是 $m,m+1$ 两层，同样的严格不等式排除了任何其余等级的点。这一论证本身不再区分两个同样大的中间等级，也未宣称已分类所有混合选法。

</div>

## 第三十八章　Eulerian 区间如何限制跨等级的链数

<div data-mb-solution="ch38-ex01-answer" data-mb-for="ch38-ex01">

从底元到顶元有一条一步链和 $m$ 条两步链。按链的交错和，$\mu(\hat0,\hat1)=-1+m$。秩差为二，Eulerian 条件要求此值等于一，故 $m=2$；较小严格区间都是覆盖关系，已自动通过条件。旗数是 $f_\varnothing=1,f_{\{1\}}=m$，所以 $\Psi_P=a+(m-1)b$。

</div>

<div data-mb-solution="ch38-ex02-answer" data-mb-for="ch38-ex02">

若区间两端是非空面，下端原本固定而上端放宽的坐标可以任意选择是否放宽，故区间是按这些坐标取子集的布尔格。在严格区间至少有一个这样的坐标，按是否放宽该坐标把符号相反的项配对，交错和为零。若下端是空面而上端是一个具有 $k$ 个自由坐标的面，则其内部和顶端中的 $j$ 维非空子面共 $\binom kj2^{k-j}$ 个：选 $j$ 个坐标自由，再对其余坐标各选一个固定值。按秩 $j+1$ 求交错和，得到

$$
1-\sum_{j=0}^k(-1)^j\binom kj2^{k-j}=1-(2-1)^k=0.
$$

因此所有严格区间均满足条件。立方体有十二条边、六个正方形面，所以边–顶点对有 $12\cdot2=24$ 个，面–顶点对有 $6\cdot4=24$ 个，面–边对也有 $6\cdot4=24$ 个。对于 $S=\{1\}$、间隙 $(1,4)$，关系为 $f_{\{1,2\}}-f_{\{1,3\}}=0$；对于 $S=\{2\}$，两个间隙分别给 $f_{\{1,2\}}=2f_{\{2\}}$ 与 $f_{\{2,3\}}=2f_{\{2\}}$，三式都由上述值满足。

</div>

<div data-mb-solution="ch38-ex03-answer" data-mb-for="ch38-ex03">

积偏序以两个底元之对为底、两个顶元之对为顶。一条覆盖必须恰在一个坐标是一条覆盖、另一个坐标不变；若两坐标都严格增加，或某次增加中可插入一点，便会出现真正的中间对。因此和等级沿覆盖恰加一。由第二十章命题 20.5，积区间的 Möbius 函数是两坐标区间的 Möbius 函数的乘积。对 Eulerian 的分量，这个乘积就是秩差之和的符号，所以积仍为 Eulerian。两点链是 Eulerian 的，$B_r$ 是 $r$ 个两点链的积，逐次应用即得。

</div>

<div data-mb-solution="ch38-ex04-answer" data-mb-for="ch38-ex04">

在旗 $f$ 展开里，$v_S$ 在 $S$ 中使用字母 $b$，在其余位置使用 $a-b$。代入 $(1,1)$ 后，凡是还含一个 $a-b$ 的项都为零，只剩 $f_{[n]}$。代入 $(2,1)$ 后，每个位置的因子都为一，故得 $\sum_S f_S$。对 $m$ 边形，两个值分别为 $2m$ 与 $1+m+m+2m=1+4m$。计数中固定两端，故 $1$ 包含那条没有内部元素的链。

</div>

<div data-mb-solution="ch38-ex05-answer" data-mb-for="ch38-ex05">

设秩一层是 $x_1,x_2,x_3$，秩二层是 $y_1,y_2,y_3$，把 $x_i<y_j$ 的零一矩阵取为

$$
\begin{pmatrix}
1&1&1\\
1&1&0\\
1&0&0
\end{pmatrix}.
$$

添上底、顶，取传递闭包。每个内部元素都在一条从底到顶的三步链上，因为矩阵无全零行列，因此这确实给出该等级函数下的有界分级偏序。旗数为 $(1,3,3,6)$，与三角形面偏序相同。但区间 $[\hat0,y_3]$ 中间只有 $x_1$，交错和 $1-1+1=1$，故它不是 Eulerian 的。这个例子中，单凭全局旗数无法判定每个区间的条件。

</div>

## 第三十九章　为什么 Eulerian 偏序的旗数可以只用 c 和 d

<div data-mb-solution="ch39-ex01-answer" data-mb-for="ch39-ex01">

$B_4$ 的秩一、二、三各有 $4,6,4$ 个元素。它由上一章的积公式知为 Eulerian。次数三的 $cd$ 字只有 $c^3,cd,dc$。$aaa$ 的系数是 $h_\varnothing=1$，只由 $c^3$ 贡献，故 $c^3$ 的系数为一。$aab$ 的系数是 $f_{\{3\}}-1=3$，除 $c^3$ 给一外，其余只由 $cd$ 贡献，故 $cd$ 的系数为二。$baa$ 的系数同样为三，给出 $dc$ 的系数为二。因此

$$
\Phi_{B_4}=c^3+2cd+2dc.
$$

用 $aba$ 复核：它的系数为 $1+2+2=5$，恰与秩二旗 $h$ 数 $6-1=5$ 相等。

</div>

<div data-mb-solution="ch39-ex02-answer" data-mb-for="ch39-ex02">

立方体秩一是八个顶点，秩二是十二条边，秩三是六个正方形面；Eulerian 条件在习题 38.2 已核对。比较 $aaa,aab,baa$：$c^3$ 的系数为一，$aab$ 的系数为 $6-1=5$，所以 $cd$ 的系数为四；$baa$ 的系数为 $8-1=7$，所以 $dc$ 的系数为六。得到

$$
\Phi_P=c^3+4cd+6dc.
$$

当 $a=b=1$，有 $c=d=2$，所以上式的值是 $8+16+24=48$。逐一选正方形面、面上一条边、边上一个顶点，共 $6\cdot4\cdot2=48$ 条完整旗，吻合。

</div>

<div data-mb-solution="ch39-ex03-answer" data-mb-for="ch39-ex03">

$2K_{\hat0,\hat1}$ 的内链和中，空内链贡献一，$m$ 条单点内链各贡献 $-1/2$，不存在更长的内链，故值为 $1-m/2$。由旗数展开，

$$
\Psi_P=a+(m-1)b=\frac m2c+\left(1-\frac m2\right)e.
$$

两式为零的条件都是 $m=2$（第二式指 $e$ 的系数，而非整个多项式），恰是这个秩二偏序满足 Eulerian 条件的时候。

</div>

<div data-mb-solution="ch39-ex04-answer" data-mb-for="ch39-ex04">

次数零只有空字，次数一只有 $c$。若 $n\ge2$，首字母若为 $c$，去掉它后剩一个次数 $n-1$ 的字；首字母若为 $d$，则剩次数 $n-2$，两种情形互不重叠且都可反向添回。故 $u_n=u_{n-1}+u_{n-2}$。在 $\mathbb Q$ 上展开成 $ab$ 字后，这些次数相同的 $cd$ 字有互不相同的首字，任何非零线性组合都不会消去最大的首字，所以线性无关。它们是一组跨度的基，维数即 $u_n$；这没有断言每个基字都能单独由某个 Eulerian 偏序实现。

</div>

<div data-mb-solution="ch39-ex05-answer" data-mb-for="ch39-ex05">

仍按线性扩张排列。$K$ 是严格比较矩阵 $N=Z-I$ 的一个无常数项的多项式，故其非零项只能来自严格区间，且在对角上为零。偶数秩差上的项按假设为零，奇数秩差上的项在共轭 $\overline K=DKD^{-1}$ 下改号，因此 $\overline K=-K$。

由 $K(Z+I)=Z-I$ 得 $(I-K)Z=I+K$，其中 $I\pm K$ 均因 $K$ 幂零而可逆。因此

$$
Z=(I-K)^{-1}(I+K),\qquad
\overline Z=(I+K)^{-1}(I-K)=Z^{-1}.
$$

$\overline Z$ 在可比较对上的项为秩差符号，$Z^{-1}$ 的对应项是 Möbius 函数。因此区间的 Möbius 值正是其秩差符号，所求 Eulerian 条件成立。

</div>

## 第四十章

<div data-mb-solution="ch40-ex01-answer" data-mb-for="ch40-ex01">

**40.1** 从 $S_0=\{a\}$ 开始，第一轮只能加入 $b$，第二轮才能加入 $c$，第三轮才满足最后一条规则的全部前提并加入 $d$。因此
$$
 \{a\}\ \longrightarrow\ \{a,b\}\ \longrightarrow\ \{a,b,c\}\
 \longrightarrow\ \{a,b,c,d\},
$$
最后的集合在下一轮保持不变。从 $\{b\}$ 开始只会加入 $c$，永远不能加入 $a$，所以也无法触发第三条规则，闭包是 $\{b,c\}$。若按 $\{a,c\}\Rightarrow d$、$b\Rightarrow c$、$a\Rightarrow b$ 的顺序只扫一遍，从 $\{a\}$ 仍只得到 $\{a,b\}$；这时原本未触发的规则还须重新检查。

</div>

<div data-mb-solution="ch40-ex02-answer" data-mb-for="ch40-ex02">

**40.2** 若每个 $C_i$ 都闭，则 $\varphi(\bigcap_i C_i)\subseteq\bigcap_i\varphi(C_i)=\bigcap_i C_i$，与扩张性合起来说明普通交已闭。普通并 $\bigcup_i C_i$ 可能不闭；任一闭上界必须包含它以及它的闭包，因此最小闭上界恰是 $\varphi(\bigcup_i C_i)$。空交用 $M$，空并需要闭包 $\varphi(\varnothing)$。例子中的 $\{b\}$ 与 $\{c\}$ 各自闭，但普通并缺少规则 $\{b,c\}\Rightarrow d$ 的结论，所以格中的并为 $\{b,c,d\}$。

</div>

<div data-mb-solution="ch40-ex03-answer" data-mb-for="ch40-ex03">

**40.3** 从 $A=\{b,d\}$ 开始，第 $4$ 位已在 $A$ 内，跳过。取第 $3$ 位时保留前缀 $\{b\}$，闭包 $\varphi(\{b,c\})=\{b,c,d\}$ 在前两位仍恰有 $b$，故可用。新集合的唯一缺位是 $a$，第二步取第 $1$ 位，给出 $\varphi(\{a\})=\{a,b\}$。从空集出发，第 $1$ 位候选为 $\{a,b\}$，前缀为空故可用；第 $4$ 位候选为 $\{d\}$，前三位都为空亦可用。$\{d\}$ 匹配空集的前缀更长，在字典序中早于 $\{a,b\}$，故应当取后扫描时先遇到的第 $4$ 位。

</div>

<div data-mb-solution="ch40-ex04-answer" data-mb-for="ch40-ex04">

**40.4** 固定列集 $P$。若 $A\subseteq P$，由扩张性有 $A\subseteq\psi(A)$；原闭包单调且取交保持包含，所以 $\psi$ 单调。又由 $A\subseteq\psi(A)\subseteq\varphi(A)$ 得
$$
 \varphi(A)\subseteq\varphi(\psi(A))\subseteq\varphi(\varphi(A))=\varphi(A).
$$
两端相等，再交 $P$ 就给出 $\psi(\psi(A))=\psi(A)$。反例：取 $M=\{a,b,c\}$，规则 $a\Rightarrow b$、$b\Rightarrow c$，保留 $P=\{a,c\}$。闭包过程可以经被隐藏的 $b$ 推出 $c$，所以 $\psi(\{a\})=\{a,c\}$。若直接删掉两条含 $b$ 的规则，则剩余规则组为空，错误地给出 $\{a\}$。

</div>

<div data-mb-solution="ch40-ex05-answer" data-mb-for="ch40-ex05">

**40.5** 取 $A=\varnothing$，并定义 $\varphi(\varnothing)=\varnothing$、$\varphi(S)=M$ 对每个非空 $S$ 成立。映射显然扩张、单调、幂等；因 $n\ge1$，空集不是末尾闭集。每个候选的输入都是 $\{m_i\}$，所以每次计算候选都得到 $M$。若 $i>1$，其前缀含第 $1$ 位，不等于原前缀 $\varnothing$，故拒绝。只到 $i=1$ 时前缀为空，候选才通过。照定理的扫描逐次构造候选，正好用 $n$ 次闭包调用；$n=1$ 时第一轮即成功。

</div>

## 第四十一章

<div data-mb-solution="ch41-ex01-answer" data-mb-for="ch41-ex01">

**41.1** 空集和 $\{c\}$ 均闭；$\{a\}$、$\{b\}$ 不闭，且没有非闭的真子集，所以都是伪内涵。其他不闭的集合是 $\{a,b\}$ 与 $\{a,c\}$，二者都没有包含 $\varphi(\{a\})=\{a,b,c\}$，故不再是伪内涵。规范基去掉前提已有的属性后为
$$
 a\Rightarrow\{b,c\},\qquad b\Rightarrow c.
$$
原规则中从 $a$ 先得到 $b$ 再得到 $c$，故确实产生同一闭包，而且定理 41.3 表明两条已经最少。不同之处是原规则不把由 $a$ 间接得到的 $c$ 直接写入第一条结论。

</div>

<div data-mb-solution="ch41-ex02-answer" data-mb-for="ch41-ex02">

**41.2** 映射扩张；若前者达到阈值，包含它的集合也达到阈值，若前者未达到，自己的集合本来就包含在后者的闭包里，因此单调。所有输出要么原样停在阈值下，要么成为 $M$，再应用并不改变，故幂等。每个 $k$ 元集不闭（因为 $k<n$），但真子集全闭，所以是伪内涵。每个更大的真子集 $S\subsetneq M$ 含一个 $k$ 元集 $P$，而 $\varphi(P)=M\nsubseteq S$，所以不可能是伪内涵。由定理 41.3，最少条数恰为 $\binom nk$，可取每个 $k$ 元集推出所有剩余属性。

</div>

<div data-mb-solution="ch41-ex03-answer" data-mb-for="ch41-ex03">

**41.3** 空集闭而 $\{a\}$ 的闭包是 $\{a,b\}$，故 $\{a\}$ 为伪内涵。$\{a,b,c\}$ 缺 $d$，所以不闭。它的真子集中，不闭的只有 $\{a\}$ 和 $\{a,c\}$；后者不包含 $\varphi(\{a\})=\{a,b\}$，故不是伪内涵。唯一需要在 (41.1) 中检查的真子伪内涵 $\{a\}$ 的闭包已包含在 $\{a,b,c\}$ 中，所以后者也是伪内涵。它们的交正是 $\{a\}$，不闭；引理 41.2 的交结论只对两个互不包含的伪内涵成立。

</div>

<div data-mb-solution="ch41-ex04-answer" data-mb-for="ch41-ex04">

**41.4** 若 $U=\varnothing$，闭包是恒等映射，每个集合都闭，所以没有伪内涵，空规则组已经是最小基。若 $U\ne\varnothing$，空集不闭且无真子集，是伪内涵。任何其他不闭集合 $A$ 必缺少 $U$ 中至少一个属性，所以 $\varphi(\varnothing)=U\nsubseteq A$，不可能也是伪内涵。故最小基只有一条 $\varnothing\Rightarrow U$，它给每个输入无条件补上 $U$。

</div>

<div data-mb-solution="ch41-ex05-answer" data-mb-for="ch41-ex05">

**41.5** 给出的四条规则从任一点都能推出 $a$，再从 $a$ 推出全部，且空集不会触发，所以的确表示目标闭包。删去 $a\Rightarrow b$ 后 $\{a,c\}$ 成为模型；删去 $a\Rightarrow c$ 后 $\{a,b\}$ 成为模型；删去 $b\Rightarrow a$ 后 $\{b\}$ 成为模型；删去 $c\Rightarrow a$ 后 $\{c\}$ 成为模型。四种新模型原本都不闭，因此原规则组无一可删。可是仅用
$$
 a\Rightarrow b,\qquad b\Rightarrow c,\qquad c\Rightarrow a
$$
也能从每个非空输入推出全部属性，故三条就够。三个单点都是伪内涵，两点集各违反其中某个单点的全部闭包要求，故只有这三个伪内涵，由定理 41.3 知三条已经最少。

</div>

## 第四十二章　添一个棱锥尖顶，旗链怎样增长

<div data-mb-solution="ch42-ex01-answer" data-mb-for="ch42-ex01">

导子在单位上一律取零，故点的指数一变成线段的 $c$。再作棱锥得到 $c^2+G(c)=c^2+d$。三角形的四种旗链为仅含两端的一条、含单独顶点三条、含单独边三条、同时含顶点–边关联六条。所以 $\Psi=e^2+3be+3eb+6b^2$。代入 $e=a-b$ 得 $a^2+2ab+2ba+b^2$，恰为 $c^2+d$ 的展开。

</div>

<div data-mb-solution="ch42-ex02-answer" data-mb-for="ch42-ex02">

将 $w=c^2+(m-2)d$ 代入。右乘给 $c^3+(m-2)dc$，导子给 $dc+cd+(m-2)cd$，所以指数为 $c^3+(m-1)dc+(m-1)cd$。由 $baa$ 的旗 $h$ 系数为 $1+(m-1)=m$，加回空旗链一条得顶点数 $m+1$；$aab$ 的系数同理给二维面数 $m+1$。几何上也有原 $m$ 个顶点加尖点，以及一个底面加 $m$ 个侧面。

</div>

<div data-mb-solution="ch42-ex03-answer" data-mb-for="ch42-ex03">

由导子法则，
$$
G(cdc)=d^2c+c^2dc+cd^2,\qquad
wc+G(w)=cdc^2+d^2c+c^2dc+cd^2.
$$
中间位置 $d$ 替成 $cd$ 给 $c^2dc$；左边与右边的 $c$ 各自替成 $d$，依次给 $d^2c$ 与 $cd^2$。余下 $cdc^2$ 仅来自最后添一个 $c$，与替换无关。

</div>

<div data-mb-solution="ch42-ex04-answer" data-mb-for="ch42-ex04">

相对下端的交错秩数和记为 $\Sigma(x,y)=\sum_{x\le z\le y}(-1)^{\rho(z)-\rho(x)}$。第一个区间只有第零层，交错和就是 $\Sigma(x,y)$；第二个区间在每个 $z$ 上有两层，交错和是 $\Sigma(x,y)(1-1)=0$。当 $x=y$ 时，第一因子的秩差为零、交错和为一；第一个区间是单点，第二个是二点链，公式仍成立。

</div>

<div data-mb-solution="ch42-ex05-answer" data-mb-for="ch42-ex05">

从 $c^3+2dc+2cd$ 出发，右乘 $c$ 给出 $c^4+2dc^2+2cdc$，导子项为 $dc^2+3cdc+3c^2d+4d^2$。相加得
$$
c^4+3dc^2+5cdc+3c^2d+4d^2.
$$
在 $a=b=1$ 时 $c=d=2$；上式为 $16+(3+5+3)\cdot8+4\cdot4=120$。在旗链权中，$e=a-b=0$ 排除任何缺等级的链，只留下最大旗。四维单纯形有五个顶点，最大旗等于把这五个顶点逐个加入，故有 $5!=120$ 条。

</div>

## 第四十三章　棱柱的两层底面怎样改变旗链递推

<div data-mb-solution="ch43-ex01-answer" data-mb-for="ch43-ex01">

计算三项有 $wc=c^3+(m-2)dc$、$D(c^2)=2dc+2cd$、$D((m-2)d)=(m-2)(dc+cd)$，所以结果是 $c^3+(2m-2)dc+mcd$。由第一级和第三级旗数分别比相应的 $dc,cd$ 系数大二，得顶点数 $2m$、二维面数 $m+2$。几何上这是两份各 $m$ 点的底面，以及两块底面加 $m$ 块长方形侧面。

</div>

<div data-mb-solution="ch43-ex02-answer" data-mb-for="ch43-ex02">

第一步得到 $c^2+2d$，第二步得到 $c^3+6dc+4cd$。在 $a=b=1$ 时为 $8+6\cdot4+4\cdot4=48$。直接计数，每个顶点有三条可选的关联边，每条边恰有两个关联面，每组选择确定一条完整的顶点–边–面旗，所以是 $8\cdot3\cdot2=48$ 条。

</div>

<div data-mb-solution="ch43-ex03-answer" data-mb-for="ch43-ex03">

先作棱柱得到正方形，再作棱锥是四棱锥，指数为 $c^3+3dc+3cd$，有五个顶点。先作棱锥得到三角形，再作棱柱是三棱柱，指数为 $c^3+4dc+3cd$，有六个顶点。两种增维操作对底面顶点数分别作 $v\mapsto2v$ 和 $v\mapsto v+1$；$2v+1\ne2(v+1)$，所以连一级旗数都不能保持相同。

</div>

<div data-mb-solution="ch43-ex04-answer" data-mb-for="ch43-ex04">

点的指数是一，结论成立。两个算子都由右乘 $c$ 加一个导子构成；导子对字逐位置进行替换，替代字的系数均为非负整数。因此非负系数的输入仍非负。导子的每个非零替代字都含 $d$，不能贡献全 $c$ 的字；全 $c$ 的字只由原来的全 $c$ 字右乘一个 $c$ 得到，系数遂保持为一。这个论证只覆盖能从点经这两种操作构造的偏序（或面格），并没有表示任意 Eulerian 偏序的方法，也就没有证明一般的非负性。

</div>

<div data-mb-solution="ch43-ex05-answer" data-mb-for="ch43-ex05">

棱柱的 $k$ 维非空面有两种：$k$ 维底面 $F$ 与线段端点作积，每个 $F$ 有两种；或一个 $(k-1)$ 维非空面 $F$ 与整个线段作积，每个 $F$ 有一种。二者按线段方向的投影区分，既不交叉也不遗漏，所以共 $2f_k+f_{k-1}$。三角形的 $f_0,f_1,f_2$ 为 $3,3,1$，故所得三棱柱有 $6$ 个顶点、$2\cdot3+3=9$ 条边和 $2\cdot1+3=5$ 个二维面。

</div>

## 第四十四章

<div data-mb-solution="ch44-ex01-answer" data-mb-for="ch44-ex01">

**44.1** 固定闭背景 $C$ 和不同的外部点 $x,y$。若 $x\in\uparrow(C\cup\{y\})$，由于 $x\notin C=\uparrow C$，必须有 $y\le x$，亦即 $y<x$。这排除了 $y\in\uparrow\{x\}$，且 $y$ 原本不在 $C$，故得到反交换。任一非空闭集 $C$ 是从其最小点 $a_i$ 起的后缀。删去 $a_i$ 后它不能再被余点向上生成；删去其他任一点，$a_i$ 仍在，依然能生成该点。因此极点集与唯一极小生成集都为 $\{a_i\}$。

</div>

<div data-mb-solution="ch44-ex02-answer" data-mb-for="ch44-ex02">

**44.2** $\varnothing$ 为闭集；非空闭集由最小、最大两个点确定，是 $[i,j]\cap M$，其中 $0\le i\le j\le3$。按最小点分别有 $4,3,2,1$ 种，连同空集共 $11$ 个。若 $i=j$，唯一极点为 $i$；若 $i<j$，极点恰为 $i,j$：少一个端点就无法凸生成该端点，而任何严格内点都可由端点凸组合得到。空集无极点。整个四点集合因此只需保留 $0,3$，其闭包自动补出 $1,2$。

</div>

<div data-mb-solution="ch44-ex03-answer" data-mb-for="ch44-ex03">

**44.3** 取闭背景 $D=\{e_1\}$；它的线性张成在 $M$ 中只能命中 $e_1$。取 $x=e_2$、$y=e_1+e_2$。由于 $e_2=y-e_1$、$y=e_1+x$，有 $x\in\operatorname{cl}(D\cup\{y\})$ 且 $y\in\operatorname{cl}(D\cup\{x\})$，违反反交换。两组 $\{e_1,e_2\}$、$\{e_1,e_1+e_2\}$ 都线性张成平面，而任取一组的单元素真子集只张成一条直线，在 $M$ 中不能生成全部点。因此两组都是整个 $M$ 的包含极小生成集，且互不相同。

</div>

<div data-mb-solution="ch44-ex04-answer" data-mb-for="ch44-ex04">

**44.4** 运算只会补点，所以扩张；若输入增大，触发补齐 $\{a,b\}$ 的条件不会取消，所以单调；第一次触发后两点已齐，不触发时再次应用也不会触发，故幂等。闭集只有 $\varnothing,\{c\},\{a,b\},\{a,b,c\}$。其中 $\varnothing\prec\{a,b\}$，两者差两个点，因为两个单点 $\{a\}$、$\{b\}$ 都不闭。以空集为背景时，$a$ 可由 $b$ 生成，$b$ 也可由 $a$ 生成，恰给出反交换失败。

</div>

<div data-mb-solution="ch44-ex05-answer" data-mb-for="ch44-ex05">

**44.5** 每次删除都由条件保证仍生成 $C$，且底集有限，所以过程会在某个生成集 $A'$ 停止。若 $A'$ 有一个仍能生成 $C$ 的真子集 $B$，取 $x\in A'\setminus B$，则 $B\subseteq A'\setminus\{x\}$，由单调性去掉 $x$ 也应能生成 $C$，与停止矛盾。故 $A'$ 极小；定理 44.2 表明在反交换下唯一可能是 $\operatorname{Ex}(C)$。上一题从 $\{a,b\}$ 出发，先删 $a$ 就留下 $\{b\}$，先删 $b$ 则留下 $\{a\}$，两种都已极小，故不再唯一。

</div>

## 第四十五章

<div data-mb-solution="ch45-ex01-answer" data-mb-for="ch45-ex01">

**45.1** 下集族含空集与全体，且对并封闭。任取一个非空下集，删去其中任一个极大元素，仍是下集：若某个保留元素在被删元素之上，就会违背被删元素的极大性。故是反拟阵。若排列每个前缀都是下集，则遇到某个元素时，它的严格前驱必都已出现；反过来，按偏序线性扩张排序时每个前缀都包含其中元素的全部前驱，故可行。闭集是下集的补，即上集，所以 $\operatorname{cl}(A)=\uparrow A$。

</div>

<div data-mb-solution="ch45-ex02-answer" data-mb-for="ch45-ex02">

**45.2** 允许选择的顶点必须沿根向外无断点，因此只有 $\varnothing,\{a\},\{a,b\},\{a,b,c\}$ 四个可行集。排除 $b$ 后，根分量只含 $r,a$，而 $c$ 没有别的路通到根。由 (45.1)，$\operatorname{cl}(\{b\})=\{b,c\}$。在这个闭集中，$\operatorname{cl}(\{c\})=\{c\}$，不能补回 $b$，所以 $b$ 是极点；而 $\operatorname{cl}(\{b\})$ 已经含 $c$，所以 $c$ 不是极点。

</div>

<div data-mb-solution="ch45-ex03-answer" data-mb-for="ch45-ex03">

**45.3** 开始可选 $a$ 或 $b$，由于 $w_b<w_a$，贪心先取 $b$。此时 $c$ 仍缺前提，只能再选 $a$，故贪心成本为 $w_a+w_b$。两个可行的二元集合是 $\{a,b\}$ 和 $\{a,c\}$，因为 $\{b,c\}$ 缺 $a$。最优成本为 $w_a+\min(w_b,w_c)$。所以当且仅当 $w_c<w_b$ 时贪心严格失效；相等时两套选择同价，$w_c>w_b$ 时贪心的选择是最优的。

</div>

<div data-mb-solution="ch45-ex04-answer" data-mb-for="ch45-ex04">

**45.4** 一个三角形顶点不在另外两个顶点与内部点的凸包中。例如用该顶点的重心坐标观测，它自身的坐标为一，另外两个顶点为零，内部点严格小于一，所以后面三点的任意凸组合都达不到一。故 $a,b,c$ 都是极点。内部点 $d$ 在三个顶点的凸包内，不是极点。所以 $C_*=\{d\}$；区间 $[C_*,C]$ 正由 $\{d\}\cup S$（$S\subseteq\{a,b,c\}$）组成，是八元素布尔格。每个版本都是把未选的极点分别删除后取交所得，闭性不依赖其他极点是否保留；这只是在固定 $C_*$ 的这个区间中的独立选择。

</div>

<div data-mb-solution="ch45-ex05-answer" data-mb-for="ch45-ex05">

**45.5** 同时排除 $a,b$，根变成孤立点，$c$ 也留在根分量之外，故 $\operatorname{cl}(\{a,b\})=\{a,b,c\}$。只排除 $c$ 时，$a,b$ 都还各自邻接根，故 $\operatorname{cl}(\{c\})=\{c\}$。对闭集 $M$，删 $a$ 后的补为 $\{a\}$，能直接接根，所以 $M\setminus\{a\}$ 闭；同理 $M\setminus\{b\}$ 闭。删 $c$ 后留下 $\{a,b\}$，其闭包又补回 $c$，因此 $c$ 不是极点。极点集为 $\{a,b\}$；$c$ 的两条通根路必须都截断才会随闭包被排除。

</div>

## 第四十六章

<div data-mb-solution="ch46-ex01-answer" data-mb-for="ch46-ex01">

**46.1** 非空且有上界的整数下集有最大元，故题目列出的确是全部下集。主下集乘积为 $D_a*D_b=D_{a+b}$，可直接用两个最大因子。$\top*D_b=\top$，因为每个整数 $z$ 都是 $(z-b)+b$；$\top*\bot=\bot$，因为没有点积可取。要使 $\{d+x:d\in D_a\}\subseteq D_b$，必须且只须 $a+x\le b$，所以 $D_a\backslash D_b=D_{b-a}$。$\top\backslash D_b=\bot$，因为任何固定的整数 $x$ 与所有整数相加仍无上界。$\bot\backslash D_b=\top$，因为没有左因子需要检验，条件为空真。这两个极端相反，关键在固定左输入是全部整数还是没有任何输入。

</div>

<div data-mb-solution="ch46-ex02-answer" data-mb-for="ch46-ex02">

**46.2** 对每个候选函数 $f$，都有 $c_0\circ f=c_0$，所以 $A\backslash A=P$。右余量 $A/A$ 检查的则是 $f\circ c_0$ 是否等于 $c_0$。对任何输入 $x\in\{0,1\}$，$c_0(x)=0$，所以这恰好检查**固定输入 $0$** 上 $f(0)=0$。全部四个自映射中，符合的是恒等函数和常值函数 $c_0$，于是 $A/A=\{\operatorname{id},c_0\}$。同一集合放在左右两侧，测试内容确实不同。

</div>

<div data-mb-solution="ch46-ex03-answer" data-mb-for="ch46-ex03">

**46.3** 取 $a=(1,0)$、$b=(0,1)$，有 $a\vee b=(1,1)$。$\downarrow a\cup\downarrow b$ 只含 $(0,0),a,b$，所以不等于含所有四个点的 $\downarrow(a\vee b)$。对一族 $A$ 中的元素，$x\in\bigcap_{a\in A}\downarrow a$ 当且仅当 $x\le a$ 对所有 $a\in A$ 成立，等价于 $x\le\bigwedge A$。故所有旧交均保持。空族时交集是全 $P$，而 $\bigwedge\varnothing$ 是 $(1,1)$，其主下集也为全 $P$。因此保交不意味着必须保并。

</div>

<div data-mb-solution="ch46-ex04-answer" data-mb-for="ch46-ex04">

**46.4** 映射 $f$ 保幺半群结构：$f(0)=\downarrow0$ 是下集乘法的单位，而且 $f(a+b)=\downarrow(-a-b)=(\downarrow(-a))*(\downarrow(-b))$。但 $0\le1$，却有 $f(1)=\downarrow(-1)\subsetneq f(0)$，所以不保序。假定有保并延拓 $\overline f$，则保二元并已经强迫它保序：若 $D\subseteq E$，$\overline f(D)\vee\overline f(E)=\overline f(D\cup E)=\overline f(E)$。取 $D=\downarrow0,E=\downarrow1$ 就要求 $f(0)\subseteq f(1)$，矛盾。所以单调性既是充分条件中会被用到的一步，也是保并延拓存在的必要条件。

</div>

<div data-mb-solution="ch46-ex05-answer" data-mb-for="ch46-ex05">

**46.5** 由 $|uv|=|u|+|v|$ 与 $|\varepsilon|=0$，这是单位与乘法同态；离散序使它自动单调。延拓为 $\overline f(L)=\bigcup_{w\in L}\downarrow|w|$。空语言给空下集；非空且词长有界时，最大词长 $m$ 确实出现，故像为 $\downarrow m$；词长无界时，每个固定的自然数都被某个词长压住，所以像是整个 $\mathbb N$。不同语言可能有相同最大词长，例如两个不同字母的单点语言都送到 $\downarrow1$，所以延拓不必单射。

</div>

## 第四十七章

<div data-mb-solution="ch47-ex01-answer" data-mb-for="ch47-ex01">

**47.1** 单位是 $4$，乘法显然单调。因 $c\le4$，有 $(ab)c=\max\{0,a+b+c-8\}$；换括号得同式，故结合。对任意 $x,b$，$ax\le b$ 等价于 $a+x-4\le b$，因为 $b\ge0$。加上 $0\le x\le4$，最大可用 $x$ 为 $\min\{4,4-a+b\}$，给出左余量；乘法交换，所以右余量同值。定理 47.2 于是给 $\downarrow2\odot\downarrow3=\downarrow1$，$(\downarrow2)\backslash(\downarrow1)=\downarrow3$。有限链的每个非空下集都是主下集，均已闭；唯一不闭的空下集经双界闭包变为 $\downarrow0$。所以完成后没有一个与原来最低点分开的额外空底元。

</div>

<div data-mb-solution="ch47-ex02-answer" data-mb-for="ch47-ex02">

**47.2** 单调、扩张、幂等都直接来自并入同一个集合。并且 $(A\cup C)\cap(B\cup C)=(A\cap B)\cup C$，所以 (47.1) 取等，确为乘法核。闭对象恰是包含 $C$ 的子集；它们的并为 $C\cup\bigcup_i A_i$（非空族时通常并已含 $C$），乘法为交，底元为 $C$，单位仍为 $S$。对闭的 $A,B$，条件 $A\cap X\subseteq B$ 等价于 $X\subseteq(S\setminus A)\cup B$。后一个集合含 $B$，于是也含 $C$，不必再取闭包；两侧余量同为这个集合。若 $C\ne\varnothing$，底元从空集变到 $C$，但单位只有在 $C=S$ 时才与底元重合。

</div>

<div data-mb-solution="ch47-ex03-answer" data-mb-for="ch47-ex03">

**47.3** 若 $x<1$，对每个 $e\in E$ 都有 $e<1$，故 $ex=0$；若 $x=1$，取 $e=a$ 就得到 $a>0$。所以 $E\backslash\{0\}=[0,1)$，计算用的是下集格本身的 (46.2)。该下集不是切割，因为其双界闭包含 $1$。在实数完备链的 MacNeille 切割中，每个切割是 $\downarrow b$，其中 $b$ 是原链中的某点。保留旧乘法后，可用的右因子恰是所有 $\downarrow b$（$b<1$），没有最大的一个：把任意 $b<1$ 换成 $(b+1)/2$ 就得到更大的可用因子。因此实际不存在该余量，绝不能把它强行定义为闭包后的全链。这与命题 47.1 不矛盾，因为这里的双界闭包没有满足乘法核条件。

</div>

<div data-mb-solution="ch47-ex04-answer" data-mb-for="ch47-ex04">

**47.4** 若 $k$ 是这样的闭包，固定 $D$ 及任意 $u\in D^u$。由 $D\subseteq\downarrow u$、单调性与固定主下集，$k(D)\subseteq k(\downarrow u)=\downarrow u$。交掉所有 $u$ 得 $k(D)\subseteq\gamma(D)$；若没有上界，右侧为全 $P$，同样成立。$\gamma$ 本身固定主下集，所以逐点最大。

但乘法核不是向下传递的性质。取有剩余的加法群 $P=\mathbb Q$，定义 $k$ 仅把 $D=\{q:q<0\}$ 改成 $\downarrow0$，其余下集原样不动。它扩张、幂等；单调性也成立，因为任何严格包含 $D$ 的下集必包含 $0$，从而含 $\downarrow0$。它固定所有主下集。令 $E=\downarrow1$，则 $D*E=\{q:q<1\}$（所有 $q<1$ 都可写成 $(q-1)+1$）；此下集不是 $D$，所以 $k(D*E)=\{q:q<1\}$。但 $k(D)*k(E)=\downarrow1$，包含 $1$，违反乘法核不等式。虽然 $k$ 逐点小于确为乘法核的 $\gamma$，它自己仍不相容。

</div>

<div data-mb-solution="ch47-ex05-answer" data-mb-for="ch47-ex05">

**47.5** 对实数 $x\in[0,1]$，令 $C_x=\{q\in P:q\le x\}$。其在 $P$ 中的上界是 $\{q\in P:q\ge x\}$，再取下界给 $C_x$；在 $0,1$ 端点也成立。反过来，切割都含 $0$，每个切割的实上确界 $x$ 存在，且按相同的有理上界计算得到 $C_x$。有理数的稠密性使 $x<y$ 时 $C_x\subsetneq C_y$，于是这是序同构。

对两个下集，逐点评估最小值给 $C_x*C_y=C_x\cap C_y$：最小值同时落在两边，反向让同一个 $q$ 与自己相乘即可。因此完成乘法是 $\min(x,y)$，单位为 $1$。左余量按 $\min(x,t)\le y$ 求最大 $t$；若 $x\le y$，它为 $1$，否则为 $y$。无论端点有理还是无理，这个论证都只使用完成后的顺序与最小值；若端点有理，两种结果仍有理，恰是已有主下集的余量。

</div>

## 第四十八章

<div data-mb-solution="ch48-ex01-answer" data-mb-for="ch48-ex01">

**48.1** 理想 $I$ 非空，若 $D$ 有限，则 $I$ 也是有限集。取 $a=\bigvee_{d\in I}d$；理想对有限并封闭，所以 $a\in I$。由下闭性 $\downarrow a\subseteq I$，而定义给 $I\subseteq\downarrow a$，故 $I=\downarrow a$。正向 $a\mapsto\downarrow a$，反向取理想最大元（即 $\bigvee I$）；二者互逆保序，且因此保所有格运算。有限性正用于让 $\bigvee I$ 由有限并封闭性保在 $I$ 内；一般理想允许没有最大元。

</div>

<div data-mb-solution="ch48-ex02-answer" data-mb-for="ch48-ex02">

**48.2** 两个理想分别是 $\{\varnothing,\{1\}\}$ 与 $\{\varnothing,\{2\}\}$。交为 $\{\varnothing\}$。集合并虽然向下闭，但含 $\{1\},\{2\}$ 却漏掉它们在 $D$ 中的并 $\{1,2\}$，故不是理想；在理想框架求并必须再加入这个并及其下方元素。所得理想为 $\downarrow\{1,2\}=\mathcal P(\{1,2\})$，正好是顶理想。

</div>

<div data-mb-solution="ch48-ex03-answer" data-mb-for="ch48-ex03">

**48.3** 若有限集 $K$ 包含于某个非空有向集族的并，为每个 $x\in K$ 选一个包含它的成员，用有向性把有限多个成员统一放进某一成员；空集由任一成员见证，也紧。若 $K$ 无限，就取 $K$ 的所有有限子集，按包含有向，集合并为 $K$ 而没有一个成员含 $K$。所以紧元恰是有限集。它们在二元交下闭合，但空交是 $\mathbb N$，不是紧元；相干定义要求包含空交，故不满足。

</div>

<div data-mb-solution="ch48-ex04-answer" data-mb-for="ch48-ex04">

**48.4** 固定目标元素 $e\subseteq B$。若 $e\in\widehat p(I)$，有 $a\in I$ 使 $e\subseteq a\cap B$，于是将 $e$ 当作 $A$ 子集时它由 $I$ 的下闭性落在 $I$ 中。反过来，若 $e\subseteq B$ 且 $e\in I$，式 (48.3) 可取见证 $a=e$，因为 $p(e)=e$。所以 $\widehat p(I)=I\cap\mathcal P(B)$；这里目标底元仍为 $\varnothing$，有限并由 $I$ 和 $\mathcal P(B)$ 共同封闭。

</div>

<div data-mb-solution="ch48-ex05-answer" data-mb-for="ch48-ex05">

**48.5** 设源链为 $0<u<1$。把 $0,u,1$ 分别送到 $\downarrow 0,J,D$，这三个像按链序上升，保有限非空最大和最小；源只有三个元素，任意非空子集都以自己的最大元求并，故也保任意非空并。两端像正确又使空并和空交保持。源中项 $u$ 紧，但 $J=\bigvee_{n\in\mathbb N_0}\downarrow n$ 是非空有向并、且 $J$ 不包含于任何其中一项，因此 $J$ 不紧。

</div>

## 第四十九章

<div data-mb-solution="ch49-ex01-answer" data-mb-for="ch49-ex01">

**49.1** 对 $\downarrow0$，见证只可取 $0$，而 $p(d)\le0$ 恰指 $d=0$ 或 $a$，故 $j_p(\downarrow0)=\downarrow a$。对 $\downarrow a$，见证 $0,a$ 的投影均为 $0$，所以 $j_p(\downarrow a)=\downarrow a$。对 $\downarrow1$ 可取见证 $1$，故 $j_p(\downarrow1)=\downarrow1$。固定点框架的底是 $\downarrow a$，因此原底紧元 $\downarrow0$ 与原中间紧元 $\downarrow a$ 被认成同一个商底元。

</div>

<div data-mb-solution="ch49-ex02-answer" data-mb-for="ch49-ex02">

**49.2** 若 $d\in j_p(I)$，则有 $a\in I$ 使 $d\cap B\subseteq a\cap B\subseteq a$，下闭性给 $d\cap B\in I$。反过来，若 $d\cap B\in I$，可取见证 $a=d\cap B$；它在 $B$ 内，故 $p(a)=d\cap B=p(d)$。于是得到所述集合。若 $I=\downarrow a$，只需 $d\cap B\subseteq a$，等价于 $d\subseteq a\cup(A\setminus B)$；对应主理想是 $\downarrow(a\cup(A\setminus B))$。

</div>

<div data-mb-solution="ch49-ex03-answer" data-mb-for="ch49-ex03">

**49.3** 对同一个 $I$ 和候选 $d$，若 $d\cap C\in I$，因 $B\subseteq C$ 有 $d\cap B\subseteq d\cap C$，所以 $d\cap B\in I$；这给 $j_C(I)\subseteq j_B(I)$。设 $t\in C\setminus B$，取 $I=\{\varnothing\}$，$d=\{t\}$。有 $d\cap B=\varnothing\in I$，但 $d\cap C=\{t\}\notin I$，给严格例。保留 $C$ 的比较限制较多，因此同余较小，核也把每个理想扩得较少。

</div>

<div data-mb-solution="ch49-ex04-answer" data-mb-for="ch49-ex04">

**49.4** 原框架的理想是有限主理想 $\downarrow n$（$n\in\mathbb N_0$）、$J$ 和 $D$；因为不含 $\infty$ 的下集若无界就已含全部自然数，若有界则有最大元。核只把 $J$ 推到 $D$，所以其固定点是 $\downarrow n$ 和 $D$。若固定点的非空有向并支配 $\downarrow n$，其中必有一项已支配它：否则当 $n>0$ 时各项都在 $\downarrow(n-1)$ 以下，$n=0$ 时根本不可能出现这种遗漏。故有限主理想仍紧。但 $D$ 在固定点中是全部 $\downarrow n$ 的并，而无任何一项为 $D$，故不紧。对恒等核，固定点仍包含 $J$，这份并只到 $J$，不能见证顶不紧；原顶 $\downarrow\infty$ 是主理想，本来就是紧元。

</div>

<div data-mb-solution="ch49-ex05-answer" data-mb-for="ch49-ex05">

**49.5** 对固定理想 $I$，它等于非空有向并 $\bigvee_{d\in I}\downarrow d$，其中有向性来自 $I$ 对有限并封闭。有限型给 $j_i(I)=\bigvee_{d\in I}j_i(\downarrow d)$（$i=1,2$），等式取在同一个原框架中。假设右边的逐项像相等，两边的值便相等。例 (49.5) 中恒等核与跳跃核在所有主理想（包括顶）上的取值都一样，然而在 $J$ 处不同；只让一个核不保有向并，就已经失去从主理想恢复核的保证。

</div>

## 第五十章

<div data-mb-solution="ch50-ex01-answer" data-mb-for="ch50-ex01">

**50.1** 长为零的游程给 $(u,u),(v,v),(w,w)$ 的布尔值 $1$；长为一的游程给 $(u,v),(v,w)$；长为二时只有 $u\to v\to w$，给 $(u,w)$。由于到 $w$ 之后没有出边、到 $v$ 之前也只有这条给定入口，图中不存在长为三或更长的游程。因此 $A^*$ 的非零项恰是上述六项。尤其是对角线这里表示在原地不动，不是断言原图已给三个自环。

</div>

<div data-mb-solution="ch50-ex02-answer" data-mb-for="ch50-ex02">

**50.2** 取 $B=L^\varnothing=I\vee A$。固定两端 $i\ne j$，有 $B_{ij}=\varnothing$、$B_{ik}=\{a\}$、$B_{kj}=\{c\}$，以及 $B_{kk}=\{\epsilon,b\}$，其中 $\epsilon$ 是空串。其星为 $\{b^m:m\ge0\}$，故结果是 $\{ab^mc:m\ge0\}$。若先拼首尾得到 $ac$ 再接 $b^*$，就会允许 $acb$，但图上到 $j$ 后没有 $b$ 自环；同时漏掉真正存在的 $abc$。这说明加括号可以，换因子位置不可以。

</div>

<div data-mb-solution="ch50-ex03-answer" data-mb-for="ch50-ex03">

**50.3** 直接游程给 $B_{kj}=\{c\}$，消元式再并上 $B_{kk}(B_{kk})^*B_{kj}$，其中 $B_{kk}=\{\epsilon,b\}$。两项合计还是 $\{b^mc:m\ge0\}$。从 $k$ 出发时第一次访问 $k$ 就在起点本身，故首段可以取空的 $k$ 到 $k$ 游程，标签 $\epsilon$ 保持后面串接不变；例如走一圈 $b$ 再去 $j$ 时，可把 $b$ 全放进第一次与最后一次访问之中的回路段。若此前强制首段非空，就不能准确表达这一分段，而不是说最终公式不能另把同一游程重复表出。

</div>

<div data-mb-solution="ch50-ex04-answer" data-mb-for="ch50-ex04">

**50.4** $IX=X$，所以方程等价于 $X=B\vee X$，即逐项 $B\le X$。故所有覆盖 $B$ 中非零项的布尔矩阵都是解，最小的正是 $B$。另一方面 $I^*=I$，命题所给的 $A^*B$ 确实等于 $B$。若 $B$ 不是全为 $1$ 的矩阵，就能把某个原来为零的条目改成 $1$ 而仍是解，说明最小性不等于唯一性；例如 $B$ 为零矩阵时每个布尔矩阵都是解。

</div>

<div data-mb-solution="ch50-ex05-answer" data-mb-for="ch50-ex05">

**50.5** 在 $B=I\vee A$ 中，$B_{kk}$ 取 $0$ 而非 $1$，因为允许在 $k$ 停着完成零长游程。这个标量的星仍是数值 $0$。对固定 $i,j$，式 (50.3) 在 min-plus 下给 $\min\{6,2+0+3\}=5$，由 $i\to k\to j$ 达到。若真绕一次自环，代价变为 $2+1+3=6$，绕更多圈只会更高，所以自环虽存在，却无需为这条最优路径支付代价。

</div>

## 第五十一章

<div data-mb-solution="ch51-ex01-answer" data-mb-for="ch51-ex01">

**51.1** 三点都在相关集里。取 $h(s)=0,h(u)=2,h(t)=1$，三条边分别检查
$$
 h(u)-h(s)=2\le2,\qquad h(t)-h(u)=-1\le-1,\qquad
 h(t)-h(s)=1\le4 .
$$
所以任意从 $s$ 到 $t$ 的游程代价至少为 $1$。选择游程 $s\to u\to t$，其代价 $2-1=1=h(t)$，恰好达到下界；负边没有让这个问题落到无下界情形。

</div>

<div data-mb-solution="ch51-ex02-answer" data-mb-for="ch51-ex02">

**51.2** 对 $(s,t)$，虽然 $u$ 从 $s$ 可达，$u$ 除自环外没有出路，不能到 $t$，所以 $R_{s,t}=\{s,t\}$。唯一从 $s$ 到 $t$ 的路径为给定边，最小代价 $7$。对 $(s,u)$，有 $R_{s,u}=\{s,u\}$，此时负自环处在相关诱导图里。走 $s\to u$ 之后可在 $u$ 绕 $m$ 圈，代价 $-m$，可取任意小，故 $d(s,u)=-\infty$。差异来自终点所要求的出口，不是图中是否看得见同一个环。

</div>

<div data-mb-solution="ch51-ex03-answer" data-mb-for="ch51-ex03">

**51.3** 入口为 $s\to u$，权 $2$；环为 $u\to v\to u$，权 $-4+1=-3$；出口为 $u\to t$，权 $6$。三段能以同一个 $u$ 连接，从入口到出口之间可插入任意多个完整环。于是绕 $m$ 圈得到 $2+m(-3)+6=8-3m$。因 $m$ 可以任意大，式 (51.1) 的集合在下方无界，给出的三段就是可逐边核验的证书。

</div>

<div data-mb-solution="ch51-ex04-answer" data-mb-for="ch51-ex04">

**51.4** 取 $S=\{s\}$。它含起点且不含终点；给定两条边都以 $u$ 为起点，因此没有任何从 $S$ 向外的边。任一从 $s$ 开始的游程，若有第一次离开 $S$，一定在某个 $S$ 内的点使用一条向外的边，矛盾。边 $u\to s$ 的方向从外到内，不能从已经在 $S$ 中的起点借它离开，所以完全不影响证书。故该查询的下确界为 $+\infty$。

</div>

<div data-mb-solution="ch51-ex05-answer" data-mb-for="ch51-ex05">

**51.5** 空游程始终允许，故 $d(s,s)\le0$，不可能为 $+\infty$。若某个负环从 $s$ 可达且又能回到 $s$，它在 $R_{s,s}$ 中，绕任意多圈后仍可返回，给 $-\infty$。若所有能从 $s$ 到达的负环都无法回到 $s$，相关诱导图没有负环；从 $s$ 回 $s$ 的闭游程可不断删去非负环，终得零代价的空游程，故原来代价都非负，最小就是 $0$。只知能去环，不足以让这次往返无下界。

</div>

## 第五十二章

<div data-mb-solution="ch52-ex01-answer" data-mb-for="ch52-ex01">

**52.1** 仅有两个真滤子 $F_0=\{1\}$ 和 $F_1=\{a,1\}$。在链上并就是两者中较大者，所以两个滤子都素；它们满足 $F_0\subsetneq F_1$。素滤子偏序的全部上集是 $\varnothing,\{F_1\},\{F_0,F_1\}$，分别等于 $\widehat 0,\widehat a,\widehat 1$，无新增元素。中间集合必须取较大的那个素滤子；若把包含序反过来，就会错误地把 $\{F_0\}$ 当作有界格表示中的中元素。

</div>

<div data-mb-solution="ch52-ex02-answer" data-mb-for="ch52-ex02">

**52.2** 有限布尔格的每个元素是其下方原子的并：若还余下非零差额，有限性让差额之下有一个原子，矛盾。把 $1$ 如此写成有限并；素滤子至少取一个原子，又不能取两个不同原子，因为它们的交为 $0$。取到原子 $p$ 的滤子包含 $\uparrow p$；对任意成员 $b$，$p\wedge b$ 在滤子内而不为零，由原子性等于 $p$，故 $b\ge p$。因此滤子就是 $\uparrow p$，并且各不同原子的滤子不可比。任取素滤子子集，取对应原子的有限并，其像就是该子集，故没有添加元素。

</div>

<div data-mb-solution="ch52-ex03-answer" data-mb-for="ch52-ex03">

**52.3** $F_\infty$ 含所有余有限集，所以满足每一条余单点条件，从不被排除。对自然数点 $F_n$，恰是第 $n$ 个条件不满足，因为 $\mathbb N\setminus\{n\}$ 不含 $n$；因此共同交只剩 $F_\infty$。若不要求第 $r$ 项，其它所有余单点集都含 $r$，故 $F_r$ 也满足。其余 $F_n$ 仍因各自条件在清单里而被排除，所以恰好是 $\{F_r,F_\infty\}$。这里删的是一条输入条件，不是从素滤子空间删掉一个点。

</div>

<div data-mb-solution="ch52-ex04-answer" data-mb-for="ch52-ex04">

**52.4** 这个格有 $\varnothing,\{a\},\{b\},\{a,b\},P$ 五元。任何真滤子都由其最小元素生成；生成元若为 $\{a,b\}$，虽含 $\{a\}\cup\{b\}$，却不含任何一项，故不素。其它非空候选 $P,\{a\},\{b\}$ 生成的滤子分别恰取含 $p,a,b$ 的上集，记为 $F_p,F_a,F_b$，它们按点检查并，故素。所求上集等于 $\widehat{\{a,b\}}$，因而本身既为单项交又是单项并；作为开的另一种写法是 $\widehat{\{a\}}\cup\widehat{\{b\}}$。它恰排除不能接受任一单点上集的 $F_p$。

</div>

<div data-mb-solution="ch52-ex05-answer" data-mb-for="ch52-ex05">

**52.5** $n$ 个余单点条件的交为空，故由全体 $S$ 和空 $T$ 得证据 $\bigwedge S=0\le0$。若只取真子集 $S_0$，就有某个 $r$ 的余单点条件没取；所有已取条件都含 $r$，所以其交非空并且 $\bigwedge S_0\not\le0$。又因为 $T$ 为空，上方不可能另选非空条件遮住这个反例。故最少恰需 $n$ 条下方条件，令 $n$ 增大便没有通用有限大小上界。紧致性保证每次有有限证据，不保证各次证据的尺寸一致。

</div>

## 第五十三章

<div data-mb-solution="ch53-ex01-answer" data-mb-for="ch53-ex01">

**53.1** 对恒等算子，$F R_{\mathrm{id}} G$ 等价于“$G$ 的每个元素也在 $F$”，即 $G\subseteq F$。若 $F$ 在扩张输出中，则有 $G\in U$ 且 $G\subseteq F$，由 $U$ 上闭可知 $F\in U$。反过来若 $F\in U$，取 $G=F$ 就是见证。因此输出恰是 $U$。当素滤子序确有严格可比点时，关系比对角大，但上集已经吸收向上的传播；判断扩张不能只用关系有没有额外箭头。

</div>

<div data-mb-solution="ch53-ex02-answer" data-mb-for="ch53-ex02">

**53.2** 零算子显然保零与并。第二个算子也保零；只要 $a,b$ 中至少一个非零，$a\vee b$ 就非零，而全零才给并为零，所以保持二元并。素滤子总含 $1$ 且不含 $0$：对此零算子不可能有 $F R_d G$，输出一律空；对第二个算子，任取 $a\in G$ 都非零，故其像 $1$ 属 $F$，关系是 $X\times X$。于是后者在空输入给空输出，在任意非空输入都给整个 $X$。正好是见证的存在性，而不是输入上集的个别元素数量，决定它有没有输出。

</div>

<div data-mb-solution="ch53-ex03-answer" data-mb-for="ch53-ex03">

**53.3** 素滤子为 $F_0=\{1\}$ 和 $F_1=\{a,1\}$。任何目标 $G$ 都含 $1$，其算子值 $a$ 必须进起点的滤子，所以起点只能是 $F_1$。目标取 $F_0$ 时只有这一项要求，成立；目标取 $F_1$ 时还要求 $d(a)=0\in F_1$，不可能。因此关系仅有 $(F_1,F_0)$。$U=\widehat a=\{F_1\}$ 没有可用的目标，输出空；$U=X$ 含 $F_0$，输出恰为 $\{F_1\}$。这也分别等于 $\widehat{d(a)}$ 和 $\widehat{d(1)}$。

</div>

<div data-mb-solution="ch53-ex04-answer" data-mb-for="ch53-ex04">

**53.4** $d(0)=d(a)=0$，再作用仍为零；而 $d(1)=a$，再作用也为零，故 $d\circ d$ 是零算子，关系为空。一段 $R_d$ 只可从 $F_1$ 到 $F_0$；若要再接一段，中间只能是 $F_0$，但以 $F_0$ 为起点无箭头。因此没有可拼的两段，也不可能通过把中间换为 $F_1$ 产生一个自环，因为前段根本不以 $F_1$ 为终点。两种算法均给空关系及恒空扩张。

</div>

<div data-mb-solution="ch53-ex05-answer" data-mb-for="ch53-ex05">

**53.5** 设 $D'(U)=X$ 当 $U$ 含某个 $F_n$，否则 $D'(U)=\varnothing$。任意并含某个 $F_n$ 当且仅当其中一项含它，所以此映射保任意并。原格的非空成员总含某个自然数，因而其像都含一个 $F_n$；空元的像为空。故 $D'$ 在这些像上的值与 $d^\sigma$ 一致。可是 $\{F_\infty\}$ 不含自然数点，$D'$ 给空，而 (53.1) 中 $R_d$ 是全关系，$d^\sigma$ 给 $X$。此单点正是某批原格元的交形成的闭元；$D'$ 没有被要求按 (53.2) 处理这个新闭元，所以并不反驳公式对典范扩张的刻画。

</div>

## 第五十四章

<div data-mb-solution="ch54-ex01-answer" data-mb-for="ch54-ex01">

**54.1** 记两点为 $a,b$。半径为 $1$ 时，各自的实际闭球都含自己也含另一个点，所以两个集合都是 $X=\{a,b\}$，双向包含。但由形式次序，$(a,1)\le(b,1)$ 会要求 $d(a,b)=1\le1-1=0$，明显不成立，反向同理。实际球把中心和半径当成生成点集的资料，点集生成后可以忘掉它们；形式球把这两项保留下来，不允许只凭点集相等就相互精化。

</div>

<div data-mb-solution="ch54-ex02-answer" data-mb-for="ch54-ex02">

**54.2** 相邻项的中心距是 $1/n-1/(n+1)$，恰好等于半径差，故 $p_n\le p_{n+1}$，无严格余量。中心趋零、半径下确界也为零，定理给上确界 $(0,0)$。也可以直接验证每项到 $(0,0)$ 的距离恰等于它的半径，而任何上界的半径都不大于所有 $1/n$，只能为零；它的中心须离 $1/n$ 距离不超过 $1/n$，故只能是零。精化链的上确界存在并不要求每一步都用严格小于。

</div>

<div data-mb-solution="ch54-ex03-answer" data-mb-for="ch54-ex03">

**54.3** 逐层取二进制下端点时，$x_{n+1}-x_n$ 只能为 $0$ 或 $2^{-(n+1)}$；而半径缩减恰是 $2^{-n}-2^{-(n+1)}=2^{-(n+1)}$，所以成链。若上界 $(q,s)$ 存在，半径 $s\le2^{-n}$ 对所有 $n$ 成立，故 $s=0$，且 $|q-x_n|\le2^{-n}$。在实数中通过 $x_n\to\sqrt2$ 得 $q=\sqrt2$，与 $q\in\mathbb Q$ 矛盾。所以连一个有理形式球上界也没有，这不是仅仅“最小上界没有找到”。

</div>

<div data-mb-solution="ch54-ex04-answer" data-mb-for="ch54-ex04">

**54.4** 所有项中心相同，半径下确界为 $1$，所以 $(x,1)$ 是上确界。直接看，它在每项之上；若 $(y,s)$ 是任何上界，则 $d(x,y)\le 1+1/n-s$ 对每个 $n$ 成立，取极限便得到 $(x,1)\le(y,s)$。该上确界不是极大元，因为 $(x,1/2)$ 严格在其上。由 Cauchy 序列取得的特殊链刻意让半径趋于零，所以会给一个实际的零半径点；一般有向族并不满足这个额外条件。

</div>

<div data-mb-solution="ch54-ex05-answer" data-mb-for="ch54-ex05">

**54.5** 任给 $(x,r),(y,s)\in D$，两余量 $r-|x|,s-|y|$ 都正，取足够小的正 $q$ 不超过其中任一个，则 $(0,q)\in D$ 且在两项之上。半径相同中心不同的 $(\pm1/4,1/2)$ 给不可比的两项。族含半径任意小的同中心球，上确界是 $(0,0)$（所有项也确在其下）。若改用 $\le$，两项 $(1/2,1/2),(-1/2,1/2)$ 的任一上界 $(z,q)$ 都须满足 $1\le|1/2-z|+|-1/2-z|\le1-2q$，迫使 $q=0$，而这被新族排除，所以它不再有向。

</div>

## 第五十五章

<div data-mb-solution="ch55-ex01-answer" data-mb-for="ch55-ex01">

**55.1** 对第一个 $u=(0,1)$，中心距 $1$ 等于半径差 $1$，所以 $u\le(1,0)$ 但不强低于。链 $(1,1/n)$ 的上确界是 $(1,0)$，对任何有限 $n$，第一个 $u$ 要被链项支配必须有 $1\le1-1/n$，不可能。对第二个 $(0,3/2)$，中心距严格小于半径差 $3/2$，故既普通低于又强低于。确实，对这个同中心链，取 $n>2$ 就能留下正余量，更一般的有向逼近也由定理 55.1 保证最终给出见证。

</div>

<div data-mb-solution="ch55-ex02-answer" data-mb-for="ch55-ex02">

**55.2** 可选 $(z,q)=(3/2,1/4)$。第一段要比的是 $|0-3/2|=3/2$ 与 $2-1/4=7/4$，前者不大于后者，故 $u\le(z,q)$。第二段要严格比较 $|3/2-\sqrt2|$ 与 $1/4-0$。由 $(5/4)^2<2<(3/2)^2$ 有 $5/4<\sqrt2<3/2$，故距离严格小于 $1/4$，得 $(z,q)\ll v$。选到有理中心还不够，半径要同时落在两次比较给的区间内，此处两端均已显式检查。

</div>

<div data-mb-solution="ch55-ex03-answer" data-mb-for="ch55-ex03">

**55.3** 任取非空 Scott 开集 $O$，其中有 $(x,r)$。次序给 $(x,r)\le(x,0)$，所以 $O$ 的上闭性让零半径点 $(x,0)$ 落在 $O$；故每个非空开集都与零半径子空间相交，后者稠密。当 $X$ 非空，任给一个 $x$ 和正半径 $r$，有 $(x,r)<(x,0)$；零半径子空间含上点而不含下点，不是下集。Scott 闭集必为下集（因为补集上闭），因此它不是 Scott 闭集。

</div>

<div data-mb-solution="ch55-ex04-answer" data-mb-for="ch55-ex04">

**55.4** 原来 $(0,1)\le(1,0)$，但保持半径的候选映射给 $(0,1)$ 与 $(2,0)$，中心距 $2$ 已超过半径差 $1$，所以不单调。若中心和半径同时乘 $2$，(54.1) 的两侧都乘 $2$，次序得到保持。任一有向族的半径下确界随之乘 $2$，一列趋近下确界的代表的中心亦随之乘 $2$ 并收敛到相应极限。由上确界公式，先取上确界再映射和先映射再取上确界相同。

</div>

<div data-mb-solution="ch55-ex05-answer" data-mb-for="ch55-ex05">

**55.5** $(0,1)$ 属于该开集的原像，因为中心是 $0$；并且 $(0,1)\le(3/4,0)$，因 $3/4\le1$。但 $(3/4,0)$ 的中心不在 $(-1/2,1/2)$，故这个原像不是上集，不能是 Scott 开集。零半径子空间的同胚只在限制域 $X_0$ 上成立；上述反例用的是一个正半径下点和它的零半径精化，所展示的跨半径上闭性不构成零半径子空间上的条件。

</div>

## 第五十六章

<div data-mb-solution="ch56-ex01-answer" data-mb-for="ch56-ex01">

**56.1** 在反链中，任意 $a\le b$ 当且仅当 $a=b$。因此 $A\preceq_{\mathrm H}B$ 恰是 $A\subseteq B$，$A\preceq_{\mathrm S}B$ 恰是 $B\subseteq A$，两者同时成立恰是 $A=B$。不同备选集合在 Egli–Milner 商中就是不同类，且它们仍不可比。若有共同上界，就会要求两者各自都等于上界，矛盾；然而 $[A\cup B]$ 永远可以作为另一组备选存在。形成一个包含两边的集合，与在这个商的偏序中成为上界，完全是不同的要求。

</div>

<div data-mb-solution="ch56-ex02-answer" data-mb-for="ch56-ex02">

**56.2** 在链上，拿 $\max A$ 发出 Hoare 挑战，能响应必有 $\max A\le\max B$；反之若这条不等式成立，$\max B$ 可响应来自 $A$ 的任意点。Smyth 拿 $\min B$ 发出挑战，能响应必有 $\min A\le\min B$，而这条不等式反过来使 $\min A$ 能响应每个 $B$ 点。两给定集合最大值均为 $2$、最小值均为 $0$，所以在两种预序中都互相比较，Egli–Milner 商同类。数字 $1$ 是否直接列在备选中不影响该商的读数。

</div>

<div data-mb-solution="ch56-ex03-answer" data-mb-for="ch56-ex03">

**56.3** 用最小、最大两列分别比较，三个集合的数对为 $(0,0),(0,1),(1,1)$，逐坐标形成严格链。两个单点类已有较小的 $[\{0\}]$ 为下确界、较大的 $[\{1\}]$ 为上确界，但备选运算给的是中间点 $[\{0,1\}]$。结合和幂等只规定把哪几个备选合在一起、以及重复项能否消去，没有规定它必须对每个参数给出一个外部序的上界或下界。这里三者严格不同，正是区分两种结构的例子。

</div>

<div data-mb-solution="ch56-ex04-answer" data-mb-for="ch56-ex04">

**56.4** 对 Hoare，给 $h[A]$ 中某点挑一份 $a\in A$ 作原像，再选 $b\in B$ 满足 $a\le b$；单调性得 $h(a)\le h(b)$。Smyth 则从 $h[B]$ 挑 $b\in B$ 作原像并用另一方向的覆盖。两论证均允许不同选择共用见证，因此无需在像中保留重数。双向同时适用时也保 Egli–Milner；各预序上的互相比关系由此保留，所以在商上有定义。最后 $h[A\cup B]=h[A]\cup h[B]$，立即得到保持 $\oplus$。

</div>

<div data-mb-solution="ch56-ex05-answer" data-mb-for="ch56-ex05">

**56.5** $a,b$ 彼此不可比，不能把 $\bot$ 或 $\top$ 夹在这两个点之间，故 $\operatorname{co}(\{a,b\})=\{a,b\}$；而 $\bot\le x\le\top$ 对四点均成立，所以 $\operatorname{co}(\{\bot,\top\})=P$。令 $A=\{a,b\}$、$B=\{\bot,\top\}$。从 $A$ 到 $B$，$\top$ 可响应每个旧点，Hoare 成立，但 $\bot$ 没有旧下方来源，Smyth 失败。反向从 $B$ 到 $A$，$\bot$ 可响应每个新点，Smyth 成立，但 $\top$ 没有新上方去处，Hoare 失败。因此两个商类不可比，虽它们的序凸包按集合包含可比。

</div>

## 第五十七章

<div data-mb-solution="ch57-ex01-answer" data-mb-for="ch57-ex01">

**57.1** 配对表为 $E=\{(0,1),(0,2),(1,1),(1,2)\}$。左投影的两点分别出现两遍，右投影的两点也分别出现两遍。折叠时可按配对顺序列出 $h(0),h(0),h(1),h(1)$ 与 $h(1),h(2),h(1),h(2)$ 逐项比较；每个比较都由单调性给出。在两侧再用交换与幂等将同一项的重复出现收成一次，所得就是原来两组有限备选的读数。匹配无需做成一一对应，覆盖全部的两向条件已足够。

</div>

<div data-mb-solution="ch57-ex02-answer" data-mb-for="ch57-ex02">

**57.2** 取 $L=\{[\{a\}],[\{b\}]\}$。该商的序就是相等，所以任一集合都下闭；但两个不同成员没有共同上界，故 $L$ 不有向。计算时分别从两个 $L$ 参数选出 $[\{a\}]$ 与 $[\{b\}]$，其备选并为 $[\{a,b\}]$，不在 $L$ 中。于是虽然仍写得出形式上的合并公式，却不满足 $L\widehat\oplus L=L$。在证明另一方向的包含时，确实需要能在同一个理想内找同时压住两见证的 $c$，而非仅使用下闭性。

</div>

<div data-mb-solution="ch57-ex03-answer" data-mb-for="ch57-ex03">

**57.3** 若 $\downarrow a$ 包含于一族理想的有向并，则 $a$ 已在其中某个理想内，因下闭性整个 $\downarrow a$ 已在那里，故主理想紧。反之，$I$ 是内部各 $\downarrow a$（$a\in I$）的有向并；若 $I$ 紧，则 $I\subseteq\downarrow a$ 对某个 $a\in I$ 成立，另一包含由下闭性给出。若 $S$ 有限，任一非空有向子集可顺次将其所有有限成员两两取共同上界，最后得到该集合的一个最大点。对于理想它恰生成整个理想，所以没有新的非主理想。

</div>

<div data-mb-solution="ch57-ex04-answer" data-mb-for="ch57-ex04">

**57.4** 两坐标各自都取到 $1$，所以先取上确界得到 $(1,1)$，再取最小得 $1$；逐点计算时两次最小值均为 $0$，其上确界为 $0$。差别是两个积序点没有被该族中的第三个点共同界住，故不是有向族。虽然分开看每个坐标值族都是链，贡献两个 $1$ 的却是两个不同阶段。联合 Scott 连续要求积中族有向，才能把不同阶段选出的两侧值移动到同一阶段；这个例子刻意不提供这个条件。

</div>

<div data-mb-solution="ch57-ex05-answer" data-mb-for="ch57-ex05">

**57.5** 不妨取 $[\{0,\omega\}]$。它小于等于 $[\{\omega\}]$：两个来源都不超过 $\omega$，唯一目标也至少有来源 $\omega$。但对任意有限 $n$，来源 $\omega$ 无法被唯一目标 $n$ 响应，所以它不在 $\downarrow[\{n\}]$。左边的主理想族按 $n$ 增长，因为 $[\{n\}]\le[\{n+1\}]$；因此并集非空且下闭。若两元素分别在两个主理想，较大编号对应的主理想包含两者，且自己的生成元给共同上界，故该并集有向，仍是个理想。

</div>

## 第五十八章

<div data-mb-solution="ch58-ex01-answer" data-mb-for="ch58-ex01">

**58.1** 第一条为 $(0,0),(0,1),(0,2),(0,3),(1,3),(2,3)$，其拐角为 $(0,3)$，在从纵走到横走时只记一次。第二条为 $(1,0),(1,1),(1,2),(2,2)$，第三条为 $(2,0),(2,1)$。三条分别含 $6,4,2$ 个点；端点秩对分别是 $(0,5),(1,4),(2,3)$，每对之和都为 $5$。前两条覆盖已挖去的顶边与左边，第三条只处理最内的一行，因而没有把此前任一个拐角重新计入。

</div>

<div data-mb-solution="ch58-ex02-answer" data-mb-for="ch58-ex02">

**58.2** 若 $m=0$，只轮到 $r=0$；链为 $(0,0),(0,1),\ldots,(0,n)$，根本没有第二段需要增加第一坐标。这一条链有 $n+1$ 个点，端点秩为 $0,n$，已覆盖整个一维长方形。空族乘积按约定只有一个空元组，秩为零，所以也有 1 条链，含这个唯一点。这个零维情形是乘积构造的起点，不是没有任何点的空偏序，因此若继续同另一链相乘，会恢复另一链本身。

</div>

<div data-mb-solution="ch58-ex03-answer" data-mb-for="ch58-ex03">

**58.3** 两边参数 $2,4$，因此三条对称链的点数是 $7,5,3$。每条最多选两个点，否则该链已经给出三点链，所以总数至多 $2+2+2=6$。顶秩为六，取秩二和秩三这两个中间连续层；三条链从秩 $0,1,2$ 分别开始并到达 $6,5,4$，所以每条都与这两层各交一点。共有六个点，而且只占两个不同秩，不可能含严格递增的三点；因此上界是六。

</div>

<div data-mb-solution="ch58-ex04-answer" data-mb-for="ch58-ex04">

**58.4** 两链的局部边参数分别为 $7-2=5$ 与 $4-2=2$。交换矩形坐标后，对 $(2,5)$ 的矩形应用公式，局部端秩对是 $(0,7),(1,6),(2,5)$。回到原乘积，每个端点的秩都加 $2+2=4$，故真实端秩对为 $(4,11),(5,10),(6,9)$，点数分别为 $8,6,4$。它们的实际端秩和同为 $15$，与顶秩 $9+6$ 一致。只给一个端点加偏移会错失这项对称性，也不能恢复原秩层的计数。

</div>

<div data-mb-solution="ch58-ex05-answer" data-mb-for="ch58-ex05">

**58.5** 跳跃链的秩为 $0,2$，两个单点链都在秩 $1$；三链端秩和的确都为 $2$。但第一条不是饱和链，所以“中间层与每条链恰交一点”这一步失败。用这三条链仍可说反链至多每条取一点，给上界三；这个界不紧。实际上最低与最高点各和其他所有点可比，能和另一点并存的只可能是两个中级元素，它们确实不可比，所以最大为二。饱和性负责让一条链跨过中秩时不能跳过这一层。

</div>

## 第五十九章

<div data-mb-solution="ch59-ex01-answer" data-mb-for="ch59-ex01">

**59.1** 第 1 位的一无零可配，第 4 位的一弹出第 3 位，第 6 位的一弹出第 5 位，所以 $P=\{(3,4),(5,6)\}$，未配下标依次为 $1,2,7,8$。保持两对的位置和值，按未配一的数目从零到四列出 $00010100,10010100,11010100,11010110,11010111$。原串是第二个，只有第 1 位为未配一。每一步改变的都是下一未配槽，不改变任一已配括号，故列出的顺序确为这条链的覆盖次序。

</div>

<div data-mb-solution="ch59-ex02-answer" data-mb-for="ch59-ex02">

**59.2** 假设 $k$ 的零会等到 $\ell$ 的一才被配走，那么从遇到 $k$ 到遇到 $\ell$ 以前，$k$ 一直留在栈里。特别是在处理 $j$ 的那个时刻，$k$ 在更早压入的 $i$ 上面。如果还有别的未弹出零，也只可能使栈顶更晚；无论如何 $i$ 不在栈顶。扫描规则只能弹出栈顶，因而 $j$ 不可能与 $i$ 配对。这说明真正出现的弧不能交叉，并不排除某对完全嵌在另一对里面。

</div>

<div data-mb-solution="ch59-ex03-answer" data-mb-for="ch59-ex03">

**59.3** 可能起秩 $r$ 依次为 $0,1,2,3$。相邻二项系数差给链数 $1,5,9,5$，相应长度 $6-2r+1$ 依次为 $7,5,3,1$。因此总点数为 $1\cdot7+5\cdot5+9\cdot3+5\cdot1=64=2^6$；链数总计 $1+5+9+5=20$，也等于中级层大小 $\binom63$。最长的链只有一条，从全零至全一；在中级才开始的五条不能再变高，都是单点。

</div>

<div data-mb-solution="ch59-ex04-answer" data-mb-for="ch59-ex04">

**59.4** 扫 $010$ 时先将位置 1 的零压栈，位置 2 的一会把它弹出，故记录含 $(1,2)$，不再是空。空记录意味着任一一前面都不能留下一个尚未匹配的零；因此三个未配位置若全都保持未配，只能先写一再写零。按未配一的个数得到完整链 $000,100,110,111$。$010$ 虽与 $100$ 同秩，但它触发了一对新的匹配，是另一条链的元素，不能只凭所用的一的总数认定记录。

</div>

<div data-mb-solution="ch59-ex05-answer" data-mb-for="ch59-ex05">

**59.5** 先读第一位时，$10$ 先见未配一，后留一个未配零，因此配对为空，其链是 $00,10,11$。若改成先读第二位，同一原坐标字串的阅读序列变为 $01$；两位互配，未配位置全无，所以原字串 $10$ 在单点链中。换坐标顺序会换掉栈记录与链成员，但同时保持每个元素的秩，并相应交换两个中级元素在分解中的角色。每种顺序下仍是一条长三和一条长一的链，所以链数公式不变。

</div>

## 第六十章

<div data-mb-solution="ch60-ex01-answer" data-mb-for="ch60-ex01">

**60.1** 一条选定秩的链由相继加入的不交元素组确定。若 $T=\{t_1<\cdots<t_k\}$，组大小是 $t_1,t_2-t_1,\ldots,4-t_k$，故 $f_T$ 等于相应的多项系数 $4!/[t_1!(t_2-t_1)!\cdots(4-t_k)!]$；$T=\varnothing$ 直接计 $1$。三处单秩的 $f_T$ 分别为 $4,6,4$，每种双秩的 $f_T$ 都为 $12$，三秩为 $24$。所以 $h_{\varnothing}=1$，$h_{\{1\}},h_{\{2\}},h_{\{3\}}$ 为 $3,5,3$，$h_{\{1,2\}},h_{\{1,3\}},h_{\{2,3\}}$ 为 $3,5,3$，最后 $h_{\{1,2,3\}}=24-36+14-1=1$。八个计数的总和仍为 $24$。

</div>

<div data-mb-solution="ch60-ex02-answer" data-mb-for="ch60-ex02">

**60.2** 从空集到 $\{3\}$ 只加入 $3$；到 $\{2,3,5\}$ 要加入 $2,5$，取上升次序；最后到全集要加入 $1,4$，也取上升次序。全词是 $(3,2,5,1,4)$，在 $3>2$ 与 $5>1$ 处下降，下降集合 $\{1,3\}$ 正好对应保留的两个顶点。其他扩张若非同一条链，必在某个二元素空档反序加入。第一个改动空档的原词是那两个数的升序，在该处严格较小，即使后面的空档改变也不能翻转字典序。

</div>

<div data-mb-solution="ch60-ex03-answer" data-mb-for="ch60-ex03">

**60.3** 积的覆盖每次只走一个坐标的一条覆盖边，否则在两坐标同时增大时可先改变其中一个，或可在某一坐标中插入中间点。给第一坐标边标 $(0,a)$，第二坐标边标 $(1,b)$，按字典序比较。每条链按坐标投影并略去停顿后，都是分坐标的饱和链，故词内互异。严格上升要求第一坐标全部先走，各坐标采用各自唯一上升链；这也给字典序最先的全词：凡提前走第二坐标立刻较大，留在同一坐标则由各自的字典序条件比较。下降链要求第二坐标完全走完再走第一坐标，各坐标独立选下降链；若某坐标区间是单点就取唯一空步。符号的指数是两坐标相对秩差之和，所以计数公式给出两个 Möbius 数之积。

</div>

<div data-mb-solution="ch60-ex04-answer" data-mb-for="ch60-ex04">

**60.4** 面数依次为 $f_{\varnothing}=1$、$f_{\{a\}}=p$、$f_{\{b\}}=q$、$f_{\{a,b\}}=s$，故 $h_{\{a,b\}}=s-p-q+1$。保留偏序的 Möbius 数为 $p+q-s-1$。另从递推看，秩 $a$ 的点每个贡献 $-1$；秩 $b$ 的点 $y$ 若上方端点之前有 $d_y$ 个秩 $a$ 点在它下方，则 $\mu(u,y)=d_y-1$。这里具体的 $d_y$ 数的是到这个固定 $y$ 的比较对，因此 $\sum_y d_y=s$。在顶点处递推得相同答案。下降集合计数不可能为负，故 $s\ge p+q-1$，另有显然上界 $s\le pq$；下界只在给定标号假设下从此法推出。

</div>

<div data-mb-solution="ch60-ex05-answer" data-mb-for="ch60-ex05">

**60.5** 终点秩标号令所有饱和链的词都等于 $(1,2,3)$；每一条词自身数字互异但都上升，唯一上升条件落空。看短链 $S=\{\{1\}\}$，它在先加 $1$ 后加 $2,3$ 或先加 $1$ 后加 $3,2$ 的两条饱和链中都出现。任意把其中之一排在另一条前面，则后一条不可能是 $S$ 的首次出现；然而空下降集合总包含于 $S$，按命题的右侧条件会误判两条都首次出现。把边标改为加入的元素后，两个词变成 $123$ 和 $132$，第二条的下降位置是秩二，$S$ 没保留它，恰被正确排除。

</div>

## 第六十一章

<div data-mb-solution="ch61-ex01-answer" data-mb-for="ch61-ex01">

**61.1** 两组块首分别是 $\{1,3,5,7\}$ 和 $\{2,4,6\}$，常驻首号为 $1,2$。上升词为 $(3,4,5,6,7)$，依次让 $3$ 与 $1$、$4$ 与 $2$、$5$ 与当前首号 $1$、$6$ 与当前首号 $2$、$7$ 与当前首号 $1$ 合并。下降词 $(7,6,5,4,3)$ 的各步选择数分别为 $3,2,2,1,1$，乘积 $12$；例如处理首号 $5$ 时，其目标块中的 $1,3$ 都还存活，但不能选择另一组的 $2$。秩差 $7-2=5$ 给负号，区间的 Möbius 数是 $-12$。

</div>

<div data-mb-solution="ch61-ex02-answer" data-mb-for="ch61-ex02">

**61.2** 删 $5$ 可选 $1,2,3,4$；删 $2$ 只可并给 $1$；删 $4$ 时还活着的较小首号为 $1,3$；最后删 $3$ 必并给 $1$。链数为 $4\cdot1\cdot2\cdot1=8$。例如用 $e\mapsto t$ 表示把当前首号 $e$ 的块并入当前首号 $t$ 的块，两套选择分别是 $(5\mapsto1,2\mapsto1,4\mapsto3,3\mapsto1)$ 和 $(5\mapsto4,2\mapsto1,4\mapsto3,3\mapsto1)$。第一步后一个包含块 $\{1,5\}$、另一个包含块 $\{4,5\}$，存活首号却同样为 $\{1,2,3,4\}$，故区别已经不能从首号集合读出。此例展示了固定词所保留的是可选数，不是完整中间划分。

</div>

<div data-mb-solution="ch61-ex03-answer" data-mb-for="ch61-ex03">

**61.3** 当一个目标块当前有 $j$ 个块时，可任选无序的一对，合并给不同下一划分；以后步骤数只依赖剩下 $j-1$ 块的事实，不依赖其大小。固定目标块 $D$ 从 $k_D$ 块到一块有 $\prod_{j=2}^{k_D}\binom j2=k_D!(k_D-1)!/2^{k_D-1}$ 条链。全局一条链可还原各目标块的链及其交错次序，交错数为 $r!/\prod_D(k_D-1)!$。乘起来为 $r!2^{-r}\prod_D k_D!$，其中 $r=|\pi|-|\sigma|$。最细划分到 $1357\mid246$ 先各有 $18$ 和 $3$ 条，交错数 $\binom{5}{3}=10$，结果 $540$，远多于恰好下降的 $12$ 条。

</div>

<div data-mb-solution="ch61-ex04-answer" data-mb-for="ch61-ex04">

**61.4** 固定一个目标块 $D$。每个非根 $e\in M_D\setminus\{m_D\}$ 在删除时选一个仍存活且更小的 $t$，因此恰有一条外出边；首号严格递减排除了有向环，所有向下路径都终止于唯一没有外出边的 $m_D$。于是底层图连通并恰有 $k_D-1$ 边，是一棵树。反过来，给定这种树，按下降词处理 $e$ 时，树中给它的较小父点尚未删除，合并可行且在每一步都唯一指定。若允许边不降，如在 $\{1,2,3\}$ 中指定 $2\mapsto3\mapsto1$，$3$ 处理在 $2$ 之前，处理 $2$ 时已没有首号 $3$；这样的树不能表示下降链。

</div>

<div data-mb-solution="ch61-ex05-answer" data-mb-for="ch61-ex05">

**61.5** 固定目标块 $1358$，里面有原块 $18,3,5$；固定目标块 $2467$，里面有原块 $27,4,6$。两个自由组合的坐标都是三元素划分格，所以相对秩差为 $2+2=4$，而不是将两个目标块都当四个单点时所得的 $6$。两坐标特征多项式各为 $(t-1)(t-2)$：到任一中间状态的相对秩及其到顶的秩差按坐标求和，Möbius 数则按坐标相乘，因此特征多项式也相乘，得到 $(t-1)^2(t-2)^2$。常数项为 $4$，与下降计数 $(-1)^4(3-1)!(3-1)!=4$ 一致。

</div>

## 第六十二章

<div data-mb-solution="ch62-ex01-answer" data-mb-for="ch62-ex01">

**62.1** 由主上集差分，$p(1)=1/2$，$p(a)=3/4-1/2=1/4$，$p(b)=5/8-1/2=1/8$，而 $p(0)=1-7/8=1/8$。四值非负且和为一。两不可比较的非空上集就是 $\{a,1\},\{b,1\}$，对应模性等式左边为 $3/4+5/8=11/8$，右边为 $7/8+1/2=11/8$。其余上集成对比较时均嵌套，交、并就是两者自身，所以等式自动成立。全部质量与这些非负点概率的和相符，确实给出归一单调模估值。

</div>

<div data-mb-solution="ch62-ex02-answer" data-mb-for="ch62-ex02">

**62.2** 在反链上每个子集都是上集。所给函数显然对包含关系单调，空集取零、全集取一。但对两个不同点 $a,b$ 的单点上集，模性左边 $v(\{a\})+v(\{b\})=2$，右边 $v(\{a,b\})+v(\varnothing)=1$，并不相等。如果它来自概率，两点各自的质量都必须为一，总和应为二而非一，产生同样矛盾。由这个反例可见单调与归一只控制大小和端点，并不控制两个互不相交事件的加法关系。

</div>

<div data-mb-solution="ch62-ex03-answer" data-mb-for="ch62-ex03">

**62.3** 全部上集为 $\varnothing,\{2\},\{1,2\},\{0,1,2\}$；在 $\mu$ 下分别有 $0,1/4,1/2,1$ 的质量，在 $\nu$ 下分别有 $0,1/2,3/4,1$。逐项前者不大于后者，故 $\mu\preceq_{\mathrm{st}}\nu$。两个真上集中的不等式严格，故反向随机序不成立，这两份概率不同。链上所有非空上集都是主上集，所以这里直接比较三个尾部值就够；不应把这个便利推广到具有不可比较元素的一般偏序。

</div>

<div data-mb-solution="ch62-ex04-answer" data-mb-for="ch62-ex04">

**62.4** 函数分层为 $f=-2+3\mathbf1_{\{1,2\}}+2\mathbf1_{\{2\}}$。结合上题尾质量，$\mu$ 下期望为 $-2+3(1/2)+2(1/4)=0$，$\nu$ 下为 $-2+3(3/4)+2(1/2)=5/4$。差为 $5/4$，也等于 $3(3/4-1/2)+2(1/2-1/4)$，各项非负。虽然函数在零点取负值，但常数负二与总概率一相乘，在两边贡献完全相同，比较时抵消。因此期望测试不必额外要求单调函数非负。

</div>

<div data-mb-solution="ch62-ex05-answer" data-mb-for="ch62-ex05">

**62.5** 六个上集依次为 $\varnothing,\{1\},\{a,1\},\{b,1\},\{a,b,1\},P$。$\mu$ 的质量依次为 $(0,0,1/2,1/2,1,1)$，$\nu$ 的为 $(0,1/2,1/2,1/2,1/2,1)$。主上集四个均满足指定方向，但第五个上集给一大于半。取单调函数 $\mathbf1_{\{a,b,1\}}$，期望恰为这一对数值，所以反向不等式明确。单点指示函数未必单调（例如底点零的指示函数从底到顶反而下降）；若强行要求每个单点质量都不大于另一份，因为两侧和均为一，所有质量只可能逐点相等，会错误排除许多严格随机序可比较的不同分布。

</div>

## 第六十三章

<div data-mb-solution="ch63-ex01-answer" data-mb-for="ch63-ex01">

**63.1** 按点顺序 $0,1,2$ 排列行和列，可取
$$
\gamma=\begin{pmatrix}1/4&0&1/4\\0&1/4&0\\0&0&1/4\end{pmatrix}.
$$
各行和为 $(1/2,1/4,1/4)$，各列和为 $(1/4,1/4,1/2)$，与指定边际恰相同。所有非零位置均在对角或上三角中，因此只允许左点小于等于右点；各值非负、总和为一。于是这是一份完整单调耦合，无需断言它在全部耦合中唯一。由定理的必要性，它也直接证明两概率的随机序成立。

</div>

<div data-mb-solution="ch63-ex02-answer" data-mb-for="ch63-ex02">

**63.2** 取上集 $U=\uparrow a=\{a,1\}$，它包含左概率的唯一质量点，因此 $\mu(U)=1$；由于 $b$ 与 $a$ 不可比较，右概率的唯一质量点不在 $U$，故 $\nu(U)=0$。这份上集给严格反向的质量不等式，按定理 63.1 不可能存在单调耦合。直接看也是如此：左行 $a$ 的全部单位质量只能送到右 $a$ 或右顶点，而这两列的容量均为零。所给上集证书将该具体的分配失败概括成一条可独立核对的不等式。

</div>

<div data-mb-solution="ch63-ex03-answer" data-mb-for="ch63-ex03">

**63.3** 先置 $c_{0,a}=1/2$，使右 $a$ 已满；左 $a$ 只能向右 $a$ 或顶点送质量，但顶点无容量，于是左 $a$ 行被阻塞。右 $b$ 尚未满，而左底点原可向它送质量。取路径
$$
a_L\longrightarrow a_R\longrightarrow 0_L\longrightarrow b_R .
$$
中间反向边存在因为 $c_{0,a}>0$。取增广量 $1/2$，使 $c_{a,a}$ 加半、$c_{0,a}$ 减半、$c_{0,b}$ 加半，最终仅 $c_{a,a}=c_{0,b}=1/2$ 非零。两个有质量的左行、两个有容量的右列均已满，且所有非零位置保序。先前原拟分配并不是不可撤回的决定。

</div>

<div data-mb-solution="ch63-ex04-answer" data-mb-for="ch63-ex04">

**63.4** 第一表 $\gamma$ 的唯一非零项可取 $\gamma_{00}=\gamma_{01}=1/2$；第二表 $\delta$ 可取 $\delta_{01}=\delta_{12}=1/2$。两表的边际分别为 $\mu,\nu$ 和 $\nu,\lambda$，且均保序。中间点零和一的质量均为半，所以拼接得到
$$
\theta_{01}=(1/2)(1/2)/(1/2)=1/2,\qquad
\theta_{02}=(1/2)(1/2)/(1/2)=1/2,
$$
其余项零。由于中间点二的质量为零，第一表的列二、第二表的行二都为零，直接略去该指标即可，绝不能把它写成零除以零。所得表的左行零质量一，右列一、二各为半，且 $0\le1,2$，满足所需耦合。

</div>

<div data-mb-solution="ch63-ex05-answer" data-mb-for="ch63-ex05">

**63.5** 将所有质量乘二十。初始总分配为零，且每次增广的行余量、列余量和反向可撤质量都是正整数；取它们最小值至少增加一个整数单位。总分配永远不超过二十，故至多二十次成功调整。若低于二十却无增广路径，从未满行出发找全部可达左标签 $S$ 与可达右标签 $T$。所有允许正向边都会被搜索，因此 $T=\uparrow S$；所有可达列均满，且不可达行对可达列没有正质量（否则反向边使该行可达）。于是可达列的总容量等于可达行已经分配的质量，但严格小于可达行原容量。除以二十得到 $\nu(T)<\mu(S)\le\mu(T)$，这是对上集 $T$ 的严格反向比较，足以否定单调耦合而无需枚举所有配对表。

</div>

## 第六十四章

<div data-mb-solution="ch64-ex01-answer" data-mb-for="ch64-ex01">

**64.1** 全部开集是
$$
\varnothing,\quad\{b\},\quad\{c\},\quad\{b,c\},\quad\{a,b,c\}.
$$
凡含 $a$ 者须同时含 $b,c$，而任何不含 $a$ 的子集都为上集。最小开邻域分别是 $\uparrow a=P,\uparrow b=\{b\},\uparrow c=\{c\}$。由“每个含前一点的开集都含后一点”恢复的严格关系正是 $a<b,a<c$；开集 $\{b\}$ 与 $\{c\}$ 说明 $b,c$ 之间不可比。

</div>

<div data-mb-solution="ch64-ex02-answer" data-mb-for="ch64-ex02">

**64.2** 记 $Q=\{a,b\}$。保序因 $0<1$ 要求 $f(0)\le f(1)$，而反链中的小于等于就是等号，故只能是两张常值映射 $f_a=(a,a)$、$f_b=(b,b)$。两者不可逐点比较，可比图上仅两个独立顶点，所以由定理 64.3 不同伦。普通集合映射有 $2^2=4$ 张，多出的 $(a,b),(b,a)$ 均违反保序条件。

</div>

<div data-mb-solution="ch64-ex03-answer" data-mb-for="ch64-ex03">

**64.3** 两个值表均不降且逐槽有 $0\le1,0\le1,1\le2$，因此 $f\le g$。$f$ 没有取值 $2$，故 $f^{-1}(U)=\varnothing$；$g$ 仅在输入 $2$ 取值 $2$，故 $g^{-1}(U)=\{2\}$。上集拓扑下 $\{2\}$ 开，代入构造给
$$
H^{-1}(U)=\{2\}\times(0,1],
$$
其中第二因子是 $[0,1]$ 的相对开集，所以乘积开。

</div>

<div data-mb-solution="ch64-ex04-answer" data-mb-for="ch64-ex04">

**64.4** 用输入顺序 $(a,b,c,d)$ 写值表。取
$$
f_0=(a,b,c,d),\qquad f_1=(b,b,c,d),\qquad f_2=(c,c,c,c).
$$
$f_0\le f_1$ 因 $a<b$，又有 $f_2\le f_1$ 因 $c<b,c<d$。核对 $f_1$ 对三条严格关系分别给 $b\le b,c\le b,c\le d$，所以保序；恒等与常值显然保序。三张映射在 $c$ 处均取 $c$，故定理 64.3 的相对版本给固定 $c$ 的同伦。

</div>

<div data-mb-solution="ch64-ex05-answer" data-mb-for="ch64-ex05">

**64.5** 两点反链作定义域时所有集合映射都保序，四张值表恰是 $(0,0),(0,1),(1,0),(1,1)$。若值域也是反链，相邻不同值表总有一个坐标不同且不可比，故可比图有四个独立分支。值域改成链后映射数仍为四张，但每张都逐点大于等于 $(0,0)$，故通过该顶点连成一个分支。所有映射因此同伦，变化来自值域拓扑而不是集合映射的数量。

</div>

## 第六十五章

<div data-mb-solution="ch65-ex01-answer" data-mb-for="ch65-ex01">

**65.1** $a,b$ 的严格下集均为 $\{0\}$、严格上集均为 $\{1\}$，二者同时为上下收缩点。$0$ 的严格下集为空，上集的两个极小元 $a,b$ 不可比；$1$ 对偶，故二者起初不是收缩点。第一条路径先删 $a$（退缩取 $a\mapsto0$、$0,b,1$ 不动），剩链 $0<b<1$，再删 $b$、最后删 $1$，得到 $\{0\}$。第二条路径先删 $b$（退缩取 $b\mapsto1$、$0,a,1$ 不动），剩链 $0<a<1$，再删 $a$、最后删 $0$，得到 $\{1\}$。每次严格上下集都需在新的偏序中重新检查，最后两个单点显然同构而非同一子集。

</div>

<div data-mb-solution="ch65-ex02-answer" data-mb-for="ch65-ex02">

**65.2** 每个 $a_i$ 的严格下集为空，严格上集为互不可比的 $b_1,b_2$，既无下集最大元也无上集最小元；每个 $b_j$ 对偶。因此它本身是四点核心。令 $h(a_1)=a_2,h(a_2)=a_1,h(b_1)=b_2,h(b_2)=b_1$。每条严格关系仍从某个 $a_i$ 指向某个 $b_j$，故保序，且没有任何固定点。若该空间可缩，必与单点空间同伦等价，两者都是无收缩点的空间，定理 65.4 会迫使二者偏序同构；点数 $4$ 与 $1$ 不同，矛盾。

</div>

<div data-mb-solution="ch65-ex03-answer" data-mb-for="ch65-ex03">

**65.3** $f$ 是恒等映射，固定点集为 $\{0,1,2\}$；$g$ 仅在 $2$ 处保持输入值，固定点集为 $\{2\}$。因为逐坐标 $0\le1,1\le2,2\le2$，有 $f\le g$，命题 64.2 给同伦。定理 65.6 保持的是固定点存在这一布尔性质（都为真），不是固定点集合的相等或固定点个数。题例的固定点数从 $3$ 变成 $1$ 已表明后两种结论均不成立。

</div>

<div data-mb-solution="ch65-ex04-answer" data-mb-for="ch65-ex04">

**65.4** 四点冠形 $P$ 已经是核心，两点链 $C$ 的核心是一点。故乘积核心同构于 $P\times\{c\}\cong P$，点数为 $4$。取习题 65.2 的无固定点保序自映射 $h$，在积上定义 $F(p,c)=(h(p),c)$。若 $(p,c)\le(p',c')$，保序性给 $h(p)\le h(p')$ 且 $c\le c'$，故 $F$ 保序。固定点必须有 $h(p)=p$，这是不可能的。因此原八点乘积也没有固定点性质。

</div>

<div data-mb-solution="ch65-ex05-answer" data-mb-for="ch65-ex05">

**65.5** 令 $Q=c(P)$，$i:Q\hookrightarrow P$ 是包含，将 $c$ 的值域限制为 $Q$ 得退缩 $r:P\to Q$。幂等性给每个 $q=c(x)\in Q$ 上 $r(q)=c^2(x)=q$，故 $ri=\operatorname{id}_Q$；又因 $x\le c(x)$，有 $\operatorname{id}_P\le ir$。命题 64.2 给固定 $Q$ 的同伦，所以两空间同伦等价；由定理 65.4 和推论 65.7，核心同构、固定点性质相同。实际上若 $P$ 具有固定点性质，就将 $h$ 延拓为 $ihr:P\to P$。一旦 $ihr(p)=p$，右端 $p$ 必在 $i(Q)$ 中；令 $q=r(p)$，用 $ri=\operatorname{id}_Q$ 得 $h(q)=r(p)=q$。这一步给从大空间固定点到小空间固定点的具体构造。

</div>
