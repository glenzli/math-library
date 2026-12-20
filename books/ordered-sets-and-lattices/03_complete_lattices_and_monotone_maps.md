# 第三章　完备格与单调映射

桌上有一叠从零开始编号的卡片。每取出一张，就把到目前为止取过的卡片记成一份清单。要把两份清单汇总，只需取并集，结果仍是一份有限清单。但如果每张卡片迟早都会被取出，就没有一份有限清单能包含所有步骤的记录。能汇总两份，不等于能汇总任意多份。

把无限清单也纳入考虑，可以解决这个问题，却会遇到另一种困难：如果清单必须遵守补写规则，两份合格清单直接相并，结果未必合格。此时真正要找的，是包含原有内容的最小合格清单。还有一种规则不是只补写，而是根据当前清单重新计算下一份，既可能添入，也可能删去。这样的规则会不会有一份清单，更新以后恰好保持原样？

## 3.1 任意子集的上确界与下确界

回顾前章关于上下界的定义。设 $(L,\leq)$ 是偏序集，$A\subseteq L$。上界是满足对每个 $a\in A$ 都有 $a\leq u$ 的元素 $u\in L$；下界是满足对每个 $a\in A$ 都有 $v\leq a$ 的元素 $v\in L$。最小的上界叫上确界，最大的下界叫下确界，分别记为 $\bigvee_L A$ 和 $\bigwedge_L A$。两个上确界若同时存在，就彼此不大于对方，因反对称性而相等；两个下确界的唯一性也由彼此不小于对方得到。环境偏序集明确时，记号中的下标可以省去。

前章的格要求任意两个元素都有这两种确界，分别记为 $x\vee y$ 和 $x\wedge y$。现在我们把要求从一对元素扩大到任意一批元素。这一批不一定构成链，甚至可以不含任何元素。

**定义 3.1（完备格）。** 设 $(L,\leq)$ 是偏序集。若对每个子集 $A\subseteq L$，包括 $A=\varnothing$，上确界 $\bigvee_L A$ 与下确界 $\bigwedge_L A$ 都在 $L$ 中存在，则称 $(L,\leq)$ 为完备格。

**命题 3.2（空上确界与空下确界）。** 在偏序集 $(L,\leq)$ 中，$\bigvee_L\varnothing$ 存在当且仅当 $L$ 有最小元素 $\bot$，此时 $\bigvee_L\varnothing=\bot$；$\bigwedge_L\varnothing$ 存在当且仅当 $L$ 有最大元素 $\top$，此时 $\bigwedge_L\varnothing=\top$。因此完备格非空，且既有最小元素也有最大元素。

**证明。** 检查 $u\in L$ 是不是空集的上界，要看空集中有没有元素违反 $a\leq u$。没有这样的元素，所以 $L$ 中每个元素都是上界。同样，空集中没有元素违反 $v\leq a$，所以 $L$ 中每个元素也是下界。取空集的最小上界，就是在整个 $L$ 中取最小元素；取最大下界，就是在整个 $L$ 中取最大元素。定义 3.1 要求这两者都存在，故完备格不可能是空集。

空的是拿来取确界的那一批元素，不是取出的结果。若 $L$ 只有一个元素，它就是每个子集的上确界和下确界，底与顶也都是它。

**例 3.3（有底有顶的格也可能不完备）。** 取 $L=[-1,1]\setminus\{0\}$，用实数的通常次序。任意两个元素中，较大的一个是上界，又不大于任何上界；较小的一个是下界，又不小于任何下界。所以 $L$ 是格，且有底 $-1$ 和顶 $1$。

但子集 $A=[-1,0)$ 在 $L$ 中没有上确界。若 $x\in L$ 为负数，则 $x/2\in A$ 且 $x/2>x$，所以 $x$ 不是上界。每个正数 $x\in L$ 都是 $A$ 的上界，却又有更小的上界 $x/2\in L$。因此上界虽多，却没有最小的一个。这里缺少的不是整个格的顶，而是这个特定子集的上确界。

## 3.2 幂集、任意交与闭包

若不对清单加任何限制，只要固定一套可用的卡片，就可以把其中任意一个子集当作清单。此时一份清单是否在另一份之下，看的不是张数，而是包含关系。

**命题 3.4（幂集是完备格）。** 对任意集合 $X$，其幂集 $\mathcal P(X)$ 按包含关系排序是完备格。对每个子族 $\mathcal A\subseteq\mathcal P(X)$，有
$$
\bigvee_{\mathcal P(X)}\mathcal A=\bigcup\mathcal A,
\qquad
\bigwedge_{\mathcal P(X)}\mathcal A=\bigcap\mathcal A.
$$
交集在底集 $X$ 内取，即由 $X$ 中属于 $\mathcal A$ 每个成员的元素组成。特别地，$\bigcup\varnothing=\varnothing$，$\bigcap\varnothing=X$。

**证明。** 集合包含自身，包含关系可以传递，相互包含的集合相等，所以包含关系是偏序。每个 $A\in\mathcal A$ 都包含于 $\bigcup\mathcal A$。如果 $U\subseteq X$ 是 $\mathcal A$ 的上界，那么并集中的每个元素都来自某个 $A\in\mathcal A$，因而也在 $U$ 中。这说明并集是最小上界。

交集包含于每个 $A\in\mathcal A$。如果 $V\subseteq X$ 是 $\mathcal A$ 的下界，那么 $V$ 中每个元素都属于 $\mathcal A$ 的每个成员，因而属于交集。这说明交集是最大下界。空族没有成员为并集提供元素，也没有成员把 $X$ 中的元素排除在交集外，故上述论证包括空族。即使 $X=\varnothing$，幂集也有一个元素，即 $\varnothing$，而不是空偏序集。

现在只保留合格的清单，组成子族 $\mathcal C\subseteq\mathcal P(X)$。如果两份清单合起来触发了新的补写要求，并集就不再是 $\mathcal C$ 的成员。此时不必要求并集本身合格；只要能找到包含并集的最小合格清单，仍然可以求上确界。

**定义 3.5（任意交封闭）。** 设 $X$ 是集合，$\mathcal C\subseteq\mathcal P(X)$。若对每个子族 $\mathcal A\subseteq\mathcal C$，都有 $\bigcap\mathcal A\in\mathcal C$，就称 $\mathcal C$ 对任意交封闭。这里包括空子族，空交按命题 3.4 取为 $X$，所以这样的 $\mathcal C$ 必含 $X$。

**命题 3.6（闭包操作与确界）。** 设 $X$ 是集合，$\mathcal C\subseteq\mathcal P(X)$ 对任意交封闭，含空交。对每个 $A\subseteq X$，令
$$
c(A)=\bigcap\{C\in\mathcal C:A\subseteq C\}.
$$
则 $c(A)$ 是 $\mathcal C$ 中包含 $A$ 的最小成员，称为 $A$ 的闭包。映射 $c:\mathcal P(X)\to\mathcal P(X)$ 称为由 $\mathcal C$ 决定的闭包操作。对任意 $A,B\subseteq X$，有
$$
A\subseteq c(A),\qquad
A\subseteq B\ \Longrightarrow\ c(A)\subseteq c(B),\qquad
c(c(A))=c(A).
$$
而且 $c(A)=A$ 当且仅当 $A\in\mathcal C$。在包含关系下，$\mathcal C$ 是完备格，且对每个 $\mathcal A\subseteq\mathcal C$，
$$
\bigwedge_{\mathcal C}\mathcal A=\bigcap\mathcal A,
\qquad
\bigvee_{\mathcal C}\mathcal A=c\!\left(\bigcup\mathcal A\right).
$$

**证明。** 由于 $X\in\mathcal C$，至少有一个成员包含 $A$。定义 3.5 保证这些成员的交仍在 $\mathcal C$ 中。它们每个都包含 $A$，因此交集也包含 $A$；交集又包含于每个候选成员，所以正是最小的那个。

若 $A\subseteq B$，那么 $c(B)$ 属于 $\mathcal C$，且包含 $A$。由最小性，$c(A)\subseteq c(B)$。若 $A$ 本来就在 $\mathcal C$ 中，它自己便是一个候选成员，因此 $c(A)\subseteq A$，结合 $A\subseteq c(A)$ 得到相等。反过来，若 $c(A)=A$，则 $A=c(A)\in\mathcal C$。将这个结论用于 $c(A)$，就有 $c(c(A))=c(A)$。

对任意 $\mathcal A\subseteq\mathcal C$，命题 3.4 给出交集是幂集中的最大下界，而任意交封闭保证它也在 $\mathcal C$ 中。因此只在 $\mathcal C$ 内比较下界时，它仍是最大的。另一方面，$U\in\mathcal C$ 是 $\mathcal A$ 的上界，当且仅当它包含每个成员，也就是包含 $\bigcup\mathcal A$。这类 $U$ 中最小的，按刚刚证明的闭包性质，恰是 $c(\bigcup\mathcal A)$。这些公式也适用于空族：$\mathcal C$ 的顶是 $X$，底是 $c(\varnothing)$，后者不一定是空集。

**例题 3.7（补写标签）。** 设 $X=\{p,a,b,t\}$。一份合格记录必须带标签 $p$；若同时带 $a$ 和 $b$，还必须带 $t$。验证合格记录族对任意交封闭，并求 $\{p,a\}$ 和 $\{p,b\}$ 在其中的上、下确界。

**解。** 对非空的一族合格记录，每份都含 $p$，交集也含 $p$。若交集同时含 $a$ 和 $b$，那么每份记录都同时含二者，因而每份都含 $t$，交集也含 $t$。空交为 $X$，同样合格。题中两份记录各自合格。由命题 3.6，它们的下确界是交集 $\{p\}$；它们的并集 $\{p,a,b\}$ 缺少 $t$，而任何包含该并集的合格记录都必须含 $t$，所以其闭包为 $X$，这就是上确界。本例的底是 $\{p\}$：它合格，又包含于每份合格记录。

**例 3.8（只要求非空交不够）。** 取 $X=\{0,1\}$，$\mathcal C=\{\varnothing,\{0\},\{1\}\}$。一个非空子族若只有一个成员，交集就是该成员；若有两个或更多不同成员，交集就是 $\varnothing$。但空交 $X$ 不属于 $\mathcal C$。在 $\mathcal C$ 中，$\{0\}$ 和 $\{1\}$ 没有共同上界，因为共同上界必须同时含 $0$ 和 $1$。对 $A=X$ 套用命题 3.6 的公式也不能得到合格记录：候选族为空，取交得到的仍是族外的 $X$。

## 3.3 单调映射与迭代

闭包可以看成一次更新：把 $A$ 换成 $c(A)$。命题 3.6 告诉我们，原来包含关系怎样，更新后的包含关系仍怎样。别的更新规则未必保留原有的每一项，但也可以具有这种保持次序的性质。

**定义 3.9（单调映射与不动点）。** 设 $(P,\leq_P)$、$(Q,\leq_Q)$ 是偏序集。映射 $F:P\to Q$ 称为单调的，若对所有 $x,y\in P$，
$$
x\leq_P y\ \Longrightarrow\ F(x)\leq_Q F(y).
$$
当 $F:P\to P$ 是自映射时，若 $x\in P$ 满足 $F(x)=x$，则称 $x$ 是 $F$ 的不动点。

单调性比较的是两个输入及其输出，并不要求每个输入都小于等于自己的输出。闭包操作恰好还有后一种性质，而且做完一次就不必再做；由命题 3.6，它的不动点正是 $\mathcal C$ 中的集合。一般的单调自映射没有这样的保证。

一种自然的想法是从底开始反复更新。设 $F:L\to L$ 是完备格上的单调自映射，令 $x_0=\bot$，$x_{n+1}=F(x_n)$。由于 $x_0\leq x_1$，而 $x_n\leq x_{n+1}$ 经 $F$ 更新就给出 $x_{n+1}\leq x_{n+2}$，这串值逐步上升。设 $s$ 是这串值的上确界。由 $x_n\leq s$ 得 $x_{n+1}\leq F(s)$，而 $x_0=\bot$ 也不大于 $F(s)$，所以 $s\leq F(s)$。但这只得到不动点等式所需的一个方向，反向不等式可能失败，练习 3.5 会给出具体例子。

## 3.4 用确界寻找不动点

与其指定从哪里开始更新，不如先收集所有满足 $F(x)\leq x$ 的元素。任何不动点都在这批元素里，而顶元素 $\top$ 也满足这个较宽的条件。若能证明这批元素的下确界本身就是不动点，它就不大于任何不动点。寻找最大不动点时，改用反向的不等式。

**定理 3.10（Tarski 不动点定理：最小与最大不动点）。** 设 $(L,\leq)$ 是完备格，$F:L\to L$ 是单调映射。则 $F$ 有最小不动点 $p$ 和最大不动点 $q$。它们分别为
$$
p=\bigwedge_L\{x\in L:F(x)\leq x\},
\qquad
q=\bigvee_L\{x\in L:x\leq F(x)\}.
$$

**证明。** 记 $D=\{x\in L:F(x)\leq x\}$，$E=\{x\in L:x\leq F(x)\}$。由命题 3.2，$\top\in D$、$\bot\in E$；由定义 3.1，两式中的确界都存在。

先取 $p=\bigwedge_L D$。对每个 $x\in D$，由 $p\leq x$ 和 $F$ 的单调性，
$$
F(p)\leq F(x)\leq x.
$$
所以 $F(p)$ 是 $D$ 的下界，从而 $F(p)\leq p$。对这个不等式再用一次单调性，得到 $F(F(p))\leq F(p)$，即 $F(p)\in D$。而 $p$ 不大于 $D$ 的任何成员，故 $p\leq F(p)$。由反对称性，$F(p)=p$。每个不动点都属于 $D$，所以都不小于 $p$。

再取 $q=\bigvee_L E$。对每个 $x\in E$，由 $x\leq q$ 和单调性，
$$
x\leq F(x)\leq F(q).
$$
所以 $F(q)$ 是 $E$ 的上界，从而 $q\leq F(q)$。由单调性得到 $F(q)\leq F(F(q))$，即 $F(q)\in E$。而 $q$ 不小于 $E$ 的任何成员，故 $F(q)\leq q$。于是 $F(q)=q$。每个不动点都属于 $E$，所以都不大于 $q$。

两段证明的关键都是把更新后的值放回原来取确界的那一批元素中。这样就能得到另一个方向的不等式，不必假设 $F$ 会保持上确界或下确界。

**例题 3.11（相互支持的标签）。** 设 $X=\{a,b,c,d\}$。对 $A\subseteq X$，更新后的 $F(A)$ 总含 $a$，从不含 $d$；它含 $b$ 当且仅当 $c\in A$，含 $c$ 当且仅当 $b\in A$。求 $F$ 的最小与最大不动点。

**解。** 若 $A\subseteq B$，在输入 $A$ 时能使 $b$ 或 $c$ 出现在输出中的条件，在输入 $B$ 时仍然满足；$a$ 则总会出现。因此 $F(A)\subseteq F(B)$。由命题 3.4，$\mathcal P(X)$ 完备，可以应用定理 3.10。

任何满足 $F(A)\subseteq A$ 的 $A$ 都含 $a$，而 $\{a\}$ 本身满足该条件，因为 $F(\{a\})=\{a\}$。所以这批集合的交是 $\{a\}$，这就是最小不动点。任何满足 $A\subseteq F(A)$ 的 $A$ 都不含 $d$，而 $\{a,b,c\}$ 本身满足该条件，因为更新后这三个标签都还在。所以这批集合的并是 $\{a,b,c\}$，这就是最大不动点。注意 $F(\{d\})=\{a\}$，与输入不可比；这并不妨碍 $F$ 单调。

**例 3.12（去掉任一假设，都可能没有不动点）。** 在完备格 $\mathcal P(\{a\})$ 中（命题 3.4），交换 $\varnothing$ 与 $\{a\}$ 的映射没有不动点，也不单调：原本 $\varnothing\subseteq\{a\}$，交换后这个方向的包含不再成立。另一方面，在例 3.3 的不完备格 $[-1,1]\setminus\{0\}$ 上，$F(x)=x/2$ 是单调自映射，因为除以 $2$ 保持次序，所得数仍在区间内且非零。但 $x/2=x$ 只可能在 $x=0$ 时成立，而 $0$ 已被删去。

## 习题

[查看本章题解](SOLUTIONS.md#第三章)

<div data-mb-exercise="ch03-ex01">

**练习 3.1**　设 $L_1=[0,1]$、$L_2=[0,1)$，都用实数的通常次序。分别判断它们是否为完备格，并求 $(0,1)$ 与 $\varnothing$ 在两个偏序集中的上、下确界。若某个确界不存在，说明原因。可以使用实数的确界性质。

</div>

<div data-mb-exercise="ch03-ex02">

**练习 3.2**　设 $\mathbb N=\{0,1,2,\ldots\}$，$\mathcal C$ 由 $\mathbb N$ 的所有有限子集和所有余有限子集组成；余有限是指在 $\mathbb N$ 中的补集有限。判断 $\mathcal C$ 是否对有限交（含空交）封闭，以及是否对任意交封闭。再令 $E=\{2n:n\in\mathbb N\}$，判断子族 $\{\{e\}:e\in E\}$ 在 $(\mathcal C,\subseteq)$ 中是否有上确界，并据此判断它是不是完备格。

</div>

<div data-mb-exercise="ch03-ex03">

**练习 3.3**　设 $X$ 是集合，$c:\mathcal P(X)\to\mathcal P(X)$ 满足：对所有 $A,B\subseteq X$，有 $A\subseteq c(A)$、$c(c(A))=c(A)$，且若 $A\subseteq B$，则 $c(A)\subseteq c(B)$。令 $\mathcal C=\{A\subseteq X:c(A)=A\}$。证明 $\mathcal C$ 对任意交封闭，并且对每个 $A\subseteq X$ 都有
$$
c(A)=\bigcap\{C\in\mathcal C:A\subseteq C\}.
$$

</div>

<div data-mb-exercise="ch03-ex04">

**练习 3.4**　设 $(L,\leq)$ 是完备格，$F,G:L\to L$ 都单调，且对每个 $x\in L$ 都有 $F(x)\leq G(x)$。分别用 $p_F,p_G$ 表示最小不动点，用 $q_F,q_G$ 表示最大不动点。证明 $p_F\leq p_G$ 且 $q_F\leq q_G$。若另知某处有 $F(x)<G(x)$，这两个不等式中是否至少有一个必须严格？

</div>

<div data-mb-exercise="ch03-ex05">

**练习 3.5**　设 $X=\mathbb N\cup\{\ast\}$，其中 $\mathbb N=\{0,1,2,\ldots\}$ 且 $\ast\notin\mathbb N$。对 $A\subseteq X$，定义
$$
F(A)=\{0\}\cup\{n+1:n\in A\cap\mathbb N\}\cup B(A),
\qquad
B(A)=
\begin{cases}
\{\ast\},&\mathbb N\subseteq A,\\
\varnothing,&\mathbb N\not\subseteq A.
\end{cases}
$$
证明 $F:\mathcal P(X)\to\mathcal P(X)$ 单调。令 $A_0=\varnothing$，对每个 $k\in\mathbb N$ 令 $A_{k+1}=F(A_k)$。求 $A_k$ 及这一族集合在幂集中的上确界，判断该上确界是不是不动点，并求出 $F$ 的全部不动点。

</div>
