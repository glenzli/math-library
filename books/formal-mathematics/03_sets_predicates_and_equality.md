# 第三章　集合谓词与外延等式

把 $0$ 到 $5$ 写在六张卡片上。按“小于 $3$”挑一遍，再按“不大于 $2$”挑一遍。两次都留下 $0,1,2$，把其余三张留在桌上。规则不是同一句话，挑出的卡片却没有差别。若只试了 $0$，还能这样判断吗？“是偶数”这条规则也留下 $0$，挑出的也恰好是三张，但它舍掉了 $1$，选进了 $4$。一次检查的结果相同，甚至最后的张数相同，都不足以说明两堆卡片是同一堆。

卡片只有六张时，可以逐个核对。候选对象换成全体自然数，就不能等到逐个检查完毕才下结论。我们需要一种对任意候选对象都适用的证明，还要分清两个层次：说明一个对象在两条规则下去留相同，和说明两条规则给出的是同一个集合。

## 3.1　用谓词说出成员条件

卡片的标号决定了哪些对象可以参加检查。在一般情形中，先指定候选对象的类型 $\alpha$，再给出筛选规则。这里不预设 $\alpha$ 有元素。

**定义 3.1（谓词集合与成员）。** 对任意类型 $\alpha$，记 $\operatorname{Set}(\alpha)$ 为谓词的类型 $\alpha\to\mathrm{Prop}$。对任意 $A:\operatorname{Set}(\alpha)$ 和 $x:\alpha$，成员命题 $x\in A$ 就是 $A(x)$，而 $x\notin A$ 表示 $\neg(x\in A)$。若给定谓词 $P:\alpha\to\mathrm{Prop}$，则 $\{x:\alpha\mid P(x)\}$ 表示以 $P$ 为成员条件的集合。

在这个表示中，给出 $x$ 不等于给出了 $x\in A$ 的证明。$A(x)$ 是命题，不是已经算好的真假位；一时没有找到它的证明，也不能据此断言 $x\notin A$。Lean 数学库中的集合类型 `Set α` 可以按这里的谓词类型来读。

**定义 3.2（包含）。** 对任意类型 $\alpha$ 和 $A,B:\operatorname{Set}(\alpha)$，定义
$$
A\subseteq B \quad\text{表示}\quad
\forall x:\alpha,\;(x\in A)\to(x\in B).
$$
记 $A\not\subseteq B$ 为 $\neg(A\subseteq B)$。

证明包含时，按前章的全称引入规则，先取一个不受额外限制的变量 $x:\alpha$。再按蕴含引入规则，临时假设 $x\in A$，推出 $x\in B$，然后解除临时假设。反过来，使用一个已知的包含关系时，要先把全称命题用在指定的 $x$ 上，再给出 $x\in A$，才能得到 $x\in B$。

**例题 3.3（四的倍数与二的倍数）。** 在 $\alpha=\mathbb N=\{0,1,2,\ldots\}$ 上，令
$$
A=\{n:\mathbb N\mid \exists k:\mathbb N,\ n=4k\},\qquad
B=\{n:\mathbb N\mid \exists k:\mathbb N,\ n=2k\}.
$$
证明 $A\subseteq B$，但 $B\not\subseteq A$。

**解。** 任取 $n:\mathbb N$，假设 $n\in A$。由定义 3.1 和前章的存在消去规则，可以在这一段论证中取一个见证 $k:\mathbb N$，满足 $n=4k$。由自然数乘法结合律，$4k=2(2k)$，故取 $2k$ 为新见证，就得到 $\exists j:\mathbb N,\ n=2j$。这条结论没有留下临时见证 $k$ 作为自由变量。于是 $n\in B$，按定义 3.2 得到 $A\subseteq B$。

反过来，$2\in B$，见证是 $1$。若 $2\in A$，就有自然数 $k$ 满足 $2=4k$。$k=0$ 时，右边为 $0$；$k\ne 0$ 时，$k\ge 1$，右边至少为 $4$。两种情形都与 $2=4k$ 矛盾，所以 $2\notin A$。若有 $B\subseteq A$，把定义 3.2 中的全称命题用在 $2$ 上，就会从 $2\in B$ 得到 $2\in A$。故反向包含不成立。

## 3.2　逐点等价怎样给出等号

对固定的 $x:\alpha$，$(x\in A)\leftrightarrow(x\in B)$ 比较的是两个命题。按前章的双向蕴含规则，证明这个等价需要给出两个方向的蕴含；使用它时也可以分别取出两个方向。$A=B$ 则不同：等号两边的对象是整个谓词，不是它们在某个输入处给出的命题。

**基础输入 3.4（两条外延原则）。** 以下两条原则在 Lean 中可用。本章直接采用这些陈述，不把它们当作前章量词规则的推论。

1. **命题外延。** 对任意 $P,Q:\mathrm{Prop}$，若 $P\leftrightarrow Q$，则 $P=Q$。
2. **函数外延（谓词值域的情形）。** 对任意类型 $\alpha$ 和 $f,g:\alpha\to\mathrm{Prop}$，若 $\forall x:\alpha,\ f(x)=g(x)$，则 $f=g$。

第一条所给的等号仍然只比较两个命题。第二条需要覆盖整个输入类型的一族等号。Lean 已有命题外延 `propext` 和从商类型构造得到的函数外延定理 `funext`。它们的准确陈述及基础依赖见官方教材 [*Theorem Proving in Lean 4* 第十二章 12.2–12.4](https://lean-lang.org/theorem_proving_in_lean4/Axioms-and-Computation/)。本机 Lean 4.35.0 的声明查询也确认 `funext` 的公理依赖为 `Quot.sound`。

**命题 3.5（集合外延）。** 对任意类型 $\alpha$ 和 $A,B:\operatorname{Set}(\alpha)$，下列三个命题两两等价：

1. $A=B$。
2. $\forall x:\alpha,\;(x\in A)\leftrightarrow(x\in B)$。
3. $A\subseteq B$ 且 $B\subseteq A$。

**证明。** 先设 $A=B$，任取 $x:\alpha$。等号的代换规则允许在同一个谓词中用相等的对象替换：这里的谓词是关于集合 $S$ 的命题 $x\in S$。沿等号两个方向代换，分别得到 $x\in A$ 到 $x\in B$、$x\in B$ 到 $x\in A$ 的蕴含。由于 $x$ 是任取的，这给出第 2 项。

反过来，设有第 2 项。任取 $x:\alpha$，在 $x$ 处使用这个全称命题，并按定义 3.1 展开成员关系，得到 $A(x)\leftrightarrow B(x)$。用基础输入 3.4 的命题外延得到 $A(x)=B(x)$。这对任意 $x$ 都成立，再用函数外延便得到 $A=B$。

由第 2 项推出第 3 项时，对任意 $x$ 分别取出等价的两个方向，再按定义 3.2 作全称引入，得到两个包含。由第 3 项推出第 2 项时，把两个包含用在同一个任取的 $x$ 上，所得的两条蕴含组成成员等价，再作全称引入。

因此，纸笔上可以直接用逐点等价或双向包含来证明集合等式。不需要把两边的规则改写成同一串符号，但不能省去“对任意 $x$”这一条件。甚至把全称量词放错位置，也会使检查失效。

**例题 3.6（两个不够用的判据）。** 设类型 $\alpha$ 恰有三个互不相同的元素 $0,1,2$。令 $A=\{x:\alpha\mid x=0\}$，$B=\{x:\alpha\mid x=0\lor x=1\}$。则
$$
(0\in A)\leftrightarrow(0\in B),
\qquad
(\forall x:\alpha,\ x\in A)\leftrightarrow(\forall x:\alpha,\ x\in B),
$$
但 $A\ne B$。

**证明。** 按定义 3.1，$0=0$ 给出 $0\in A$，也给出 $0\in B$ 所需的左支。两个命题各有证明，所以无论假设哪一个，都能给出另一个的证明。

另一方面，$2\ne 0$ 且 $2\ne 1$，所以 $2$ 不在 $A$ 中，也不在 $B$ 中：若 $2\in B$，析取的任一分支都会与一个已知的不等式矛盾。假设两个全称命题中的任意一个，在 $2$ 处特化便可推出矛盾。按前章的矛盾消去规则，从矛盾可以推出任意命题，特别是另一个全称命题。因此这两个全称命题也互相蕴含。

然而 $1=1$ 给出 $1\in B$ 所需的右支，而 $1\ne 0$ 给出 $1\notin A$。若 $A=B$，命题 3.5 会给出 $1\in B$ 到 $1\in A$ 的蕴含，造成矛盾。这里，漏掉同一个元素 $2$ 足以让两条全称陈述都不成立，却不能说明两条规则对 $1$ 的判断一致。

## 3.3　展开交、并、补的成员条件

当等式里出现多个集合运算时，不必直接搬动集合符号。先取一个候选对象，追问它需要满足哪些条件，往往就能看出证明该从哪里入手。

**定义 3.7（交、并、补、空集和全集）。** 固定任意类型 $\alpha$。对任意 $A,B:\operatorname{Set}(\alpha)$，定义同一类型上的谓词集合
$$
\begin{aligned}
A\cap B&=\{x:\alpha\mid (x\in A)\land(x\in B)\},\\
A\cup B&=\{x:\alpha\mid (x\in A)\lor(x\in B)\},\\
A^c&=\{x:\alpha\mid \neg(x\in A)\},\\
\varnothing_\alpha&=\{x:\alpha\mid\bot\},\qquad
U_\alpha=\{x:\alpha\mid\top\}.
\end{aligned}
$$
其中 $\bot$ 是矛盾命题，$\top$ 是恒真命题。补集和全集都相对于当前的 $\alpha$；定义没有给 $\alpha$ 之外的对象指定成员条件。

**例题 3.8（六张卡片上的运算）。** 取由自然数 $0$ 至 $5$ 组成的有限类型 $\alpha$，比较按自然数值理解。令 $A=\{x:\alpha\mid x<3\}$，$B=\{x:\alpha\mid x=0\lor x=2\lor x=4\}$。则
$$
A\cap B=\{0,2\},\qquad
A\cup B=\{0,1,2,4\},\qquad
A^c=\{3,4,5\}.
$$
这里列举元素的花括号表示“等于所列元素之一”的谓词集合。

**解。** $x<3$ 对 $0,1,2$ 成立，对 $3,4,5$ 不成立。$B$ 的成员条件恰在 $0,2,4$ 成立。按定义 3.7，$0,2$ 同时通过两条规则，$1$ 只通过第一条，$4$ 只通过第二条，$3,5$ 两条都不通过。交集取同时通过的，并集取至少通过一条的，$A^c$ 取没有通过第一条的。这些情况穷尽了六个候选对象。对每个对象，左边的成员命题和相应清单的成员命题或者都有证明，或者都可推出矛盾，因而互相蕴含。由命题 3.5 得到三个等式。

如果把候选范围扩大到 $0$ 至 $6$，仍用“小于 $3$”选卡片，那么标号 $6$ 也会被分到补集。原先的补集没有漏算：$6$ 根本不在原先的候选范围内。

展开定义以后，可以使用前章的命题规则。构造合取要给出两项，使用合取可以取出任一项；构造析取只需给出一支，但使用已知的析取时，要在两支分别推出同一目标。证明 $\neg P$ 则是证明 $P\to\bot$：暂时假设 $P$，再推出矛盾。

**命题 3.9（并集的补）。** 对任意类型 $\alpha$ 和 $A,B:\operatorname{Set}(\alpha)$，都有 $(A\cup B)^c=A^c\cap B^c$。

**证明。** 按命题 3.5，任取 $x:\alpha$，证明两边的成员等价。由定义 3.7，要证的是
$$
\neg\bigl((x\in A)\lor(x\in B)\bigr)
\ \leftrightarrow\
\neg(x\in A)\land\neg(x\in B).
$$
先假设左边。若 $x\in A$，就能用析取的左支构造 $x\in A\cup B$，与假设矛盾，故 $x\notin A$。若 $x\in B$，就用右支构造 $x\in A\cup B$，也与假设矛盾，故 $x\notin B$。合起来便得到右边。

再假设右边。为证明左边，暂时假设 $x\in A\cup B$。若析取给出 $x\in A$，就与 $x\notin A$ 矛盾；若给出 $x\in B$，就与 $x\notin B$ 矛盾。两支都推出 $\bot$，所以 $x\notin A\cup B$。由于 $x$ 任意，所需的逐点等价成立。

## 3.4　补集等式里的逻辑条件

“一个对象不会既入选又不入选”和“一个对象必定入选或不入选”听来很接近，证明时却是两件事。前者在手中已有相反的两条假设时推出矛盾，后者需要给出一个析取。

**命题 3.10（交补与并补）。** 对任意类型 $\alpha$ 和 $A:\operatorname{Set}(\alpha)$，有 $A\cap A^c=\varnothing_\alpha$。此外，
$$
(A\cup A^c=U_\alpha)
\quad\leftrightarrow\quad
\bigl(\forall x:\alpha,\;(x\in A)\lor\neg(x\in A)\bigr).
$$

**证明。** 对任意 $x:\alpha$，由定义 3.7，$x\in A\cap A^c$ 同时给出 $x\in A$ 和它的否定，因而推出 $\bot$，即 $x\in\varnothing_\alpha$。反过来，若 $x\in\varnothing_\alpha$，手中已有 $\bot$，由矛盾消去得到 $x\in A\cap A^c$。按命题 3.5 得到第一个等式。

对于第二条，若 $A\cup A^c=U_\alpha$，则对任意 $x:\alpha$，由 $\top$ 得到 $x\in U_\alpha$，再由命题 3.5 得到 $x\in A\cup A^c$。这正是定义 3.7 给出的析取。反过来，若对任意 $x$ 都有这个析取，则 $x\in A\cup A^c$ 无须额外假设就成立，故可由 $x\in U_\alpha$ 推出它。另一方向也成立，因为 $x\in U_\alpha$ 恒真。再次用命题 3.5，得到并补等式。

例题 3.8 逐张检查卡片，已经对每个候选对象给出了它属于 $A$ 或不属于 $A$ 的理由。若采用经典逻辑，也可以调用排中律：对每个命题 $P:\mathrm{Prop}$，都有 $P\lor\neg P$。这是额外的逻辑原则，不是补集定义的一部分。

还要留意候选类型为空的边界。若给定空性条件 $\forall x:\alpha,\bot$，那么在逐点证明中一旦引入 $x:\alpha$，就能推出矛盾，也就能证明所需的成员等价。因此，按命题 3.5，空类型上的 $\varnothing_\alpha$ 和 $U_\alpha$ 相等。若给定一个 $a:\alpha$，结论正好相反：$a\in U_\alpha$ 而 $a\notin\varnothing_\alpha$，这一个对象就足以反驳等式。

## 习题

[查看本章题解](SOLUTIONS.md#第三章)

<div data-mb-exercise="ch03-ex01">

**练习 3.1（读类型）。** 设 $a:\alpha$，$A,B:\operatorname{Set}(\alpha)$。判断下列哪些式子是命题，哪些不合类型；对于其中的等号，指出两边的对象各是什么类型。
$$
\begin{gathered}
A(a),\qquad A=B,\qquad A\leftrightarrow B,\qquad A(a)=B(a),\\
A(a)\leftrightarrow B(a),\qquad
\forall x:\alpha,\; A(x)\leftrightarrow B(x).
\end{gathered}
$$
比较最后两式，说明哪一个足以推出 $A=B$，并用二元素类型给出另一个不能推出 $A=B$ 的反例。

</div>

<div data-mb-exercise="ch03-ex02">

**练习 3.2（包含与交集等式）。** 对任意类型 $\alpha$ 和 $A,B:\operatorname{Set}(\alpha)$，证明 $A\subseteq B$ 当且仅当 $A\cap B=A$。再给出同一有限类型上的 $A,B,C$，使得 $A\cap C=B\cap C$，这个公共交集有成员，但 $A\ne B$。

</div>

<div data-mb-exercise="ch03-ex03">

**练习 3.3（分配律）。** 对任意类型 $\alpha$ 和 $A,B,C:\operatorname{Set}(\alpha)$，不用排中律证明
$$
A\cap(B\cup C)=(A\cap B)\cup(A\cap C).
$$

</div>

<div data-mb-exercise="ch03-ex04">

**练习 3.4（交集的补）。** 对任意类型 $\alpha$ 和 $A,B:\operatorname{Set}(\alpha)$，先不用排中律证明 $A^c\cup B^c\subseteq(A\cap B)^c$。再仅增加假设 $\forall x:\alpha,\;(x\in A)\lor\neg(x\in A)$，证明反向包含，并写出所得的集合等式。

</div>

<div data-mb-exercise="ch03-ex05">

**练习 3.5（没有候选对象时）。** 对任意类型 $\alpha$，证明以下三个条件两两等价：

1. $\forall x:\alpha,\bot$。
2. $\varnothing_\alpha=U_\alpha$。
3. $\forall A,B:\operatorname{Set}(\alpha),\ A=B$。

</div>
