# 第四十一章　有些不完整的记录各自需要一条规则

要列出所有闭集，和要找一份尽量短的补齐规则，是不同的问题。并不是每个不完整的记录都需要单独写一条规则：如果一个更小的记录已经暴露了同一处缺漏，先用它的规则就够了。不过确实有些记录无法借用任何更小的这类记录。下面把它们逐层找出来，再证明它们各自需要一条不同的蕴含。

## 41.1 从小集合开始，辨认真正还需要检查的记录

固定有限属性集 $M$，以及 $\mathcal P(M)$ 上的闭包算子 $\varphi$，不要求它先以规则形式给出。按基数从小到大考察 $P\subseteq M$。称 $P$ 为**伪内涵**，若
$$
 P\ne\varphi(P),\qquad
 \text{对每个伪内涵 }Q\subsetneq P,\quad \varphi(Q)\subseteq P .
 \tag{41.1}
$$
因为第二项只看严格更小的集合，判断每个 $P$ 时，用到的 $Q$ 早已判定。与 $P$ 同基数的集合绝不参与它的递推，因此同一层怎样排序不会改变结果。若 $\varphi(\varnothing)\ne\varnothing$，空集就是第一个伪内涵；若它已经闭，则什么也不做。

例如继续用上一章的 $a\Rightarrow b$ 与 $\{b,c\}\Rightarrow d$。单点 $\{a\}$ 不闭，且没有更小的伪内涵，因此它是伪内涵。$\{a,c\}$ 不闭，却没有包含 $\varphi(\{a\})=\{a,b\}$，所以不是。$\{b,c\}$ 也不闭，但其真子集都已闭，所以它是伪内涵。除此之外，不闭的记录必缺这两条规则中的一个结论，并真包含对应前提，因此不会再给伪内涵。

## 41.2 为什么这一组规则刚好能恢复闭包

**命题 41.1（规范蕴含基）。** 从所有伪内涵得到的规则组
$$
 \mathcal D_\varphi=\{P\Rightarrow\varphi(P): P\text{ 是伪内涵}\}
 \tag{41.2}
$$
恰以 $\varphi$-闭集为模型，其前向闭包就是 $\varphi$。删除任一条规则都会改变模型族。

**证明。** 每个闭集 $C$ 若含 $P$，便由单调性包含 $\varphi(P)$，故满足所有这些规则。对任一不闭的 $S$，若它本身是伪内涵，则违反自己的规则；否则按 (41.1) 的构造，存在真子集 $Q\subsetneq S$ 是伪内涵，且 $\varphi(Q)\nsubseteq S$，故违反 $Q$ 的规则。模型正好是闭集，最小模型也就是原闭包。

现在删除前提为 $P$ 的这条规则。集合 $P$ 仍不是原来的闭集，但对保留的规则，若其前提不包含于 $P$ 则条件不触发，若其前提 $Q\subsetneq P$ 则 (41.1) 已保证结论包含于 $P$。所以 $P$ 成为新模型。$\square$

这组规则称为 Guigues–Duquenne 规范基。名称中的「规范」指由闭包唯一确定的构造，并不声称别的表达法也都只此一种。结论可以把本来就在前提中的属性略去，不会改变规则的意义。

## 41.3 少的不是字数，而是不得不做的检查

**引理 41.2（两份不相容的见证）。** 若 $P,Q$ 是互不包含的两个伪内涵，则 $P\cap Q$ 是闭集。任何对所有 $\varphi$-闭集都成立的规则 $A\Rightarrow B$，至多被一个伪内涵违反。

**证明。** 若 $P\cap Q$ 不闭，由命题 41.1 的证明，可找一个伪内涵 $R\subseteq P\cap Q$ 且 $\varphi(R)\nsubseteq P\cap Q$。由于 $P,Q$ 互不包含，这个 $R$ 是两者各自的真子集，于是 (41.1) 给 $\varphi(R)\subseteq P$ 与 $\varphi(R)\subseteq Q$，矛盾。

若 $A\Rightarrow B$ 对闭集都成立，它在闭集 $\varphi(A)$ 上成立，所以 $B\subseteq\varphi(A)$。设它被两个不同伪内涵 $P,Q$ 同时违反，则 $A\subseteq P\cap Q$。若 $P\subsetneq Q$，有 $B\subseteq\varphi(A)\subseteq\varphi(P)\subseteq Q$，不能违反 $Q$；$Q\subsetneq P$ 的情形交换即可。若两者互不包含，则 $P\cap Q$ 已闭，故 $B\subseteq\varphi(A)\subseteq P\cap Q$，两者都不违反。$\square$

**定理 41.3（规则条数最少）。** 在同一个属性集 $M$ 上，用有限条允许多结论的属性蕴含表示同一闭包 $\varphi$，至少需要伪内涵的个数那么多条规则。$\mathcal D_\varphi$ 达到这个下界。

**证明。** 设规则组的模型恰为 $\varphi$-闭集。每个伪内涵都不闭，故至少违反其中一条规则。按引理 41.2，一条规则不能被两个伪内涵违反，因此这些违反必须由不同的规则见证。这给出下界；(41.2) 每个伪内涵只取一条，且由命题 41.1 确实给出原闭包。$\square$

这项最小化只数规则条数。若要求每条只有一个结论、改变属性集，或改按读写的属性总个数计费，就是另一个问题。例如规则 $a\Rightarrow b$、$b\Rightarrow c$ 已经足够表示其闭包，却不是把每个伪内涵的**全部**新增属性都写出来的那一版。

## 习题

<div data-mb-exercise="ch41-ex01">

**练习 41.1。** 在 $M=\{a,b,c\}$ 上取规则 $a\Rightarrow b$、$b\Rightarrow c$。求所有伪内涵与去掉前提中属性后的规范基。说明原规则组已达到最少条数，但与规范基写法不同。

</div>

<div data-mb-exercise="ch41-ex02">

**练习 41.2。** 设 $|M|=n$、$1\le k<n$，规定 $\varphi(A)=A$ 当 $|A|<k$，否则 $\varphi(A)=M$。验证这是闭包，找出全部伪内涵与最少规则条数。

</div>

<div data-mb-exercise="ch41-ex03">

**练习 41.3。** 在 $M=\{a,b,c,d\}$ 上用规则 $a\Rightarrow b$、$\{a,b,c\}\Rightarrow d$ 生成闭包。验证 $\{a\}$ 和 $\{a,b,c\}$ 都是伪内涵，且它们的交不闭。说明这与引理 41.2 如何相容。

</div>

<div data-mb-exercise="ch41-ex04">

**练习 41.4。** 固定 $U\subseteq M$，取 $\varphi(A)=A\cup U$。分别在 $U=\varnothing$ 和 $U\ne\varnothing$ 时求伪内涵与最小基，注意空前提允许出现。

</div>

<div data-mb-exercise="ch41-ex05">

**练习 41.5。** 在 $M=\{a,b,c\}$ 上，让非空集合的闭包一律是 $M$，空集闭。证明规则组 $a\Rightarrow b,\ a\Rightarrow c,\ b\Rightarrow a,\ c\Rightarrow a$ 删除任意一条都会改变闭包，却不是最少条数的基；再给一份更短的等价规则组。

</div>

[查看本章题解](SOLUTIONS.md#第四十一章)
