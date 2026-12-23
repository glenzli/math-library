# 第十二章　经典多后件相继式：每次拆开都不必回头

前两章的直觉主义蕴涵推导把注意力集中在单一结论上。经典命题逻辑允许后件放一列公式，所说的是“至少一个为真”。例如拆开右边的析取，不用先猜哪一个分支能证：可以同时把两个析取项放在后件里。本章用反赋值解释每一条拆解规则，再从有限的搜索树中取出无切证明，或者一组确实反驳结论的真值。

## 12.1　逗号放在左右两边，含义不同

公式由命题字母、常量 $\bot,\top$ 和联结词 $\land,\lor,\to,\neg$ 生成，使用通常的经典二值真值表。上下文是公式的有限多重集，左右顺序不作区分，逗号表示增加一个出现。相继式 $\Gamma\Rightarrow\Delta$ **有效**，若不存在一个赋值 $\nu$ 使 $\Gamma$ 中每项都为真、$\Delta$ 中每项都为假。若 $\Gamma$ 为空，前一个要求自动满足；若 $\Delta$ 为空，后一个要求自动满足。特别，空后件不是少写了结论，而是要求左边不能同真。

比较反赋值时，总把赋值定义在同一个包含所有相关字母的集合上。在下表中，往上拆时去掉行中显示的那个复合公式，保留其他的 $\Gamma,\Delta$。有两个前提的规则要求二者都证好才能组成一棵树。

| 结论 | 需要的前提 |
| --- | --- |
| $\Gamma,A\land B\Rightarrow\Delta$ | $\Gamma,A,B\Rightarrow\Delta$ |
| $\Gamma\Rightarrow\Delta,A\land B$ | $\Gamma\Rightarrow\Delta,A$ 和 $\Gamma\Rightarrow\Delta,B$ |
| $\Gamma,A\lor B\Rightarrow\Delta$ | $\Gamma,A\Rightarrow\Delta$ 和 $\Gamma,B\Rightarrow\Delta$ |
| $\Gamma\Rightarrow\Delta,A\lor B$ | $\Gamma\Rightarrow\Delta,A,B$ |
| $\Gamma,A\to B\Rightarrow\Delta$ | $\Gamma\Rightarrow\Delta,A$ 和 $\Gamma,B\Rightarrow\Delta$ |
| $\Gamma\Rightarrow\Delta,A\to B$ | $\Gamma,A\Rightarrow\Delta,B$ |
| $\Gamma,\neg A\Rightarrow\Delta$ | $\Gamma\Rightarrow\Delta,A$ |
| $\Gamma\Rightarrow\Delta,\neg A$ | $\Gamma,A\Rightarrow\Delta$ |
| $\Gamma,\top\Rightarrow\Delta$ | $\Gamma\Rightarrow\Delta$ |
| $\Gamma\Rightarrow\Delta,\bot$ | $\Gamma\Rightarrow\Delta$ |

叶子有三种闭合情形：左边有 $\bot$，右边有 $\top$，或者同一命题字母在两边均出现。每一种都使反赋值不可能。我们定义的系统只用表中的规则和这三种叶子，不显式使用切、弱化或收缩。可对照 [CMU 的经典多后件相继式讲义](https://web2.qatar.cmu.edu/cs/15316/lectures/02-prop.pdf)，这里固定的是表中这套有限命题规则。

## 12.2　逐条看反赋值怎样分过去

**命题 12.1（反赋值守恒）。** 对任一显示的规则，结论的反赋值集合等于各前提的反赋值集合之并。特别，结论有效当且仅当所有前提都有效。

**证明。** 固定满足“$\Gamma$ 全真、$\Delta$ 全假”的赋值，看被拆项所加的条件。左合取要求 $A$ 和 $B$ 均真，右合取要求至少一项假，分别得到单个条件的合取与两类条件的并。左析取要求至少一项真，右析取要求两项均假，对应两前提或单前提。左蕴涵要求 $A\to B$ 为真，恰是 $A$ 假或 $B$ 真：前者给 $\Gamma\Rightarrow\Delta,A$ 的反赋值，后者给 $\Gamma,B\Rightarrow\Delta$ 的反赋值。右蕴涵为假则要求 $A$ 真且 $B$ 假，两件事都写在同一前提。左否定为真等于其内项为假，右否定为假等于其内项为真。左边的 $\top$ 与右边的 $\bot$ 自动满足所需条件，去掉它们不改变集合。以上每条都给相等而非单向包含，所以可以在任意选出的公式上使用。

## 12.3　从原子叶子读出反例，或把所有分支合成证明

**定理 12.2（解析搜索的两种输出）。** 对任意有限经典命题相继式，反复用表中规则向上拆，一定在有限步停止。若所有叶子闭合，就得到无切证明；若有一片叶子未闭合，就可从它取得原相继式的反赋值。特别，有效的相继式都具有这套规则中的无切证明，证明中只出现根相继式的子公式。

**证明。** 把每个公式的联结词与常量个数相加，所得是当前相继式的复杂度；原子贡献零。向上走一步，无论去哪个前提，至少去掉一个联结词或一个常量，不复制任何未拆公式到同一个分支内。故每条分支长度受原复杂度控制，每个节点至多两个孩子，树有限。拆解只引入选中公式的直接子项，所以树内各公式都是根公式的子公式。

未闭合且不能再拆的叶子两侧只有命题字母，且没有共同字母。令左边字母真、右边字母假、其他字母任取，就得到该叶子的反赋值。命题 12.1 让它逐级回到根。若叶子都闭合，则把用于拆解的规则倒着读，便得到无切证明；其可靠性从同一命题与闭合叶子的有效性逐级传回。于是两种输出既穷尽又互斥。

例如经典的 Peirce 公式可在此明确闭合。对 $\Rightarrow((p\to q)\to p)\to p$ 先拆右蕴涵，得到 $(p\to q)\to p\Rightarrow p$；再拆左蕴涵，得到 $\Rightarrow p,p\to q$ 与 $p\Rightarrow p$。后一枝立即闭合，前一枝再拆为 $p\Rightarrow p,q$，也闭合。正是允许后件同时有 $p$ 和 $q$，才使最后这片叶子闭合；不能把它当作上章的直觉主义单后件树。

**推论 12.3（语义方式得到切的可容许性）。** 若 $\Gamma\Rightarrow\Delta,C$ 与 $C,\Pi\Rightarrow\Lambda$ 在本系统中有证明，则 $\Gamma,\Pi\Rightarrow\Delta,\Lambda$ 也有无切证明。

**证明。** 一个反驳后者的赋值，由第一个前提必令 $C$ 真，由第二个前提又必令 $C$ 假，所以后者有效，定理 12.2 给出证明。同理，向左或向右增加公式，或把同侧两个一样的式子合为一个，只会缩小或保持反赋值集合，因而弱化和收缩都可容许。这条证明给的是重新搜索出的无切树，不声称逐步改造原树或保持原有高度。

## 习题

[查看本章题解](SOLUTIONS.md#第十二章)

<div data-mb-exercise="ch12-ex01">

**练习 12.1。** 用表中规则给出 $\Rightarrow p\lor\neg p$ 的一棵无切树，标明哪一步实质使用了多后件。

</div>

<div data-mb-exercise="ch12-ex02">

**练习 12.2。** 对 $p\to q,q\to r\Rightarrow p\to r$，先拆右蕴涵，再拆 $p\to q$。列出余下分支并全部闭合。

</div>

<div data-mb-exercise="ch12-ex03">

**练习 12.3。** 对 $p\to q\Rightarrow q\to p$，先拆右蕴涵再拆左蕴涵，从任一终点构造反赋值，并直接检验原相继式确实被它反驳。

</div>

<div data-mb-exercise="ch12-ex04">

**练习 12.4。** 在有两个信息状态 $w_0\le w_1$ 的 Kripke 模型中，只在 $w_1$ 强迫 $p$，且无状态强迫 $\bot$。按直觉主义规则解释 $\neg p=p\to\bot$ 与析取，说明 $w_0$ 为什么不强迫 $p\lor\neg p$。这与练习 12.1 是否矛盾？

</div>

<div data-mb-exercise="ch12-ex05">

**练习 12.5。** 以 $p$ 为切公式说明 $p\land q\Rightarrow p$ 和 $p\Rightarrow p\lor r$ 的证明可组合成 $p\land q\Rightarrow p\lor r$。然后直接写一棵后者的无切树，并列出它用到的子公式。

</div>
