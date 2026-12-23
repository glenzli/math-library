# 第十七章　只取可定义的子集：从有限集进入可构造层

累积层级的下一步是取幂集，不问一个子集怎样描述。如果改成只取在本层内部可以用一条公式写出的子集，会少掉哪些集合？有限层里，任意子集都能点名，两个办法其实一样；第一次有差别的是收进所有遗传有限集之后。本章在 ZF 内从头搭出两条层级之间的关系，也说明漏过这一层并不等于永远不能构造。

## 17.1　定义允许用本层已有的参数

在集合论语言 $\{\in,=\}$ 中，对集合 $M$ 记
$$
\operatorname{Def}(M)=\bigl\{\{z\in M:(M,\in)\models\varphi(z,\vec a)\}:
  \varphi \text{ 为一阶公式},\ \vec a\in M^{<\omega}\bigr\}.
$$
在这里 $\varphi$ 的自由变元只许从指示元 $z$ 和参数槽取，公式不必用上每个参数。关系是 $M$ 上继承的成员关系，所有量词都在结构 $M$ 内取值。外部的任意子集 $B\subseteq M$ 不能拿来充当参数，除非它已是 $M$ 的一个元素。空域单独约定 $\operatorname{Def}(\varnothing)=\{\varnothing\}$，不用把空结构当作通常的一阶非空模型。

该操作确实给出一个集合，也可用带参数 $M$ 的统一集合论公式描述。具体地，将变量和逻辑符号用自然数编号，公式就是受语法约束的有限符号串。给定一条公式及相应的变量表，在它的有限语法树上，自底向上给每个节点标记满足该子式的赋值集合。原子节点从 $M$ 的等号与成员关系取得；取否定是在相同赋值空间里取补，合取取交，存在量词把一个赋值槽投影掉。在合取两边的自由变元表不同时，先各自扩到两个表的并。每一步都是集合操作。对有限语法树要求存在这样的节点标记，并按语法归纳知道标记唯一，便给出统一的集合结构满足关系。最后以分离公理从 $\mathcal P(M)$ 挑出有这种定义的子集。这个说明只处理**集合大小的结构**，没有定义全体集合的统一真理谓词。

沿用[第十三章](13_ordinals_and_transfinite_recursion.md)的递归，定义
$$
L_0=\varnothing,\qquad
L_{\alpha+1}=\operatorname{Def}(L_\alpha),\qquad
L_\lambda=\bigcup_{\alpha<\lambda}L_\alpha
\quad(\lambda\ne0\text{ 为极限序数}).
\tag{17.1}
$$
任意给定长度都有唯一的递归初段，重叠时一致，因此 (17.1) 同时给出了各层。称属于某层 $L_\alpha$ 的集合为可构造集；所有可构造集形成的类记为 $L$。与[第十五章](15_cumulative_hierarchy_and_rank.md)的 $V_\alpha$ 对比，只有后继步把幂集换成了 $\operatorname{Def}$。定义及以下基本性质可对照 [Andrew Marks 的集合论讲义，第20节](https://www.math.ucla.edu/~marks/notes/set_theory_notes.pdf#page=78)。

## 17.2　上一层不仅不会丢掉，序数还恰好走到层号

**定理 17.1（传递性和序数刻度）。** 在 ZF 中，每个 $L_\alpha$ 都传递；若 $\alpha\le\beta$，则 $L_\alpha\subseteq L_\beta$；并且
$$
L_\alpha\subseteq V_\alpha,\qquad
L_\alpha\cap\operatorname{Ord}=\alpha .
\tag{17.2}
$$

**证明。** 若 $M$ 传递，那么每个 $a\in M$ 都等于 $\{z\in M:z\in a\}$，故 $M\subseteq\operatorname{Def}(M)$。另一方面，$\operatorname{Def}(M)$ 中的任一成员是 $M$ 的子集；其元素落在 $M$ 里，也就落在 $\operatorname{Def}(M)$ 里。因此后继层仍传递且包含上一层。在极限处，递增层的并传递、包含每个较低的层。由超限归纳得到前两项。对 $L_\alpha\subseteq V_\alpha$ 再归纳：后继步中一个 $L_\alpha$ 的可定义子集当然是 $V_\alpha$ 的子集；极限步取并。

序数可以用有界公式辨认。要求 $z$ 传递，而且 $\in$ 在 $z$ 上满足严格线序的传递律、三歧关系和反自反性，这些条件的量词都可限制在 $z$ 或其元素里。由正则公理，这样的线序在每个非空子集上都有成员极小者，因此是良序；传递且被 $\in$ 良序的集合正是序数。故按[第十六章](16_bounded_absoluteness_and_finite_reflection.md)的有界绝对性，在任意非空传递层中，这条公式认出的恰是本层中的真实序数。

现在归纳来求序数部分，零层结论直接。若 $L_\alpha\cap\operatorname{Ord}=\alpha$，则 $\alpha$ 是由上述有界公式从 $L_\alpha$ 选出的子集（在零层用空域约定），故 $\alpha\in L_{\alpha+1}$。旧序数都保留；若 $\delta\in L_{\alpha+1}$ 也是序数，则 $\delta\subseteq L_\alpha$，而 $\delta$ 的每个成员都是序数，所以 $\delta\subseteq\alpha$，即 $\delta\le\alpha$。因此刚好添入 $\alpha$。极限处序数部分是先前所有序数部分的并，等于极限序数本身。

特别地，$L_\alpha$ 自身是 $\{z\in L_\alpha:z=z\}$，所以 $L_\alpha\in L_{\alpha+1}$。但正则公理排除 $L_\alpha\in L_\alpha$。这里既有 $L_\alpha\subsetneq L_{\alpha+1}$，也有 $L_\alpha\in L_{\alpha+1}$，两个结论的关系符号不同。

## 17.3　第一次真正漏掉子集在哪一层

**命题 17.2（首次严格差异）。** 对所有自然数 $n$，$L_n=V_n$；并且 $L_\omega=V_\omega$，但 $L_{\omega+1}\subsetneq V_{\omega+1}$。

**证明。** 对任一有限 $M$，每个非空子集 $\{a_1,\ldots,a_j\}$ 都可在 $M$ 内由 $z=a_1\lor\cdots\lor z=a_j$ 定义；空子集用矛盾式，空域按约定。故 $\operatorname{Def}(M)=\mathcal P(M)$。$V_n$ 每层有限，在 (17.1) 中按自然数归纳便得 $L_n=V_n$，取并得到 $\omega$ 层相等。

这个并可数：从空表出发，给每一有限层按前一层的子集取值表递归编号。一个元素可以由它首次出现的层号和层内编号这一对自然数编码；反过来，其中有全部有限序数，故它是可数无限集。该层也称遗传有限集的集合：本层中的每个集合都与它向下各级的成员同在某个有限传递层里，故其成员闭包有限；反过来，若成员闭包有限，沿成员关系的有限无环图从下往上就能把它放入某个有限层。对可数的 $L_\omega$，可数条公式和每条的有限参数元组仅有可数多种组合，所以 $\operatorname{Def}(L_\omega)$ 至多可数，且它包含无限的 $L_\omega$。另一方面 $V_{\omega+1}=\mathcal P(V_\omega)$ 由 Cantor 定理不可数。严格包含随即得到。

例如 $\omega$ 是 $L_\omega$ 中所有序数构成的集合，所以 $\omega\in L_{\omega+1}$，而 $\omega\notin L_\omega$。第一次差异说明在这一层只取了少量子集；它不说明漏过的每个子集都不属于更高的 $L_\alpha$，也没有判定 $L$ 是否等于全体集合。

## 习题

[查看本章题解](SOLUTIONS.md#第十七章)

<div data-mb-exercise="ch17-ex01">

**练习 17.1。** 写出 $L_0,L_1,L_2,L_3$。对 $L_3$ 中每个集合，写一条在 $L_2$ 中给出它的公式，允许使用本层参数。

</div>

<div data-mb-exercise="ch17-ex02">

**练习 17.2。** 设 $M=\{\{\varnothing\}\}$。直接算出 $\operatorname{Def}(M)$，证明 $M\nsubseteq\operatorname{Def}(M)$，并指出定理 17.1 的后继步为何不能直接用于这个 $M$。

</div>

<div data-mb-exercise="ch17-ex03">

**练习 17.3。** 对任意序数 $\alpha$，证明集合 $\alpha$ 首次出现于 $L_{\alpha+1}$。再分别解释为什么 $L_\alpha$ 自身首次出现于 $L_{\alpha+1}$；应给出不依赖 $\alpha$ 本身属于该层的理由。

</div>

<div data-mb-exercise="ch17-ex04">

**练习 17.4。** 在 $L_\omega$ 内用一阶公式定义偶数有限序数的集合。用分成若干不重叠二元组的办法写出公式条件，并证明这个集合属于 $L_{\omega+1}$ 但不属于 $L_\omega$。

</div>

<div data-mb-exercise="ch17-ex05">

**练习 17.5。** 证明 $\operatorname{Def}$ 对传递集合的一般包含关系并不单调。提示：对任意 $S\subseteq\{2,3,\ldots\}$，考虑传递集合 $M_S=\omega\cup\{\{n\}:n\in S\}$，并用对角法选出不在 $\operatorname{Def}(L_\omega)$ 的一个 $M_S$。

</div>
