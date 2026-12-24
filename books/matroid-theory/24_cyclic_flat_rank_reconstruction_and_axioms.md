# 第二十四章　哪些闭集真正携带相依关系：循环闭集

给一个边集添上一条只起连接作用的桥，会增加秩，却不会带来回路。在闭集里，这种元素可以与承载相依关系的部分分开。只保留那些每条边都处在内部回路中的闭集，集合数有时会明显减少；令人意外的是，只要保留元素的标签和每个这种闭集的秩，就足以恢复原拟阵。这里讨论的正是这种较短的秩记录，以及它何时能够来自一个拟阵。

## 24.1 从一个集合去掉内部的余环元

设 $M$ 是底集 $E$ 上的有限拟阵，秩为 $r$。若 $X\subseteq E$ 是回路的并，称 $X$ **循环**，约定空并也循环。用 $\operatorname{cyc}(X)$ 表示完全包含在 $X$ 中的回路之并；若 $X$ 同时闭且循环，称为**循环闭集**，记它们的族为 $\mathcal Z(M)$。记 $X-e=X\setminus\{e\}$，$X+e=X\cup\{e\}$。

元素 $e\in X$ 不在 $X$ 的任何回路中，当且仅当 $r(X-e)=r(X)-1$。为看清这一点，若 $e$ 在一个内部回路 $C$ 中，则 $e$ 已在 $C-e$ 的闭包中，也在 $X-e$ 的闭包中。如果 $e$ 在 $X-e$ 的闭包中，取 $X-e$ 的一组基，把 $e$ 加到它上面必有一个包含 $e$ 的回路。于是 $X\setminus\operatorname{cyc}(X)$ 恰是限制 $M|X$ 的余环元。每组 $X$ 的基包含这些元素；将它们拿掉，基的剩余部分仍是 $\operatorname{cyc}(X)$ 的基：否则可用里面的一个新元素扩张它，得到比原基更大的独立集，添加余环元不会造成回路。故

$$
r(X)=r(\operatorname{cyc}(X))+|X\setminus\operatorname{cyc}(X)|.
$$

当 $F$ 是闭集时，$\operatorname{cyc}(F)$ 也是闭集。因为它的闭包留在 $F$ 中；而 $e\in F\setminus\operatorname{cyc}(F)$ 不在 $F-e$ 的闭包内，更不在较小的 $\operatorname{cyc}(F)$ 的闭包内。另一个方向上，循环集 $X$ 的闭包仍循环：每个新元素 $e$ 由 $X$ 张成，存在一个包含 $e$ 且位于 $X+e$ 中的回路。由此对循环闭集 $F,G$ 得到

$$
F\wedge G=\operatorname{cyc}(F\cap G),\qquad
F\vee G=\operatorname{cl}(F\cup G).
$$

左式是最大的循环闭下界，右式是最小的循环闭上界。因此 $\mathcal Z(M)$ 是格；与第九章全部闭集的格相比，交之后可能还要去掉内部的余环元。最小元是所有环元构成的 $\operatorname{cl}(\varnothing)$，最大元是 $\operatorname{cyc}(E)$；后者不一定是整个底集。

## 24.2 用循环闭集重建所有秩

**定理 24.1（秩的最小表达）。** 对任意 $X\subseteq E$，

$$
r(X)=\min_{Z\in\mathcal Z(M)}\bigl(r(Z)+|X\setminus Z|\bigr).
$$

**证明。** 对任意 $Z$，先以 $Z$ 张成的秩为基准，再加入 $X\setminus Z$，每项最多增加一秩。因此右边各候选都不小于 $r(X)$。为取到等号，令 $F=\operatorname{cl}(X)$、$Z=\operatorname{cyc}(F)$。限制 $M|F$ 的每个余环元都必须属于 $X$，因为 $X$ 含有 $F$ 的一组基。因此 $F\setminus Z=X\setminus Z$。上一节的秩分解给 $r(X)=r(F)=r(Z)+|X\setminus Z|$。

由此，一个独立集 $I$ 可以只查不等式 $|I\cap Z|\le r(Z)$ 对所有循环闭集是否成立；整个拟阵还可以从哪些集合满足这套不等式直接重建。注意这里保留的是 $E$ 的真实子集 $Z$，不是忘掉元素标签后的一张抽象格图。

## 24.3 什么样的记录可以来自拟阵

**定理 24.2（Bonin–de Mier 循环闭集公理）。** 给定有限集 $E$，设 $\mathcal Z\subseteq 2^E$ 非空，$\rho:\mathcal Z\to\mathbb Z$。它们恰为某个拟阵的循环闭集族及限制秩，当且仅当：

1. $\mathcal Z$ 按包含是格，最小元 $Z_{\min}$ 满足 $\rho(Z_{\min})=0$。
2. 若 $F\subsetneq G$ 同在 $\mathcal Z$，则 $0<\rho(G)-\rho(F)<|G\setminus F|$。
3. 对任意 $F,G\in\mathcal Z$，有

$$
\rho(F)+\rho(G)\ge
\rho(F\vee G)+\rho(F\wedge G)+|(F\cap G)\setminus(F\wedge G)|.
$$

**证明（必要性）。** 第一条由前面计算格运算可得。若 $F\subsetneq G$，$F$ 闭导致添进任一 $e\in G\setminus F$ 秩都增加，故秩差为正；而 $G$ 循环使 $r(G-e)=r(G)$，故秩差至多 $|G\setminus F|-1$。第三条来自秩次模性：并的秩就是格并的秩，交的秩由格交的秩加上删去的余环元数给出。后一项若被省略，便没有准确写下原本的次模不等式。

**证明（充分性）。** 对任意 $X\subseteq E$ 定义

$$
R(X)=\min_{Z\in\mathcal Z}\bigl(\rho(Z)+|X\setminus Z|\bigr).
$$

由最小元与条件 2，每个 $\rho(Z)$ 非负。因而 $R(\varnothing)=0$，且 $R(X)\le |X|$。它单调且每添一项至多增加一。为证次模性，取 $X,Y$ 的一个最优候选分别为 $F,G$，并记 $P=F\vee G$、$Q=F\wedge G$。逐元素看得

$$
|X\setminus F|+|Y\setminus G|+|(F\cap G)\setminus Q|
\ge |(X\cup Y)\setminus P|+|(X\cap Y)\setminus Q|.
$$

在 $P$ 外，两边都是该元素在 $X,Y$ 中出现次数；在 $Q$ 中，右边没有贡献；在 $P\setminus Q$，只有同时在 $X,Y$ 的元素给右边一单位。对此，如果元素也在 $F\cap G$，由左边的第三项支付，否则至少从左边前两项之一支付。现在结合条件 3，得到

$$
R(X)+R(Y)\ge
\rho(P)+|(X\cup Y)\setminus P|+\rho(Q)+|(X\cap Y)\setminus Q|
\ge R(X\cup Y)+R(X\cap Y).
$$

由第四章的秩公理，$R$ 已经是某个拟阵的秩。还要证明没有多造或漏造循环闭集。

固定 $W\in\mathcal Z$。在 $R(W)$ 的候选中，$W$ 给出 $\rho(W)$。任取 $Z\ne W$：若二者可比，条件 2 给 $\rho(Z)+|W\setminus Z|>\rho(W)$。若不可比，令 $Q=W\wedge Z$，$P=W\vee Z$；条件 3 与 $\rho(P)>\rho(W)$ 给

$$
\rho(Z)-\rho(Q)>|(W\cap Z)\setminus Q|.
$$

而 $\rho(W)-\rho(Q)<|W\setminus Q|$，两式相减可得 $\rho(W)-\rho(Z)<|W\setminus Z|$。因此 $W$ 是这里唯一取到 $\rho(W)$ 的候选。添入外部元素时，$W$ 候选值增加一，其余候选从原来至少多一且不下降，所以 $W$ 闭。删去 $W$ 内元素时，$W$ 候选值不变，别的候选最多下降一，故秩不变，$W$ 循环。

反过来，设 $F$ 是这个拟阵的循环闭集，选一个达到 $R(F)$ 的 $Z\in\mathcal Z$。若有 $e\in F\setminus Z$，删去它使该候选值下降一，迫使秩下降，和循环性矛盾。故 $F\subseteq Z$。若这个包含严格，添一个 $Z\setminus F$ 的元素不会提高该候选值，使 $F$ 不是闭集。因此 $F=Z$。最后，唯一性由定理 24.1 的重建式得到。

原始来源：[Bonin 与 de Mier，The Lattice of Cyclic Flats of a Matroid](https://arxiv.org/abs/math/0505689)。这里把充分性直接写成秩次模性的逐元素验证。

## 习题

[本章习题解答](SOLUTIONS.md#第二十四章)

<div data-mb-exercise="ch24-ex01">

**练习 24.1。** 求均匀拟阵 $U_{r,n}$ 的全部循环闭集及其秩，分开讨论 $r=0$、$r=n$、$0<r<n$。用最小式验算最后一种情形的秩。

</div>

<div data-mb-exercise="ch24-ex02">

**练习 24.2。** 图的边为 $12,13,23,14,24$。两个三角形对应的循环闭集是什么？求它们的格交、格并，说明为什么第三条公理的修正项不为零。列出该图拟阵的全部循环闭集。

</div>

<div data-mb-exercise="ch24-ex03">

**练习 24.3。** 设拟阵由一组环元 $L$、互不相交且各至少含两项的秩一块 $B_1,\dots,B_m$，及一个余环元 $b$ 作直和。找出循环闭集，并逐块把秩的最小式化成熟悉的分块秩公式。

</div>

<div data-mb-exercise="ch24-ex04">

**练习 24.4。** 令 $E=\{a,b,c,d\}$，$\mathcal Z=\{\varnothing,\{a,b\},\{a,c\},E\}$，为这四个集合依次赋秩 $0,1,1,2$。前两条公理是否成立？找出第三条失败之处，直接计算最小式在哪对集合上违反次模性。

</div>

<div data-mb-exercise="ch24-ex05">

**练习 24.5。** 用对偶秩公式证明：$F$ 是 $M$ 的循环闭集，当且仅当 $E\setminus F$ 是 $M^*$ 的循环闭集。给出其对偶秩，并说明这个对应怎样交换格交与格并。

</div>
