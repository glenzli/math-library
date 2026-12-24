# 第二十六章　有限 Kripke 框架上的核，究竟保留了哪些世界

双重否定在有限框架上只需察看极大世界，但那只是一个核。也可能想保留某些中间点，或者把另一条分支的世界完全略去。给定一组被保留的世界，哪些原真值应被当成相同，哪些蕴涵还能保持？反过来，若只给一个抽象的核，它一定可以从这种选择还原吗？关键是让每个世界都接受一次最简单的测试：在恰好排除它及其前驱时，核会不会又把它放回来？

## 26.1 从被保留的未来重建真值

设 $P$ 是有限非空偏序，记 $\operatorname{Up}(P)$ 为其上集的 Heyting 代数，$\uparrow x=\{y:x\le y\}$。上集 $U$ 满足 $x\in U$、$x\le y$ 蕴含 $y\in U$，并且
$$
 U\to V=\{x:\uparrow x\cap U\subseteq V\}.
$$
沿用[第十章](10_heyting_nuclei_and_double_negation.md)的术语：核是单调、扩张、幂等且保持二元交的自映射。给任意子集 $S\subseteq P$（不要求是上集），定义
$$
 j_S(U)=\{x\in P:\uparrow x\cap S\subseteq U\}.
 \tag{26.1}
$$
直观上，$x$ 是否在新真值里，只需看它的所有被保留的未来是否已经在原真值里；若没有任何被保留的未来，这个条件自动成立。

**命题 26.1（子集所给的核）。** $j_S$ 是核，并满足 $j_S(U)\cap S=U\cap S$。其固定点的 Heyting 代数，与赋予继承偏序的 $S$ 的上集代数 $\operatorname{Up}(S)$ 同构。

**证明。** 当 $x\le y$ 时，$\uparrow y\cap S\subseteq\uparrow x\cap S$，故 (26.1) 产生上集。扩张性来自 $U$ 向上闭；单调性与保交由包含关系直接得到。在 $s\in S$ 处，若 $s\notin U$，它自身就是 (26.1) 的反例；若 $s\in U$，扩张性保留它。因此核应用前后与 $S$ 的交相同。公式只读取和 $S$ 的交，再应用一次当然不变，故幂等。

若 $V$ 为 $S$ 的上集，把它延拓成 $E(V)=\{x:\uparrow x\cap S\subseteq V\}$。当 $s\in S$ 时，这个条件恰等于 $s\in V$，所以 $E(V)\cap S=V$，而且 $j_S(E(V))=E(V)$。反向若 $U$ 固定，$E(U\cap S)=j_S(U)=U$。限制与延拓互为保序逆映射，所以是序同构；有界格运算和作为合取右伴随的蕴涵均由序决定，故它也是 Heyting 代数同构。特别地 $S=\varnothing$ 时，固定点只剩 $P$，对应只有一个元素的上集代数。

## 26.2 用逐点测试找回任何核

记 $\downarrow s=\{x:x\le s\}$，令 $D_s=P\setminus\downarrow s$。这是不含 $s$ 的最大上集：若上集含有某个 $x\le s$，它也必须含 $s$。

**定理 26.2（有限框架的核分类）。** $\operatorname{Up}(P)$ 上每个核 $j$ 唯一地等于某个 $j_S$，其中
$$
 S=\{s\in P:s\notin j(D_s)\}.
 \tag{26.2}
$$
若以逐点包含给核排序，则 $j_S\le j_T$ 当且仅当 $T\subseteq S$。

**证明。** 对 $s\in S$，若 $s\notin U$，则 $U\subseteq D_s$，故 $s\notin j(U)$；若 $s\in U$，则 $s\in j(U)$。于是 $j(U)\cap S=U\cap S$；并且 $j(U)$ 向上闭，所以每个 $x\in j(U)$ 的所有 $S$ 中未来都已落在 $U$，即 $j(U)\subseteq j_S(U)$。

反过来，若 $x\notin j(U)$，在 $\uparrow x\setminus j(U)$ 中取一个极大元素 $s$，这是有限性用到的地方。$s$ 的每个严格未来都在 $j(U)$，且都属于 $D_s$，于是
$$
 \uparrow s\cap j(U)=\uparrow s\cap D_s=\uparrow s\setminus\{s\}.
$$
若 $s\in j(D_s)$，也有 $s\in j(\uparrow s)$，由保交和幂等性得到
$$
 s\in j(D_s)\cap j(\uparrow s)
  =j(j(U)\cap\uparrow s)
  =j(U)\cap j(\uparrow s),
$$
矛盾。故 $s\in S$ 且 $s\notin U$，又 $x\le s$，这使 $x\notin j_S(U)$。从而 $j=j_S$。

由 (26.1)，测试 $j_S(D_s)$ 是否含 $s$，唯一可能的反例是 $s$ 自身：它的严格未来都在 $D_s$。因此这个测试恰好找回 $S$，唯一性成立。如果 $T\subseteq S$，检查的未来较少，直接得 $j_S(U)\subseteq j_T(U)$。如果有 $s\in T\setminus S$，就有 $s\in j_S(D_s)$ 而 $s\notin j_T(D_s)$，所以逐点包含失败。

于是有限框架上核的数目为 $2^{|P|}$。若按逐点序取上确界，$j_S,j_T$ 的最小共同上界是 $j_{S\cap T}$；最大共同下界是 $j_{S\cup T}$。这是核的序，不是逐点作上集的原并。

## 26.3 何时连原蕴涵也保存

**命题 26.3（保蕴涵的判据）。** 把 $j_S$ 看作进入其固定点代数的映射，它保持 Heyting 蕴涵，当且仅当 $S$ 是 $P$ 的上集。

**证明。** 由命题 26.1 的同构，这等价于限制映射 $U\mapsto U\cap S$ 保蕴涵。若 $S$ 为上集，则对任意 $s\in S$，它在 $S$ 中和在 $P$ 中具有相同的未来；所以 $s$ 处的任一蕴涵检查在限制前后相同。反过来，若 $S$ 不是上集，取 $s\in S$、$s\le x$ 而 $x\notin S$。令 $U=\uparrow x$、$V=\uparrow x\setminus\{x\}$，它们都是 $P$ 的上集。在 $S$ 上的限制相同，故限制后的 $U\to V$ 检查若用这两个相同真值计算，将在整个 $S$ 成立。但原来的蕴涵在 $s$ 失败，因为可在其未来 $x$ 看见 $U$ 而看不见 $V$。因此限制不保蕴涵。

所以即使固定点仍是一套完整的 Heyting 代数，也不能一概把从原代数到固定点的映射当成 Heyting 同态。问题恰在于：选中的某个世界是否仍看见它所有的未来。

## 习题

[查看本章题解](SOLUTIONS.md#第二十六章)

<div data-mb-exercise="ch26-ex01">

**练习 26.1。** 设 $P$ 由根 $r$ 与两个不可比的极大点 $m,n$ 组成。求核的总数。对 $S=\{m\}$，列出所有可能的固定真值，并算出 $j_S(\varnothing)$。

</div>

<div data-mb-exercise="ch26-ex02">

**练习 26.2。** 设 $M$ 为任一有限框架的全体极大点。直接用 (26.1) 和上集的否定计算，证明 $j_M(U)=\neg\neg U$。由此说明该核为什么保蕴涵。

</div>

<div data-mb-exercise="ch26-ex03">

**练习 26.3。** 固定一个上集 $A\subseteq P$。证明 $j_A(U)=A\to U$、$j_{P\setminus A}(U)=A\cup U$。分别判断这两个核何时保持蕴涵。

</div>

<div data-mb-exercise="ch26-ex04">

**练习 26.4。** 对 $n$ 点非空有限链，分别数出核的总数与保蕴涵的核数。限制到保蕴涵的核以后，它们的序呈什么形状？

</div>

<div data-mb-exercise="ch26-ex05">

**练习 26.5。** 证明 $j_S(U)=j_S(V)$ 当且仅当 $U\cap S=V\cap S$。若 $s\notin S$，构造只相差这一个世界的两个不同上集被 $j_S$ 合并；由此刻画哪些 $j_S$ 是单射。

</div>
