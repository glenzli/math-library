# 第八章　从无切树抽取正片段插值式

已知前件 $p\land r$，再交给对方一个前件 $q$，对方能推出 $(p\land q)\lor s$。如果交接的消息不能提到只由第一边使用的字母 $r$，可以只传 $p$。第一边能证明 $p$，第二边用 $p,q$ 仍能得到原结论。消息 $p$ 是一个中间公式，但它不是随便选的：它不说第一边独有的内容，也不提前替第二边断言它自己的前提。本章把这一要求落实为一条相继式规则上的构造。

## 8.1 前件分成两边

**定义 8.1（带常元的正片段）。** 把第七章的 $\mathcal P$ 增加两个常元 $\top,\bot$，保留有限多重集前件、单后件和原规则，再加
$$
\overline{\Gamma\Rightarrow\top}\;(\top R)
\qquad
\overline{\Gamma,\bot\Rightarrow C}\;(\bot L)
\qquad
\frac{\Gamma\Rightarrow C}{\Gamma,\top\Rightarrow C}\;(\top L).
$$
得到的无切演算记为 $\mathcal P^{\pm}$。赋值令 $\top$ 取 $1$、$\bot$ 取 $0$。公式或前件的原子字母集合记为 $\operatorname{At}(-)$，两常元不含原子。前件的分割 $\Gamma_1;\Gamma_2$ 指将每一次出现分配到两边之一，使原前件为 $\Gamma_1,\Gamma_2$；同一个公式的两个副本可以分到不同边。

**引理 8.2（弱化与正片段证明搜索）。** 在 $\mathcal P^{\pm}$ 中，把固定的前件多重集添到一棵树的每个前件中，是保高度弱化。并且 $\Gamma\Rightarrow C$ 有无切推导，当且仅当 $\Gamma\models C$。

**证明。** 在初始式中，原子匹配、左侧出现 $\bot$ 和右侧为 $\top$ 的条件都不受旁项影响。所有非初始规则的前提和结论中，未被处理的前件完全照抄；同时添入固定多重集，不会改变被处理公式的那一次出现。故得到同形树，高度不变。

可靠性按命题 7.3 的归纳，再检验三条新规则：$\top$ 永远为真，含 $\bot$ 的左端没有满足它的赋值，添入 $\top$ 不改变满足赋值。为得完备性，向上处理左端的非原子项。若有 $\bot$ 直接闭合；$\top$ 先删掉，成功后加回 $\top L$；合取左拆两项，析取左开两支。沿每个未闭合的递归分支，左端的联结词数与常元次数之和严格下降。到左端全为原子时，照引理 7.4 用最小赋值计算右式；遇 $\top$ 用 $\top R$，遇 $\bot$ 则该任务失败，因为该最小赋值满足全部原子前件而使 $\bot$ 为假。其余右式照旧按结构构造推导或给出反赋值。分支上的反赋值能原路返回：被删的 $\top$ 仍真，拆出的合取两项都真，析取只需所处分支的一项真。因此若原序列语义成立，就不可能以反赋值结束，必返回一棵无切树。$\square$

## 8.2 逐条规则抽取消息

**定理 8.3（前件分割插值）。** 给定一棵 $\mathcal P^{\pm}$ 的无切树 $D$，端序列为 $\Gamma_1,\Gamma_2\Rightarrow C$，并指定前件的分割 $\Gamma_1;\Gamma_2$，可构造公式 $I$ 与两棵无切树
$$
\Gamma_1\Rightarrow I,\qquad \Gamma_2,I\Rightarrow C,
$$
且
$$
\operatorname{At}(I)\subseteq
\operatorname{At}(\Gamma_1)\cap
\bigl(\operatorname{At}(\Gamma_2)\cup\operatorname{At}(C)\bigr).
$$
把公式的原子、常元及每个联结词各记作一个结点，则构造出的 $I$ 的结点数不超过 $D$ 的推导结点数（初始式也计一个结点）。

**证明。** 同时构造两棵树，按 $D$ 的末规则归纳。公式出现从结论进入前提时保留原来的边；若某次左式被分解，它的分量继承该次出现的边。为简记，分别用「左证」「右证」指新造的 $\Gamma_1\Rightarrow I$ 和 $\Gamma_2,I\Rightarrow C$，不是指原树中画在左边或右边的子树。

**初始式。** 若右端是 $p$，原树用 $\mathrm{Id}$，且 $\Gamma_2$ 含 $p$，取 $I=\top$：左证用 $\top R$，右证用原子匹配。若 $\Gamma_2$ 不含 $p$，该 $p$ 必在 $\Gamma_1$，取 $I=p$，左右都用原子匹配，且 $p$ 也在右端 $C$ 中。如果末步为 $\top R$，取 $I=\top$，两树都用 $\top R$。如果末步为 $\bot L$，且所处理的 $\bot$ 在 $\Gamma_1$，取 $I=\bot$，两树都用 $\bot L$；若该次出现位于 $\Gamma_2$，取 $I=\top$，左证用 $\top R$，右证仍由原来的 $\bot$ 闭合。

**一个前提的规则。** 若末步为 $\land L$ 或 $\top L$，沿用归纳所得 $I$。只在原主公式所在那一边的证明里接回相同的左规则；另一边不动。若末步为 $\lor R_i$，沿用 $I$，把相同的右规则接在右证之后。原子条件成立，因为由前提移到结论，被处理一边可见的字母不会减少：常元不带字母，合取囊括两个分量，析取囊括被选的分量。

**两条右合取任务。** 若末步是 $\land R$，右端为 $A\land B$。设两个前提的插值式为 $I_A,I_B$，取 $I=I_A\land I_B$。用 $\land R$ 合两棵左证。对于两个右证 $\Gamma_2,I_A\Rightarrow A$、$\Gamma_2,I_B\Rightarrow B$，各添入缺少的另一项，再分别用 $\land L$ 把 $I_A,I_B$ 合为一次 $I$，这样两树都有同一前件 $\Gamma_2,I$。接 $\land R$ 即可。$A,B$ 的字母都在 $A\land B$ 中，故两插值式的字母合起来仍合法。

**左析取，但主公式在第一边。** 写 $\Gamma_1=\Gamma'_1,A\lor B$。两支分别给出 $\Gamma'_1,A\Rightarrow I_A$ 与 $\Gamma'_1,B\Rightarrow I_B$，及各自的右证。取 $I=I_A\lor I_B$。各支左证先用对应的 $\lor R_i$ 得同一个 $I$，再用 $\lor L$ 合回 $\Gamma'_1,A\lor B\Rightarrow I$。两棵右证则可直接用 $\lor L$ 合成 $\Gamma_2,I_A\lor I_B\Rightarrow C$。两个插值式的字母都在原来的公共集合里，因为第一边的 $A\lor B$ 囊括了两分量。

**左析取，但主公式在第二边。** 写 $\Gamma_2=\Gamma'_2,A\lor B$。两支左证有相同前件 $\Gamma_1$，取 $I=I_A\land I_B$，用 $\land R$ 合起。右证分别为 $\Gamma'_2,A,I_A\Rightarrow C$、$\Gamma'_2,B,I_B\Rightarrow C$。各补上缺少的插值式，再用 $\land L$ 把 $I_A,I_B$ 合成 $I$，最后用 $\lor L$ 合回 $\Gamma'_2,A\lor B,I\Rightarrow C$。公共字母的限制仍成立，因为原来在第二边出现的 $A$ 或 $B$ 都来自 $A\lor B$。

以上穷尽规则。初始情形给一个结点的公式，一个前提的规则不增加插值式结点，两个前提的规则把所得两式接一个 $\land$ 或 $\lor$。所以公式大小上界随推导结点数的同一次归纳成立。$\square$

这两个左析取情形不同。第一边若有分支，可让每个分支各自交出一份有效消息，接收者需要能处理它们的析取。第二边若有分支，第一边看不到接收者会走哪一路，于是可以同时交出两份消息，用合取保证两支都可继续。

## 8.3 忘掉哪一边的字母

**推论 8.4（正片段的 Craig 插值）。** 若 $A\models B$，其中 $A,B$ 属于本章的带常元正片段，则有公式 $I$，只使用双方共有的原子字母，使 $A\Rightarrow I$ 和 $I\Rightarrow B$ 都有无切推导。

**证明。** 引理 8.2 给出 $A\Rightarrow B$ 的无切树。对分割 $\Gamma_1=\{A\}$、$\Gamma_2=\varnothing$ 用定理 8.3，两棵树及其字母限制恰好是所需结论。$\square$

**例题 8.5（同一结论，分割改变消息）。** 对 $p,q$ 互异，考虑 $p,q\Rightarrow p\land q$ 的树：末步为右合取，两个前提都是 $\mathrm{Id}$。若第一边只有 $p$、第二边只有 $q$，则证明 $p$ 的分支抽出 $p$，证明 $q$ 的分支抽出 $\top$，所以构造给出 $p\land\top$。第一边能证明 $p\land\top$，第二边把它与 $q$ 合用即得 $p\land q$。若把前件两份都分到第一边，两分支分别抽出 $p,q$，于是消息成了 $p\land q$；第二边不再另有前提。分割并不改变原结论，却改变了消息必须承担的内容。

此处的插值构造是 Maehara 型的：在证明树上记录原公式属于哪一边，再在每一步重新装配两份证明。更一般的经典相继式算法及其输出能力见 [Stefan Hetzl 与 Raheleh Jalali，*On the Completeness of Interpolation Algorithms*，第 2 节](https://dmg.tuwien.ac.at/hetzl/research/compinterpol.pdf)。本章的大小界和逐规则论证只针对表中列出的正片段；并没有给出含任意蕴涵、否定或量词的相继式插值算法。

## 习题

[查看本章题解](SOLUTIONS.md#第八章)

<div data-mb-exercise="ch08-ex01">

**练习 8.1。** 取第七章例题 7.6 中的两棵分支推导
$$
p,r\Rightarrow(p\land r)\lor(q\land r),\quad
q,r\Rightarrow(p\land r)\lor(q\land r)
$$
以 $\lor L$ 合回原序列。对分割 $\Gamma_1=\{r\}$、$\Gamma_2=\{p\lor q\}$ 用定理 8.3 的构造逐项算出 $I$，再直接验证可用更短的插值式 $r$。

</div>

<div data-mb-exercise="ch08-ex02">

**练习 8.2。** 取互异原子 $p,q$。对分割 $\{p\};\{q\}$ 及后件 $q$，证明任何满足字母限制的插值式语义上都恒真；对分割 $\{\bot\};\varnothing$ 及后件 $q$，证明任何合格的插值式语义上都恒假。分别给出最简单的插值式和两边推导。

</div>

<div data-mb-exercise="ch08-ex03">

**练习 8.3。** 设 $\Gamma_1,\Gamma_2\models C$。不用归纳原证明树，另构造一个插值式：先把 $\Gamma_1$ 合为 $F$（空前件用 $\top$），再把只出现在第一边而不出现在 $\Gamma_2,C$ 的每个字母统一替换为 $\top$。证明所得公式满足定理 8.3 的两条可推导性和字母条件。对 $F=(p\land q)\lor r$、$\Gamma_2$ 为空、$C=p\lor r$ 算出所得式，取 $p,q,r$ 互异。

</div>

<div data-mb-exercise="ch08-ex04">

**练习 8.4。** 对分割 $\{p\land(q\land r)\};\{s\}$ 与后件 $(p\lor q)\land s$，找出两个在所有赋值下不等价的插值式。分别说明左右证明怎样得到，并给出使两式真值不同的赋值。

</div>

<div data-mb-exercise="ch08-ex05">

**练习 8.5。** 设原树 $D$ 的高度为 $h$，按第五章的约定初始式高度为 $0$。证明定理 8.3 的构造所产生的两棵树高度均不超过 $2h$。再给一个 $h=1$ 的例子，使构造的一棵新树确有高度 $2$。

</div>
