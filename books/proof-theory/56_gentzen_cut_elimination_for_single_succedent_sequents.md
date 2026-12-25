# 第五十六章　一阶单后件相继式怎样逐步消去切

第一棵树用一个任取的名字 $a$ 证明 $P(a)$，再推出 $\forall x P(x)$。第二棵树拿到这个全称句，马上用其中的 $P(f(b))$。把两棵树接在一起后，可以跳过全称句，让第一棵树直接处理 $f(b)$。但如果第一棵树内部还有给别的对象临时起的名字，就要先检查代入会不会把两个用途混在一起。命题联结词也有类似的困难。把一个蕴涵切入已有推导时，可能先要把同一刀移到更矮的树上，再把它拆成前件和后件两刀。

## 56.1 保留左主公式的单后件演算

取无等号的一阶语言，关系和函数符号均为有限元，常量是零元函数。另有可数无穷多个保留作本征参数的常量，称为**参数**。项由变量、常量、参数和函数构成。公式由关系原子、$\bot,\top,\land,\lor,\to,\forall,\exists$ 生成，$\neg A$ 记作 $A\to\bot$。量词只绑定变量，公式按束缚变量的改名识别。$A[t/x]$ 表示以项 $t$ 对 $A$ 中自由的 $x$ 作避捕获代换。

**定义 56.1（集合相继式）。** $\Gamma\Rightarrow C$ 的前件 $\Gamma$ 是有限公式集，后件恰有一个公式。$\Gamma,A,B$ 表示 $\Gamma\cup\{A,B\}$。一棵推导是有限树，高度为从端相继式到叶子的最长步数。以下三种叶子高度为零。

$$
\Gamma\Rightarrow C\ (C\in\Gamma),\qquad
\Gamma\Rightarrow C\ (\bot\in\Gamma),\qquad
\Gamma\Rightarrow\top.
$$

右规则由后件确定需要的前提。

| 后件及规则 | 前提相继式 | 条件 |
| --- | --- | --- |
| $\Gamma\Rightarrow A\land B$，$\land R$ | $\Gamma\Rightarrow A$ 和 $\Gamma\Rightarrow B$ | |
| $\Gamma\Rightarrow A_1\lor A_2$，$\lor R_i$ | $\Gamma\Rightarrow A_i$ | $i=1$ 或 $2$ |
| $\Gamma\Rightarrow A\to B$，$\to R$ | $\Gamma,A\Rightarrow B$ | |
| $\Gamma\Rightarrow\forall x A$，$\forall R$ | $\Gamma\Rightarrow A[a/x]$ | 参数 $a$ 不在结论中出现 |
| $\Gamma\Rightarrow\exists x A$，$\exists R$ | $\Gamma\Rightarrow A[t/x]$ | $t$ 为任意项 |

左规则均以下表的 $\Gamma\Rightarrow C$ 为结论，主公式已经在 $\Gamma$ 中，并保留在所有前提。这延续了[第十章](10_implicational_cut_elimination_through_normal_forms.md)的蕴涵左规则。

| 左主公式及规则 | 前提相继式 | 条件 |
| --- | --- | --- |
| $A\land B\in\Gamma$，$\land L$ | $\Gamma,A,B\Rightarrow C$ | |
| $A\lor B\in\Gamma$，$\lor L$ | $\Gamma,A\Rightarrow C$ 和 $\Gamma,B\Rightarrow C$ | |
| $A\to B\in\Gamma$，$\to L$ | $\Gamma\Rightarrow A$ 和 $\Gamma,B\Rightarrow C$ | |
| $\forall x A\in\Gamma$，$\forall L$ | $\Gamma,A[t/x]\Rightarrow C$ | $t$ 为任意项 |
| $\exists x A\in\Gamma$，$\exists L$ | $\Gamma,A[a/x]\Rightarrow C$ | 参数 $a$ 不在结论中出现 |

记所得演算为 $\mathcal S$。其中没有独立的 $\top L$，因为添上 $\top$ 前提是弱化的一种情形。$\bot$ 右侧也没有引入规则。$\forall R$ 和 $\exists L$ 使用的鲜参数叫作本征参数。鲜性检查包括整个结论，特别包括 $\exists L$ 的后件 $C$。

## 56.2 改名、代入与增添背景

**引理 56.2（本征参数改名与项代换）。** 在任一 $\forall R$ 或 $\exists L$ 节点，可将其本征参数 $b$ 在前提子树里一致改成整个推导中未出现的参数，保持结论和树高。若一棵无切树推出 $\Gamma\Rightarrow C$，则将指定参数 $a$ 避捕获地代换为任意项 $t$ 后，有一棵等高的无切树推出 $\Gamma[t/a]\Rightarrow C[t/a]$。对上下文的代换按各公式逐项进行，结果仍取集合。

**证明。** 改名时只重命名前提子树。参数没有量词绑定，交换 $b$ 与未用过的新参数是符号的双射，所有规则的形状和鲜性条件仍成立，而当前结论没有 $b$，所以结论不变。

为做代换，先用改名把树中每次引入的本征参数移到 $a$ 与 $t$ 的参数之外，必要时也把公式的束缚变量改到 $t$ 的自由变量之外。然后逐节点代换。三个初始式保留原来的闭合条件，命题规则也保持，因为代换进入各分量且保留上下文的包含关系。对于量词规则，可以先将所绑定的变量 $x$ 取为不在 $t$ 中自由出现。此时

$$
(A[u/x])[t/a]=(A[t/a])[u[t/a]/x]
$$

成立至多差束缚变量改名。对原子，这是在各项上先后作两次代换的等式，逐项区分变量 $x$、参数 $a$ 及其他符号可得。对联结词递归进入分量，对量词先改开束缚变量，再在它的体内递归。故 $\forall L$ 与 $\exists R$ 中原来用项 $u$ 的步骤现在用 $u[t/a]$。对 $\forall R$ 和 $\exists L$，其改名后的本征参数 $b$ 不出现在 $t$ 中，本身也不同于 $a$，所以实例仍以 $b$ 代入，结论也没有添入 $b$。所有节点原位保留，树高相同。

**引理 56.3（保高度弱化）。** 若 $\Gamma\Rightarrow C$ 有一棵无切树，任给有限公式集 $\Delta$，有一棵高度不超过原树的无切树推出 $\Gamma,\Delta\Rightarrow C$。

**证明。** 对树高归纳。初始式扩大前件后仍是初始式。命题右规则和 $\exists R$ 的前提都只用同一扩大的背景，或再加上原规则指定的前件。左规则把同一背景扩到每个前提，左主公式仍在扩大后的集合中。遇到 $\forall R$ 或 $\exists L$，先按引理 56.2 让本征参数也避开 $\Delta$，再扩大前提树、接回末步。各分支高度都不增加，所以重接仍在旧高度内。

**引理 56.4（矛盾后件）。** 若 $\Gamma\Rightarrow\bot$ 有无切树，则对任意 $C$，$\Gamma\Rightarrow C$ 有不高于原树的无切树。

**证明。** 对原树高度归纳。若末步是初始式，必有 $\bot\in\Gamma$，用矛盾左初始式即可。没有右规则能引入 $\bot$。若末步是左规则，把继承后件 $\bot$ 的前提用归纳假设改成后件 $C$，而 $\to L$ 的第一个前提原样保留。若经 $\exists L$，先让本征参数还避开新的后件 $C$。各步于是仍可重接，且不增高。

## 56.3 先减公式的级数，再比较树高

定义公式的级数 $r(F)$ 为联结词和量词的个数，原子及 $\bot,\top$ 取零。项中的函数符号不计入级数，故代入项不会改变公式的级数。

**定理 56.5（同背景切）。** 给定 $\mathcal S$ 中两棵无切树

$$
D:\Gamma\Rightarrow F,\qquad E:\Gamma,F\Rightarrow C,
$$

可以构造一棵 $\mathcal S$ 中的无切树推出 $\Gamma\Rightarrow C$。

**证明。** 按 $(r(F),h(D)+h(E))$ 的字典序归纳，第一项优先。若 $F\in\Gamma$，直接返回 $E$。若 $\bot\in\Gamma$，用矛盾左初始式。以下可设两式均不在 $\Gamma$ 中。

若 $E$ 为恒等初始式，$C$ 或在 $\Gamma$ 中，或就是 $F$，分别返回恒等初始式或 $D$。若 $E$ 为矛盾左初始式，因 $\bot\notin\Gamma$，必有 $F=\bot$，用引理 56.4。若 $E$ 为 $\top$ 右初始式，所求仍是这一初始式。

若 $E$ 的末步是右规则，或是处理 $\Gamma$ 中一个主公式的左规则，切可以移进它的每个前提。具体地，任意一个前提都写成 $\Gamma,X,F\Rightarrow H$，其中 $X$ 为这一步附加在前件的有限集，$H$ 为该前提的后件。用引理 56.3 从 $D$ 得 $\Gamma,X\Rightarrow F$，再用归纳假设切得 $\Gamma,X\Rightarrow H$。$D$ 未增高，$E$ 换成了真子树，故高度和严格下降。若这步是 $\to L$，第一个前提用 $H$ 表示蕴涵的前件，第二个用 $H=C$，两支可分别处理。若是 $\forall R$ 或 $\exists L$，原规则的本征参数已经避开 $\Gamma,F$ 与结论，去掉 $F$ 后仍鲜。最后按原来的规则接回。

余下情形中，$E$ 末步在左边处理 $F$。若 $D$ 末步是左规则，先将切向 $D$ 上方交换。每个继承后件 $F$ 的前提写成 $\Gamma,X\Rightarrow F$。把 $E$ 弱化到 $\Gamma,X,F\Rightarrow C$，由归纳假设得到 $\Gamma,X\Rightarrow C$。此时 $D$ 换成真子树，$E$ 未增高。若 $D$ 末步是 $\to L$，它的第一支负责推出左主公式的前件，不随目标后件变化，可原样保留。若 $D$ 末步是 $\exists L$，先把它的本征参数改到也避开 $C$，之后才能用新的后件接回规则。按这样处理每个前提后，接回 $D$ 的左规则，得到所求。

现在 $D$ 的末步从右边引入 $F$，$E$ 的末步从左边分解 $F$。恒等和矛盾左初始式已排除，$\top$ 虽有右初始式但没有单独的左分解。由于 $E$ 的每个前提都还保留 $F$，**先删各前提所保留的 $F$**。对于这样的前提 $\Gamma,X,F\Rightarrow H$，用 $D$ 弱化得 $\Gamma,X\Rightarrow F$，再用同级切的归纳假设得到 $\Gamma,X\Rightarrow H$。这一步的高度和下降，因为只换掉了 $E$ 而没有增加 $D$ 的高度。接下来按 $F$ 的构造处理。

- **合取。** 设 $F=A\land B$。$D$ 提供 $\Gamma\Rightarrow A$、$\Gamma\Rightarrow B$，右树的前提在上述消切后为 $\Gamma,A,B\Rightarrow C$。先将 $A$ 的树弱化到背景 $\Gamma,B$，切去 $A$ 得 $\Gamma,B\Rightarrow C$，再切去 $B$。两个切的级数都低于 $r(F)$。
- **析取。** 设 $F=A_1\lor A_2$，$D$ 从 $\Gamma\Rightarrow A_i$ 引入它。只需取 $E$ 的第 $i$ 支，清去保留的 $F$ 后得到 $\Gamma,A_i\Rightarrow C$，再在级数更小的 $A_i$ 上切。
- **蕴涵。** 设 $F=A\to B$。$D$ 的前提是 $\Gamma,A\Rightarrow B$。在 $E$ 的两支分别清去保留的 $F$，得到 $\Gamma\Rightarrow A$ 和 $\Gamma,B\Rightarrow C$。先将 $A$ 的树与 $D$ 的前提相切，得 $\Gamma\Rightarrow B$。再在 $B$ 上切入后者，得到 $\Gamma\Rightarrow C$。虽然清除 $F$ 后的支树可以变高，接下来的两次切分别在级数更小的 $A$、$B$ 上，故都在归纳范围内。
- **全称。** 设 $F=\forall x A$。$D$ 的前提为 $\Gamma\Rightarrow A[a/x]$。若 $E$ 以项 $t$ 作实例，可先把 $D$ 的本征参数 $a$ 改为还避开 $E$ 和 $t$。清去 $E$ 的前提中保留的 $F$，得到 $\Gamma,A[t/x]\Rightarrow C$。将 $D$ 的原前提中 $a$ 换为 $t$，得到 $\Gamma\Rightarrow A[t/x]$。这一步可用引理 56.2，且 $a$ 原来未在 $\Gamma,\forall x A$ 中出现。在实例 $A[t/x]$ 上的切级数更小，因为项的变长不改变 $r(A)$。
- **存在。** 设 $F=\exists x A$。$D$ 提供 $\Gamma\Rightarrow A[t/x]$，$E$ 以本征参数 $a$ 作消去。先改名使 $a$ 还避开 $D$ 及 $t$。清去保留的 $F$ 后，得到 $\Gamma,A[a/x]\Rightarrow C$。由于 $a$ 未在 $\Gamma,C$ 或 $F$ 中出现，可由引理 56.2 把该树的 $a$ 换成 $t$，得到 $\Gamma,A[t/x]\Rightarrow C$，再以 $D$ 的原前提在级数更小的这个实例上切。引理 56.2 会先把中间树里其他本征参数改到避开代入项，因此代换不会使它们在相应结论里重新出现。

每次调用或者在同级上减小高度和，或者直接降低级数。级数是自然数，高度和也是自然数，故构造终止。这种在旁项处交换切、在两边都处理同一个主公式时降低切级数的做法，是 Gentzen 型的相继式归约。

**推论 56.6（不同背景与整棵树）。** 从任意两棵无切树 $\Gamma\Rightarrow F$、$\Delta,F\Rightarrow C$，可以构造无切树 $\Gamma,\Delta\Rightarrow C$。因而，在 $\mathcal S$ 中加入这个切规则后，任何含切有限树都可改成同端相继式的无切树。

**证明。** 先用引理 56.3 把两棵树的背景都扩大为 $\Gamma,\Delta$，再用定理 56.5。对任意含切树，按原树的节点数归纳。先消去各真子树中的切。若末步不是切，前提相继式保持不变，可以接回。若末步是切，用刚证的结论接合两棵已经无切的树。

**例题 56.7（把任取的对象换成一个复合项）。** 令 $\Gamma=\{\forall x(P(x)\land Q(x))\}$。先由 $\forall L$ 读出 $P(a)\land Q(a)$，再由 $\land L$ 读出 $P(a)$，在这条枝上用恒等初始式闭合，得到 $\Gamma\Rightarrow P(a)$。以鲜参数 $a$ 做 $\forall R$ 得 $\Gamma\Rightarrow F$，其中 $F=\forall x P(x)$。第二棵树从 $\Gamma,F,P(f(b))\Rightarrow P(f(b))$ 的恒等初始式经 $\forall L$ 得 $\Gamma,F\Rightarrow P(f(b))$。

在 $F$ 上作切。先把切推到第二树的恒等叶，结论变为 $\Gamma,P(f(b))\Rightarrow P(f(b))$，仍是恒等式。随后在第一树的 $\forall R$ 的前提树中以 $f(b)$ 换 $a$，得到 $\Gamma\Rightarrow P(f(b))$。以此替换刚才的恒等叶，就完成原切的消去。整棵新树只向上读取 $P(f(b))\land Q(f(b))$ 和其两个分量，复合项 $f(b)$ 的出现没有推高切公式的逻辑级数。

## 56.4 和显式结构规则的相继式往返

**定义 56.8（带结构规则的单后件演算）。** 记 $\mathcal J$ 为以下多重集演算，逗号加的是出现次数。叶子为 $A\Rightarrow A$、$\Gamma,\bot\Rightarrow C$、$\Gamma\Rightarrow\top$。右规则采用定义 56.1 的同一形状。合取、析取及两条量词左规则以附加的主公式替换前提中指定的分量或实例。具体说，$\land L$ 从 $\Gamma,A,B\Rightarrow C$ 得 $\Gamma,A\land B\Rightarrow C$，$\lor L$ 从 $\Gamma,A\Rightarrow C$ 和 $\Gamma,B\Rightarrow C$ 得 $\Gamma,A\lor B\Rightarrow C$。$\forall L$ 从 $\Gamma,A[t/x]\Rightarrow C$ 得 $\Gamma,\forall x A\Rightarrow C$，$\exists L$ 从 $\Gamma,A[a/x]\Rightarrow C$ 得 $\Gamma,\exists x A\Rightarrow C$，鲜性仍检查整个结论。蕴涵左规则分开两支的前件，

$$
\frac{\Pi\Rightarrow A\qquad \Delta,B\Rightarrow C}
     {\Pi,\Delta,A\to B\Rightarrow C}\ (\to L).
$$

显式结构规则为左弱化和左收缩。若把多重集写成有序前提列，则另用相邻交换，两种表示中的左规则都可用交换把指定项移到公式中所示的位置。这个蕴涵片段与[第二章](02_sequent_structural_rules.md)的有结构演算只差前件顺序的写法。

**定理 56.9（两种演算的来回）。** 将有限多重集前件 $G$ 忘去重数，记为 $\operatorname{supp}(G)$。则 $G\Rightarrow C$ 在 $\mathcal J$ 中有无切树，当且仅当 $\operatorname{supp}(G)\Rightarrow C$ 在 $\mathcal S$ 中有无切树。若再给 $\mathcal J$ 加入不同背景的切规则，仍能消去全部切，得到前件重数与后件均相同的无切树。

**证明。** 从 $\mathcal J$ 到 $\mathcal S$，按原树归纳。三种叶子可直接读取。交换和收缩不改变前件集合，弱化由引理 56.3 实现。右规则在前件取集合后仍是原规则。$\land L,\lor L,\forall L,\exists L$ 的前提用弱化补上刚被拆开的左主公式，就变成 $\mathcal S$ 所要的前提。$\to L$ 则将两支的背景扩大为结论的整个前件集合，第二支另外保留原本新增的 $B$。两条量词本征条件依旧成立，因为扩进前提的旧背景和主公式都来自原结论，那里没有相应的本征参数。

从 $\mathcal S$ 到 $\mathcal J$，为每个集合前件取一个每项出现一次的多重集。按树归纳。恒等初始式先取单公式恒等，再添其它背景，另两个叶子直接可用。右规则在需要添一个左项时，若这一项已经在背景里，就显式弱化添出所需的额外一份，再接右规则。左规则的前提先按归纳假设取树，然后把集合合并掉的指定分量或实例用弱化补足，得到正确的多重集前提。接 $\land L,\lor L,\forall L,\exists L$ 后，新的主公式和背景里原本保留的同一个公式各有一份，用收缩合为一份。接 $\to L$ 后，两支共有的背景都被带到结论，且新添一份主公式。按同式的重数逐个收缩，得到原来一份背景。即使两个指定分量恰好相同，也先用弱化添足两份，再按重数收缩结论。若使用前提列，按需交换以便收缩，然后排到所需顺序。最后对原来指定的多重集 $G$，用弱化补回需要的重复项。

第一方向可扩到含切树。遇到 $\mathcal J$ 的切，归纳已给出两棵 $\mathcal S$ 中的无切树，由推论 56.6 得到该结论的集合版本。按第二方向把最终树搬回 $\mathcal J$，补齐端相继式的重数，便消除了原推导中的全部切。

**推论 56.10（子公式与实例）。** 在命题片段中，$\mathcal S$ 和 $\mathcal J$ 的无切树中，每个公式都是端相继式中某个公式的子公式。在一阶情形，每个公式是某个端相继式子公式的代换实例。实例中的代换作用于这个子公式单独写出时的自由变量，允许原量词绑定的变量被项实例化。

**证明。** 由根向上读，保留下来的公式及结构规则搬运的公式不变。命题分解只添直接子公式，量词分解则添量词体的实例。若一条公式本身已是某个端公式子公式的实例，其分量仍是相应子公式的实例，因为取分量可与避捕获代换交换。量词步在该分量上继续代换项，合成两次代换便得到新的实例。沿有限树逐边归纳，得到两项结论。

对固定端相继式 $\{\forall x P(x)\}\Rightarrow\top$，无切树可先在左侧加入 $P(f^j(b))$，再用 $\top$ 右初始式闭合，其中 $j$ 可任意大，$f$ 是一元函数符号。这些实例有共同的子公式 $P(x)$，却不受端相继式里项深的控制。[第十二章](12_classical_multiple_succedent_proof_search.md)的命题重搜依靠有限的字面子公式。这里的证明给出从已有推导出发的消切构造，一阶实例仍需要另行选择具体的项。

## 习题

[查看本章题解](SOLUTIONS.md#第五十六章)

<div data-mb-exercise="ch56-ex01">

**练习 56.1。** 设 $p,q,r$ 是互异原子，$\Gamma=\{r\land p,q\}$，用 $F=p\land q$ 作切公式。第一棵树以 $\land R$ 取得 $F$，第二棵树以 $F$ 作 $\land L$ 的主公式取得 $q\land p$。写出先清掉保留的 $F$、再处理 $p,q$ 两个较小切时的相继式。哪一个较小切可以直接省掉？

</div>

<div data-mb-exercise="ch56-ex02">

**练习 56.2。** 令 $\Gamma=\{p\land r,p\to s,q\to s\}$，其中原子互异。第一棵树从 $p$ 引入 $F=p\lor q$，第二棵树在 $F$ 上用 $\lor L$ 得 $s$。写出右树的两条分支，说明主切消去时选择哪条分支，最终怎样只用 $\Gamma$ 构造 $s$ 的无切树。

</div>

<div data-mb-exercise="ch56-ex03">

**练习 56.3。** 给出集合演算中 $\{p,p\to(p\to q)\}\Rightarrow q$ 的无切树，再给一棵同端相继式的多重集无切树。后者可从三片恒等叶起步，写出两次蕴涵左规则各自使用的前件，并指出显式收缩发生在哪里。

</div>

<div data-mb-exercise="ch56-ex04">

**练习 56.4。** 取 $\Gamma=\{P(a),\forall x(P(x)\to Q(x))\}$，其中 $a$ 为参数。第一棵树用见证 $a$ 得 $F=\exists x P(x)$。第二棵树用 $\exists L$ 拆 $F$，以鲜参数 $b$ 为临时见证，推出 $\exists x Q(x)$。列出清去保留的 $F$、代回 $a$、对实例作较小切这三步所得的相继式。说明末相继式为何不含 $b$。

</div>

<div data-mb-exercise="ch56-ex05">

**练习 56.5。** 令 $\Gamma=\{\exists xP(x)\}$、$F=\exists x(P(x)\lor Q(x))$、$C=P(a)\lor F$。第一棵树在最末一步用 $\exists L$ 引入鲜参数 $a$，此前从 $P(a)$ 得到 $F$。第二棵树由前件里的 $F$ 引入 $C$，并让最末一步是以 $F$ 为主公式、用另一鲜参数的 $\exists L$。若要把切移过第一树的末步，说明为何必须先改名，写出改名后的新前提和重接的结论。再举一个一阶无切推导，其中出现的公式只是端相继式子公式的代换实例。

</div>
