# 第五十八章　经典证明搬进直觉主义以后，结论要改成什么

经典排中律允许在没有判定 $P$ 的方法时断言 $P\lor\neg P$。这一断言到了直觉主义演算不能原样使用。但如果把它读成「$P$ 与它的否定不能同时被驳倒」，就有一个不必选择真值的证明。能否对每个公式作这样的修改，并让整个经典推导逐条搬过来？[上一章](57_classical_single_sided_first_order_cut_elimination.md)的单侧演算给出了逐条检验的规则。

## 58.1 哪些公式可以去掉外层的双否定

沿用无等号、一阶、否定范式的源语言：文字是关系原子 $P(\bar t)$ 或其否定 $\neg P(\bar t)$，其余构造为 $\bot,\top,\land,\lor,\forall,\exists$。写 $\bar F$ 表示上一章的对偶，不把它与目标语言里的蕴涵式 $F\to\bot$ 混用。目标是直觉主义一阶逻辑，$\neg B$ 始终表示 $B\to\bot$。下文用自然演绎写出证明：临时假设由蕴涵引入解除；全称引入只能概括不出现在未解除前提中的鲜参数。$B\leftrightarrow C$ 表示有两个方向的蕴涵证明。

**定义 58.1（Gödel–Gentzen 型负翻译）。** 对每个源公式 $F$ 递归定义目标公式 $F^N$。$p$ 在下表代表任意原子，参数与项原样保留。

| 源公式 $F$ | $F^N$ |
| --- | --- |
| $p$ | $\neg\neg p$ |
| $\neg p$ | $\neg p$ |
| $\bot,\top$ | $\bot,\top$ |
| $A\land B$ | $A^N\land B^N$ |
| $A\lor B$ | $\neg(\neg A^N\land\neg B^N)$ |
| $\forall x A$ | $\forall x A^N$ |
| $\exists x A$ | $\neg\forall x\neg A^N$ |

称目标公式 $B$ **稳定**，如果直觉主义逻辑可证 $\neg\neg B\to B$。稳定性是某个特定公式的性质，不是准许对任意公式消双否定的规则。

**引理 58.2（稳定性与实例化）。** 每个 $F^N$ 都是稳定的。负翻译不改变公式的自由变量与参数集合，并与避捕获代换交换，即 $(F[t/x])^N=F^N[t/x]$，至多相差束缚变量改名。

**证明。** 任何否定 $\neg C$ 都稳定：设 $d:\neg\neg\neg C$。要证 $\neg C$，先设 $c:C$，则把任意 $n:\neg C$ 送到 $n(c)$，给出 $\neg\neg C$，再对它应用 $d$ 得到矛盾。$\top$ 不需前提；对 $\bot$，可把恒等推导 $\bot\to\bot$ 交给 $\neg\neg\bot$，得到 $\bot$。

若 $U,V$ 稳定，给定 $d:\neg\neg(U\land V)$。任何 $\neg U$ 都可与左投影复合得到 $\neg(U\land V)$，再由 $d$ 得矛盾，因此有 $\neg\neg U$。右投影同样给 $\neg\neg V$。分别由稳定性得 $U,V$，合起来即得 $U\land V$。若 $U(a)$ 对任取鲜参数 $a$ 稳定，从 $\neg\neg\forall xU(x)$ 得 $\neg\neg U(a)$：任何 $\neg U(a)$ 都可复合实例化规则来反驳 $\forall xU(x)$。稳定性给出 $U(a)$，再概括为 $\forall xU(x)$。对 $F$ 按构造归纳，原子与负文字、翻译后的析取和存在式都是外层否定，其余各项由刚才的规则处理。

关于代换，翻译唯一引入的结构是联结词以及沿用同一绑定范围的量词；它不增加或丢弃任何原子处的变量、参数。按公式构造归纳：文字的代换只进入项，合取和析取的两边分别用归纳假设，量词先将所绑定变量改名以避开代入项的自由变量，再在体内用归纳假设。于是替换项在两种顺序下进入同一组自由出现，得到所写的等式。

**引理 58.3（对偶变成否定）。** 对每个源公式 $F$，直觉主义逻辑可证
$$
(\bar F)^N\leftrightarrow\neg F^N .
$$

**证明。** 先说明如何交换同一对公式的方向。若 $V\leftrightarrow\neg U$ 且 $U$ 稳定，则 $U\to\neg V$ 由 $V\to\neg U$ 得到；$\neg V$ 与 $\neg U\to V$ 合用给出 $\neg\neg U$，再由稳定性得 $U$。因而也有 $U\leftrightarrow\neg V$。所以可按公式级数对每一对 $F,\bar F$ 同时归纳：文字对中只需先取 $F=p$，常量对取 $F=\top$，联结词对取合取，量词对取全称。

文字对需要 $\neg p\leftrightarrow\neg\neg\neg p$。从 $\neg p$ 可立刻反驳 $\neg\neg p$，反方向就是否定的稳定性。常量对需要 $\bot\leftrightarrow\neg\top$；给定 $\bot$ 可以忽略临时的 $\top$ 假设，给定 $\neg\top$ 则将其用在 $\top$ 的证明上。对 $F=A\land B$，归纳已给出 $\neg(\bar A)^N\leftrightarrow A^N$ 以及 $\neg(\bar B)^N\leftrightarrow B^N$。合取的两次投影和重组把这两对蕴涵变成两合取间的双向蕴涵，再用蕴涵复合将否定下的二者互换。因此
$$
(\bar F)^N=\neg\bigl(\neg(\bar A)^N\land\neg(\bar B)^N\bigr)
\quad\text{等价于}\quad
\neg(A^N\land B^N).
$$
对 $F=\forall x A$，归纳给出对任意参数成立的 $\neg(\bar A)^N\leftrightarrow A^N$。每个方向先实例化、应用该蕴涵，再用鲜参数作全称引入，得到两全称式的双向蕴涵。于是 $\neg\forall x\neg(\bar A)^N$ 与 $\neg\forall x A^N$ 双向可推。前述交换步骤也证明了每对的另一半，覆盖了析取、存在、负文字与 $\bot$。

## 58.2 把一列可选结论变成一列反驳假设

**定理 58.4（负翻译搬运单侧推导）。** 若有限相继式 $\Gamma$ 在定义 57.1 的经典演算中有有限证明，允许用切，则在直觉主义逻辑中，由反驳假设集
$$
K_\Gamma=\{\neg F^N:F\in\Gamma\}
$$
可推出 $\bot$。特别地，若单公式相继式 $\{F\}$ 有经典证明，则直觉主义逻辑可证 $F^N$。

**证明。** 对经典证明的节点数归纳。可给临时假设单独标记，解除临时标记时不解除背景中同形的假设。这允许在源演算并入的公式原本就在背景里时，照常使用下述构造。

若是初始式，$\top$ 可直接反驳背景中的 $\neg\top$；若有 $p,\neg p$，则背景中同时有 $\neg\neg\neg p$ 和 $\neg\neg p$，两式合用给 $\bot$。对普通末步，结论已有主公式 $F$，故反驳假设 $\neg F^N$ 已在 $K_\Gamma$ 中。只需从各子树求出 $F^N$，再与之配合。

- 若 $F=A\land B$，对子树分别用归纳假设得到在 $K_\Gamma,\neg A^N$ 与 $K_\Gamma,\neg B^N$ 中的矛盾。解除新假设得到 $\neg\neg A^N,\neg\neg B^N$，稳定性给出 $A^N,B^N$，因而给出所需合取。
- 若 $F=A\lor B$，归纳假设在加上 $\neg A^N,\neg B^N$ 后给出矛盾。临时假定 $\neg A^N\land\neg B^N$，投影正好供应这两个假设，解除该合取即得 $F^N$。
- 若 $F=\forall x A$，归纳假设在加上 $\neg A^N[a/x]$ 后给出矛盾，其中翻译与实例化交换由引理 58.2 保证。解除新假设再用稳定性得 $A^N[a/x]$。$a$ 在源结论中是鲜的，翻译未增加参数，故可在 $K_\Gamma$ 中对它概括。
- 若 $F=\exists x A$，归纳假设给出从 $K_\Gamma,\neg A^N[t/x]$ 到矛盾的推导。临时假定 $\forall x\neg A^N$，实例化于原存在步的项 $t$ 就供应了 $\neg A^N[t/x]$。解除临时全称假设即得 $F^N$。

若末步是切，用归纳假设从左前提得到 $K_\Gamma,\neg F^N$ 下的矛盾，解除 $\neg F^N$ 再由稳定性给出 $K_\Gamma$ 下的 $F^N$。右前提同样给出 $K_\Delta$ 下的 $(\bar F)^N$。将背景放在一起，以引理 58.3 把后者变为 $\neg F^N$，两式合用即得 $\bot$。这也说明可以直接翻译含切树，不必先消切。对于单公式的端相继式，解除唯一假设 $\neg F^N$，再由稳定性得 $F^N$。

上述自然演绎可以在[第五十六章](56_gentzen_cut_elimination_for_single_succedent_sequents.md)的单后件演算中读为相继式。这里目标公式只用 $\land,\to,\forall,\bot,\top$：假设对应恒等叶；引入对应右规则；投影、蕴涵应用和全称实例分别对左合取、左蕴涵、左全称用恒等叶，然后切入已有前提的证明。具体如从 $\Gamma\Rightarrow U\to V$ 与 $\Gamma\Rightarrow U$，可先弱化第二树、用 $\to L$ 取得 $\Gamma,U\to V\Rightarrow V$，再在 $U\to V$ 上切。真值与矛盾分别用右真和左假初始式，若已有矛盾的证明则切入左假。鲜性与自然演绎相同，最后由推论 56.6 消去所有切。

## 58.3 翻译保留什么

**推论 58.5（对经典反驳的改写）。** 设 $T$ 是有限源公式集。若单侧相继式 $\{\bar G:G\in T\}$ 有经典证明，则直觉主义逻辑从 $\{G^N:G\in T\}$ 可推出 $\bot$。此外，每个经典结构、每个自由变量赋值下，$F$ 与 $F^N$ 同真同假。

**证明。** 定理 58.4 的反驳假设为 $\neg(\bar G)^N$，由引理 58.3 对 $\bar G$ 的结论可从 $G^N$ 取得。把这些推导代入即得矛盾。至于经典真值，对 $F$ 的构造归纳，文字与常量的真值按二值否定规则不变；合取与全称照用各分量或实例的归纳假设。二值下 $\neg(\neg U\land\neg V)$ 与 $U\lor V$ 同值，$\neg\forall x\neg U(x)$ 与 $\exists xU(x)$ 同值，处理另两种构造。

**例题 58.6（排中律没有选边）。** $p\lor\neg p$ 的翻译是
$$
\neg(\neg\neg\neg p\land\neg\neg p).
$$
假定括号内的合取为真，其第一分量正好把第二分量送到 $\bot$，遂得这个否定。证明里没有推出 $p$，也没有推出 $\neg p$。[第十一章](11_implicational_saturation_and_countermodels.md)所用的 Kripke 语义就能看出两个命题的差别。取两世界 $w_0<w_1$，只在 $w_1$ 强制 $p$，无处强制 $\bot$。根 $w_0$ 不强制 $p$；由于它的扩展 $w_1$ 强制 $p$，根也不强制 $\neg p$。直觉主义的析取必须在当前世界强制至少一支，因此 $w_0$ 不强制原析取。

经典证明经翻译会把 $\exists x A$ 变成一个否定。若要从证明本身读出项，而不是只得到「所有项都失败不可能」，就得从未翻译的直觉主义存在结论出发。[下一章](59_harrop_disjunction_and_existence_extraction.md)给出一种足以读出该项的前提形状。

## 习题

[查看本章题解](SOLUTIONS.md#第五十八章)

<div data-mb-exercise="ch58-ex01">

**练习 58.1。** 令 $F=\forall x(P(f(x),z)\lor\neg Q(x,z))$。计算 $F^N$，并在 $z$ 处避捕获地代入 $f(x)$，其中新出现的 $x$ 应保持自由。分别按先翻译和先代换的顺序计算，选择同一个鲜束缚变量 $y$。

</div>

<div data-mb-exercise="ch58-ex02">

**练习 58.2。** 取 $F=\forall x(P(x)\land\neg Q(x))$。写出 $F^N$ 和 $(\bar F)^N$，再逐点核对两个全称量词体的等价，以证明 $(\bar F)^N\leftrightarrow\neg F^N$。指出哪一步用到三重否定可以缩短成一重。

</div>

<div data-mb-exercise="ch58-ex03">

**练习 58.3。** 令 $E=\exists x(\neg P(x)\lor\forall yP(y))$，并设语言中有常量 $c$。构造 $\{E\}$ 的经典无切树，先在 $c$ 处展开 $E$，从全称步得到鲜参数后再展开 $E$。计算 $E^N$，并直接给出该译式的直觉主义证明。最后构造一个经典结构，使 $c$ 不是原存在句的见证。

</div>

<div data-mb-exercise="ch58-ex04">

**练习 58.4。** 证明 $\neg\neg\forall xP(x)\to\forall x\neg\neg P(x)$。为反驳逆式，考虑世界按自然数排序、各世界的域均为 $\mathbb N$ 的 Kripke 模型，在世界 $n$ 强制 $P(k)$ 当且仅当 $k<n$。写出每个世界对两个公式的强制情况。

</div>

<div data-mb-exercise="ch58-ex05">

**练习 58.5。** 令 $T=\{\forall x(P(x)\land Q(x)),\exists x\neg P(x)\}$。写出各个 $G\in T$ 的译式，从这两个译式直接推出 $\bot$。再给出端相继式 $\{\bar G:G\in T\}$ 的经典无切推导，说明两种推导怎样使用同一个实例。

</div>
