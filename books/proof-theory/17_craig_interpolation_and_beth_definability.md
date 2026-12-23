# 第十七章　矛盾中留下哪句话：Craig 插值与 Beth 可定义性

假设同一条推理的前半谈涂色，后半谈标记，两边唯一共用的是一张图。如果涂色侧的前提必然推出标记侧的结论，就应当有一条只谈图的陈述把两侧分开。麻烦的是，最初既不知道这条陈述长什么样，也不能把全部公共后果原封不动用作一条公式。上一章的联合一致性排除了「所有公共后果都相容，但合起来仍矛盾」的情形；紧致性由此把中间步骤压成一句话。再用同一个办法比较一个谓词的两个副本，就能从「老语言决定新谓词」导出老语言中的实际定义。

## 17.1　把两侧矛盾压到一句公共陈述

记 $\operatorname{Cn}_K(T)$ 为 $T$ 的全部 $K$-句子后果；$T\models\theta$ 指每个 $T$ 的模型都满足 $\theta$。允许 $K$ 没有任何非逻辑符号，逻辑等号仍可用。用 $\top$ 表示 $\forall x\,(x=x)$，用 $\bot$ 表示其否定。

**定理 17.1（共同语言分离）。** 设 $T_{\ell},T_r$ 分属 $L_{\ell},L_r$，$K=L_{\ell}\cap L_r$。则 $T_{\ell}\cup T_r$ 无模型，当且仅当存在 $K$-句子 $\theta$，满足
$$
T_{\ell}\models\theta,\qquad T_r\models\neg\theta.
$$

**证明。** 若存在 $\theta$，联合模型在同一公共约化里将同时满足 $\theta,\neg\theta$，不可能。反过来，写 $C=\operatorname{Cn}_K(T_{\ell})$。我们证明若 $T_r\cup C$ 有模型 $\mathcal B$，那么两侧可联合。令 $S=\operatorname{Th}_K(\mathcal B|_K)$，即该约化的全部真句。若 $T_{\ell}\cup S$ 无模型，紧致性给出有限个 $S$ 中的句子，其合取 $\eta$ 已满足 $T_{\ell}\models\neg\eta$；空合取按 $\top$ 处理。于是 $\neg\eta\in C$，这和 $\mathcal B|_K\models\eta$ 矛盾。所以 $T_{\ell}\cup S$ 有模型；$T_r\cup S$ 则以 $\mathcal B$ 为模型。由上章推论 16.5，二者可联合。

取其逆否命题：联合无模型时，$T_r\cup C$ 无模型。再用一次紧致性，取有限 $C_0\subseteq C$，使 $T_r\cup C_0$ 已无模型。令 $\theta=\bigwedge C_0$。各合取项都是左方后果，故左方推出 $\theta$；右方不能与其同时成立，故右方推出 $\neg\theta$。$\square$

**推论 17.2（Craig 一阶插值）。** 若闭句 $\varphi\models\psi$，则存在一条闭句 $\theta$，其非逻辑符号都同时出现在 $\varphi,\psi$ 中，且
$$
\varphi\models\theta,\qquad\theta\models\psi.
$$
**证明。** 将定理 17.1 用于 $\{\varphi\},\{\neg\psi\}$；两个语言各取相应句子实际使用的符号。若 $\theta\not\models\psi$，反例会同时满足 $\theta$ 和 $\neg\psi$，与定理给出的第二个分离条件矛盾。$\square$

对带自由变元的蕴含也成立：把两式的自由变元统一替换成互异新常量，先将原束缚变元改名以免捕获。所得句子蕴含成立，因为新常量能取任意赋值。插值句中只可能出现两侧都用的新常量，再换回对应自由变元，便只留下双方共有的自由变元。以下定理用的正是这个「把一个任意元组先当作名字」的方法。

**例题 17.3（一个可见的中间句）。** $R$ 为公共二元关系，$P,Q$ 分别为左右私有谓词。设
$$
\begin{aligned}
\varphi &=(\forall x\,P(x))\ \land\ \forall x\,(P(x)\to R(x,x)),\\
\psi   &=(\exists x\,Q(x))\ \to\ \exists x\,(Q(x)\land R(x,x)).
\end{aligned}
$$
可取 $\theta=\forall x\,R(x,x)$。左边先给每点 $P$，再给每点自环；右边若有 $Q$ 的见证，原封不动用它见证右式后件。这里选择「每点都有自环」而不是「存在自环」很重要：若只有一个自环，而 $Q$ 选中另一个没有自环的点，后件仍会失败。

对经典一阶逻辑，这个结论是**给定两侧后的插值**，不是第十三章命题遗忘构造的一阶推广。证明中的 $\operatorname{Cn}_K(T_{\ell})$ 本来就是句子集；紧致性只对当前的右侧压出有限合取，并没有给出一个不依赖右侧的一次性有限清单，也不是算法。

## 17.2　由唯一扩张抽出显式定义

设 $P$ 是不在 $L$ 中的 $k$ 元谓词，$k\ge1$，$T$ 是 $L\cup\{P\}$-理论。称 $T$ **隐式定义** $P$，如果任何固定的 $L$-结构至多有一种满足 $T$ 的 $P$-扩张。这里比较的是同一个约化上的关系，而不是比较两个初等等价论域中下标相同的元素；也没有要求每个 $L$-结构都能扩张。称 $P$ **可显式定义**，如果存在 $L$-公式 $\delta(\bar x)$，自由变元至多是 $\bar x=(x_1,\ldots,x_k)$，且
$$
T\models\forall\bar x\,(P(\bar x)\leftrightarrow\delta(\bar x)).
$$

**定理 17.4（Beth 可定义性）。** 上述隐式定义与显式定义等价。

**证明。** 显式定义的方向直接：同一个 $L$-约化上，$\delta$ 切出的关系是固定的，所有满足 $T$ 的扩张必须取它。反过来，用另一个新 $k$ 元谓词 $Q$ 替换 $T$ 中的 $P$，记所得理论为 $T(Q)$；原来这份写作 $T(P)$。每个同时满足两份理论的模型给出同一约化上的两种扩张，所以隐式唯一性要求 $P,Q$ 在每个元组上相同。

取一组互异新常量 $\bar c=(c_1,\ldots,c_k)$，两份理论都不使用它们。若 $T(P)\cup T(Q)\cup\{P(\bar c),\neg Q(\bar c)\}$ 有模型，读出 $\bar c$ 的值就否定了唯一性。因而紧致性给出从左右两份理论分别选出的有限合取 $\alpha(P),\beta(Q)$，使
$$
\alpha(P)\land P(\bar c)\ \models\ \bigl(\beta(Q)\to Q(\bar c)\bigr).
$$
由 Craig 插值有中间句 $\theta(\bar c)$，只使用 $L$ 和这组新常量。第一段蕴含给出 $T(P)\models P(\bar c)\to\theta(\bar c)$。第二段给出 $T(Q)\models\theta(\bar c)\to Q(\bar c)$；把 $Q$ 全部改回 $P$ 时，中间句不受影响，得到反向蕴含。新常量没有在 $T$ 里出现，所以任一 $T$ 的模型可以把它们解释为任意 $k$ 元组，包括有重复项的元组。将名字改成相应的自由变元、避免捕获，再作全称闭包，便得到显式定义。$\square$

**例题 17.5（给覆盖关系取名字）。** 在严格偏序 $<$ 上，希望 $C(x,y)$ 记「$y$ 恰好盖住 $x$」。可用三条公理：$C(x,y)$ 推出 $x<y$；$C(x,y)$ 禁止任意 $x<z<y$；若 $x<y$ 且没有这样的 $z$，则 $C(x,y)$。每个偏序能扩充，三条合起来使扩充唯一；显式公式为
$$
x<y\ \land\ \neg\exists z\,(x<z\land z<y).
$$
在整数次序中它取相邻整数之间的向上边，而在有理数次序中它为空。显式定义并不是要求不同的公共结构上出现相同的关系，只要求同一个公式在每个公共结构中计算它自己的关系。

关于原始证明论路径及其与 Beth 定理的联系，可查 [William Craig，Three Uses of the Herbrand–Gentzen Theorem in Relating Model Theory and Proof Theory，1957](https://doi.org/10.2307/2963594)；本章走的是先证明联合一致性、再抽取公共句子的语义路线。

## 习题

[查看本章题解](SOLUTIONS.md#第十七章)

<div data-mb-exercise="ch17-ex01">

**练习 17.1。** 左侧闭句为 $P(a)\land\neg P(b)$，右侧闭句为 $\exists x\,U(x)\to\exists x\exists y\,(x\ne y)$。这里 $a,b,P$ 只出现于左侧，$U$ 只出现于右侧。证明蕴含并给出仅含逻辑等号的 Craig 插值句；指出它不能换成「论域非空」。

</div>

<div data-mb-exercise="ch17-ex02">

**练习 17.2。** 令共同语言为 $\{<\}$，比较 $\operatorname{Th}(\mathbb Q,<)$ 与 $\operatorname{Th}(\mathbb Z,<)$。证明两理论相冲，却满足同样的全称句（这里全称句指全称量词前缀接无量词矩阵）。由此判断定理 17.1 的 $C$ 能否只取全称后果。

</div>

<div data-mb-exercise="ch17-ex03">

**练习 17.3。** 左侧为 $R(c)$，右侧为 $\exists x\,R(x)$，其中 $R$ 为一元关系符号。给出一条插值句，并证明不能要求它无量词。若语法允许恒真和恒假作为原始逻辑常元，也要解释它们为什么不能救这个要求。

</div>

<div data-mb-exercise="ch17-ex04">

**练习 17.4。** 在语言 $\{0,S\}$ 中加一元谓词 $P$，只要求 $P(0)$ 及 $\forall x\,(P(S(x))\leftrightarrow\neg P(x))$。证明在通常的自然数后继结构上 $P$ 唯一，却不是该理论对 $P$ 的隐式定义。给出同一底层结构上的两种扩张。

</div>

<div data-mb-exercise="ch17-ex05">

**练习 17.5。** 设将一个一元函数符号 $f$ 加入 $L$ 后，理论 $T$ 使每个 $L$-约化至多有一个 $f$ 的解释。用 Beth 谓词版本证明有 $L$-公式 $\gamma(x,y)$，在每个 $T$-模型中满足 $y=f(x)$ 当且仅当 $\gamma(x,y)$。证明时处理把函数嵌套在项中的情况，不假定 $\gamma$ 能写成 $L$ 中某个项的等式。

</div>
