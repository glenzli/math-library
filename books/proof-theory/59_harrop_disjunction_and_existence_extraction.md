# 第五十九章　什么时候能从直觉主义证明里读出一支和一个见证

要从 $\Gamma\Rightarrow P\lor Q$ 的证明里读出一支，最后一步最好是析取右规则。但末步也可能是在读取一条前提，甚至可以直接把前提里的 $P\lor Q$ 抄作后件。前一种情况只要继续向上找，后一种情况却未必有任何一支可以单独证明。区分它们的关键不是前提里有没有写下「或」，而是这个「或」能不能在不添假设的情况下被左规则拆到最外层。

## 59.1 哪些左公式可以一路保持同样的形状

沿用[第五十六章](56_gentzen_cut_elimination_for_single_succedent_sequents.md)无等号、有限集合前件的单后件演算 $\mathcal S$，包括恒等初始式和保留左主公式的规则。$\neg A$ 是 $A\to\bot$。

**定义 59.1（Harrop 前提）。** 式 $H$ 由以下各项生成：
$$
H\ ::=\ p\mid\bot\mid\top\mid H\land H\mid\forall xH\mid A\to H .
$$
这里 $p$ 为任意原子，$A$ 为任意公式，不要求它属于这个语法。若集合里每个公式都符合该语法，就称它是 Harrop 前提集。

例如 $(P\lor Q)\to R$ 和 $\neg\exists xP(x)$ 都是 Harrop 式。相反，$P\to (Q\lor R)$ 不是，因为在蕴涵右侧还有一个不属于语法的析取。这是按公式形状作的区分；不会先找一个与原公式等价的代表再分类。

**引理 59.2（左规则中继承后件的方向）。** 在 $\mathcal S$ 中，若后件为 $C$ 的一步左规则以 Harrop 前提集 $\Gamma$ 为结论前件，则该左规则只能是 $\land L,\forall L,\to L$。继承后件 $C$ 的前提恰有一个，其前件仍是 Harrop 集。

**证明。** 析取和存在式都不能作 Harrop 式的最外层，故 $\lor L$ 与 $\exists L$ 无法使用。若主公式为 $H_1\land H_2$，唯一前提添入的 $H_1,H_2$ 都是 Harrop 式。对于 $\forall xH$，唯一前提添入 $H[t/x]$；避捕获项代换只改变项或束缚变量名字，不改变联结词和量词的构造，故按定义递归可知仍属于该类。对于 $A\to H$，左规则的两个前提为 $\Gamma\Rightarrow A$ 与 $\Gamma,H\Rightarrow C$，后者才是按规则继承 $C$ 的前提，前件仍属于该类。即使 $A$ 恰等于 $C$，第一前提的后件也由主公式的前件槽决定，不是这里追踪的结论槽。其余外形没有左规则，$\bot$ 初始式另外处理。

## 59.2 从无切树里读取答案

**定理 59.3（相对析取性质与存在性质）。** 设 $\Gamma$ 是 Harrop 前提集。

1. 若 $\Gamma\Rightarrow A_1\lor A_2$ 有无切树，则可得到某个 $i\in\{1,2\}$ 与 $\Gamma\Rightarrow A_i$ 的无切树。
2. 若 $\Gamma\Rightarrow\exists xA$ 有无切树，则可得到一个项 $t$ 与 $\Gamma\Rightarrow A[t/x]$ 的无切树。这里的项起初允许有自由变量或参数。

两种构造都不增加原无切树的高度。给定的原树若含切，先用推论 56.6 消切；高度比较只对消切后的输入树作出。

**证明。** 记目标后件为 $C$，按无切树的高度分别追踪两类目标。若是恒等叶，需要 $C\in\Gamma$；但有最外层析取或存在量词的 $C$ 不是 Harrop 式，所以不能发生。真值右叶也不可能，因为 $C$ 不是 $\top$。若为矛盾左叶，则 $\bot\in\Gamma$。此时可取 $A_1$，或取任意项（例如一个固定的保留参数）组成 $A[t/x]$，仍由矛盾左叶得到高度零的结果。

若末步是右规则，析取目标只能由某个 $\lor R_i$ 得到，存在目标只能由某个 $\exists R$ 得到。直接取它的前提，证明更矮，在存在情形读出该节点的见证项。若末步是左规则，根据引理 59.2，对唯一继承 $C$ 的子树用归纳假设。把读出的 $A_i$ 或 $A[t/x]$ 作为新的后件，按原样把这一步左规则接回。$\land L$、$\forall L$ 的左分量及实例不受后件变化影响；$\to L$ 的第一子树 $\Gamma\Rightarrow A'$（其中 $A'$ 是这个蕴涵的前件）保持原样，仅替换继承后件的第二子树。这三条左规则都没有本征参数条件，所以即使新后件含有原 $C$ 中没有的参数，也不妨碍重接。每个替换子树不比旧子树高，重接结果遂满足高度界。

**例题 59.4（哪些分支要保留）。** 令 $F=\forall x(P(x)\to Q(f(x)))$，$\Gamma=\{F,P(c)\}$，其中 $c$ 是常量、$f$ 是一元函数，$P,Q,R$ 是互异的一元关系符号。目标为 $E=\exists y(Q(y)\lor R(y))$。以 $c$ 实例化 $F$，得到可供左规则使用的 $I=P(c)\to Q(f(c))$，记 $\Delta=\Gamma,I$。令 $t=f(c)$。由恒等叶 $\Delta,Q(t)\Rightarrow Q(t)$，作一次 $\lor R_1$ 和一次 $\exists R$，得到 $\Delta,Q(t)\Rightarrow E$。把这一树和恒等叶 $\Delta\Rightarrow P(c)$ 接入 $\to L$，再接 $\forall L$，全树的结论即为 $\Gamma\Rightarrow E$。

从这个结论读起，先越过 $\forall L$，再只进入 $\to L$ 的第二分支。到 $\exists R$ 时读出 $t=f(c)$；保留原来供应 $P(c)$ 的叶子，接回两条左规则，即得 $\Gamma\Rightarrow Q(t)\lor R(t)$。对所得树再读一次便得到 $\Gamma\Rightarrow Q(t)$，而不必另猜析取的哪一支成立。

## 59.3 见证能不能写成闭项

**推论 59.5（闭见证）。** 若 $\Gamma$ 与 $\exists xA$ 都由原签名里的句子组成，$\Gamma$ 是 Harrop 集，且原签名有闭项 $c$，则从 $\Gamma\Rightarrow\exists xA$ 的证明可构造原签名的闭项 $s$ 及 $\Gamma\Rightarrow A[s/x]$ 的无切树。

**证明。** 先得到定理 59.3 给出的 $t$ 和对应树。有限树中的每个本征参数均可用引理 56.2 鲜取，避开要替换的名字。把 $t$ 中的一切保留参数和自由变量，在整棵树中一致替换为 $c$；原签名的函数与常量不变，因而 $t$ 变成原签名的闭项 $s$。参数替换可直接用引理 56.2。自由变量替换的逐节点证明相同：量词规则先把束缚变量改到替换域之外，原规则取项 $u$ 的地方改取替换后的 $u$，初始式的包含关系、命题规则的分量关系都保持。本征参数避开替换域，且闭项 $c$ 不含保留参数，故鲜性保持。端相继式的 $\Gamma$ 与 $\exists xA$ 没有被替换的名字，唯一变化来自原来的实例项，故所得树恰推出 $\Gamma\Rightarrow A[s/x]$。

没有闭项时，端相继式仍可有存在证明。例如在没有常量、没有零元函数的签名中，$\Rightarrow\exists x\top$ 可由 $\Rightarrow\top$ 以自由变量作见证而得到。任何有限项最终都须含有变量作为叶子（保留参数不算原签名符号），所以原签名没有闭项可供提取。

Harrop 条件也不能简单删除。前件 $\{p\lor q\}$ 可由恒等式证明同一个析取；但分别取二值赋值 $(p,q)=(0,1)$ 和 $(1,0)$，便知两个单支各自都不由该前件推出。这里用到的反证范围仅是经典二值赋值；$\mathcal S$ 的规则在二值语义下同样正确，所以一个这样的赋值就够排除相应的直觉主义证明。

[上一章](58_godel_gentzen_negative_translation.md)翻译后的公式全由原子、真值常量、合取、全称与后件最终为 $\bot$ 的蕴涵组成，因此可以作本章的 Harrop 前提。但负翻译把存在后件改成了否定，不能把定理 59.3 对未翻译存在式的见证结论用在这个否定上。能否读出见证，既取决于左边能用什么规则，也取决于右边真正证明了什么。

## 习题

[查看本章题解](SOLUTIONS.md#第五十九章)

<div data-mb-exercise="ch59-ex01">

**练习 59.1。** 按定义判断以下公式是否为 Harrop 式：$\neg\exists xP(x)$、$\forall x(P(x)\lor q)$、$(p\lor q)\to\forall x(P(x)\land\top)$、$\exists x\bot$。对最后一式分别写出它与 $\bot$ 之间的两个方向推导，说明「有 Harrop 等价式」是否等于「本身是 Harrop 式」。

</div>

<div data-mb-exercise="ch59-ex02">

**练习 59.2。** 令 $\Gamma=\{p,p\to(q\land r),r\to s\}$，其中 $p,q,r,s,u$ 是互异原子。给出 $\Gamma\Rightarrow s\lor u$ 的无切树，使得从端相继式到首次遇见 $\lor R_i$ 的路径，先后读取 $p\to(q\land r)$、$q\land r$、$r\to s$。说明两次 $\to L$ 各自哪一个子树保持原样，写出最后抽得的相继式。

</div>

<div data-mb-exercise="ch59-ex03">

**练习 59.3。** 在只含常量 $c$ 及一元关系符号 $P,R$ 的签名中，令 $\Gamma=\{\forall z(\neg R(z)\to\exists xP(x)),\forall z\neg R(z)\}$。构造 $\Gamma\Rightarrow\exists xP(x)$ 的无切树，再证明不存在任何项 $t$ 使 $\Gamma\Rightarrow P(t)$ 可证，即使允许项含自由变量或保留参数。指出引理 59.2 在你的树中失效的具体位置。

</div>

<div data-mb-exercise="ch59-ex04">

**练习 59.4。** 设 $H$ 是 Harrop 式。证明：如果 $\Rightarrow H\to(A\lor B)$ 可证，则 $\Rightarrow H\to A$ 或 $\Rightarrow H\to B$ 至少有一个可证。再取 $H=p,A=q,B=r$，在一个根和两个互不相容的末端世界构成的 Kripke 框架上给出反模型，说明内部蕴涵
$$
\bigl(p\to(q\lor r)\bigr)\to\bigl((p\to q)\lor(p\to r)\bigr)
$$
并不直觉主义有效。

</div>

<div data-mb-exercise="ch59-ex05">

**练习 59.5。** 设 $\Gamma$ 是由原签名句子组成的 Harrop 集，签名中有常量。设 $A(x,y),B(x,y)$ 的自由变量至多为 $x,y$，都不含保留参数。若 $\Gamma\Rightarrow\exists x\exists y(A(x,y)\lor B(x,y))$ 可证，证明能抽取原签名的两个闭项 $s,t$，以及 $\Gamma\Rightarrow A(s,t)$ 或 $\Gamma\Rightarrow B(s,t)$ 的一棵无切树。为什么这个结论不要求分别为两个析取支寻找不同的项对？

</div>
