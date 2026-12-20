# 第七章　合取的证明项与消去规则

给同一个整数做两项检查：它是不是偶数，它是否大于 $4$？当整数是 $6$ 时，等式 $6=2\cdot 3$ 给出第一项的理由，比较 $6>4$ 给出第二项的理由。两份证据合在一起，便证明了“$6$ 是偶数且 $6>4$”。如果下一步只用到大小关系，我们应当能把第二份证据单独取出来。

现在换一张纸。甲证明了 $2$ 是偶数，乙证明了 $5>4$。纸上仍然有两份证明，但我们不能因此在 $2$ 和 $5$ 中挑出一个同时通过两项检查的整数。问题不在于这两份证明能不能放在一起，而在于放在一起后，究竟证明了哪句话。要看清这个差别，就得把每份证据所证明的命题写出来。

## 7.1 合取怎样得到证明

[第二章 §2.1](02_propositions_and_quantifiers.md)已介绍合取的引入和消去：分别构造两份证据，再合起来；或者从已经有的合取里取出其中一份。这里把规则写在有名字的**证明项**上，以便追踪先合后拆时，实际得到的是哪一项。记 $\Gamma\vdash p:P$ 为“在假设表 $\Gamma$ 下，$p$ 是 $P$ 的证明项”。表中列的是可以引用的假设，不要求每项都用到，也不限制同一项只能引用一次。只关心能推出哪个命题时，可以简写为 $\Gamma\vdash P$。

**定义 7.1（合取的引入与消去）。** 设 $\Gamma$ 是假设表，$P,Q$ 是该语境中的命题。合取 $P\land Q$ 的引入规则是
$$
\frac{\Gamma\vdash p:P\qquad\Gamma\vdash q:Q}
     {\Gamma\vdash \langle p,q\rangle_{\land}:P\land Q}
\quad(\land I).
$$
从横线上方的两份证据，构造出下方的一份合取证据。合取的两条消去规则是
$$
\frac{\Gamma\vdash h:P\land Q}
     {\Gamma\vdash \mathsf{projL}(h):P}
\quad(\land E_1),
\qquad
\frac{\Gamma\vdash h:P\land Q}
     {\Gamma\vdash \mathsf{projR}(h):Q}
\quad(\land E_2).
$$
这两步也叫左投影和右投影。取左项时，不必先取右项。

引入规则的两个前提共用一张假设表。这不表示两份证明实际引用了相同的假设，而是说它们用到的假设都必须在合并时仍可使用。比如，分别在临时假设 $p:P$ 和 $q:Q$ 下引用 $P$ 和 $Q$，可以把两次引用放到同时有 $p,q$ 的语境里，再引入 $P\land Q$；不能趁合并时把两项假设抹掉。另一方面，两个位置不要求放不同的证据。若 $Q=P$，同一个 $p:P$ 就可以构造 $\langle p,p\rangle_{\land}:P\land P$。

这里还要用到[第二章 §2.1](02_propositions_and_quantifiers.md)中的蕴含规则。设 $A,B$ 是原语境中的命题。若加上临时假设 $a:A$ 能推出 $B$，则可解除该假设，在原语境中推出 $A\to B$（$\to I$）。若在同一语境中已有 $f:A\to B$ 和 $a:A$，则可应用 $f$ 得到 $f(a):B$（$\to E$）。

**例 7.2（取出证据，也取出推理的依据）。** 对任意命题 $P,Q$，不加其他命题假设，证明
$$
\bigl(P\land(P\to Q)\bigr)\to(P\land Q).
$$

**解。** 暂设 $h:P\land(P\to Q)$。由定义 7.1 的两个投影，得到 $\mathsf{projL}(h):P$ 和 $\mathsf{projR}(h):P\to Q$。右投影取出的不是 $Q$，而是从 $P$ 推出 $Q$ 的依据。用 $\to E$ 把它应用到左投影上，才得到 $\mathsf{projR}(h)(\mathsf{projL}(h)):Q$。再用定义 7.1 的引入规则，构造
$$
\bigl\langle
\mathsf{projL}(h),\,\mathsf{projR}(h)(\mathsf{projL}(h))
\bigr\rangle_{\land}:P\land Q.
$$
最后用 $\to I$ 解除 $h$，得到所求蕴含。左投影在这里用了两次：一次作为蕴含的输入，一次作为结论合取的左项。

## 7.2 投影的计算与一次拆开

如果一份合取证明刚由两份证据构造出来，那么立即做投影，应当取回原先放进去的证据。对同一假设表下的 $p:P$ 和 $q:Q$，证明项的计算规则是
$$
\mathsf{projL}(\langle p,q\rangle_{\land})\longmapsto p,
\qquad
\mathsf{projR}(\langle p,q\rangle_{\land})\longmapsto q.
$$
这里的箭头表示删去一次“先配对、再投影”的计算弯路，不是在断言命题 $P\land Q$ 等于 $P$ 或 $Q$。若 $h$ 只是一个假设，没有写成配对的样子，$\mathsf{projL}(h)$ 仍是合法的证明项；只是眼下没有一个写出来的配对可供这条规则化简。把这时的两个投影重新配成合取，仍得到同一命题的证明；但这不是上面两条“投影作用在配对上”的化简规则，不能凭它们断言原项与重新配成的项按定义相同。

回看例 7.2。若代入的 $h$ 正是由 $u:P$ 和 $g:P\to Q$ 构造的，那么左投影化为 $u$，右投影化为 $g$，结论的证明项便化为 $\langle u,g(u)\rangle_{\land}$。投影找回已有的材料；从 $P$ 到 $Q$ 的那一步仍由 $g$ 完成。

纸笔证明还有一种常用写法：有了 $P\land Q$，就说“把两份证据分别记作 $p$ 和 $q$”，接着在一小段推导中同时使用它们。这段推导的结论不必是合取。下面说明这一步怎样由已有规则得到。

**命题 7.3（同时使用两个分量）。** 设 $\Gamma$ 是假设表，$P,Q,R$ 是在原语境中给定的命题，$p,q$ 是新的假设名。若 $\Gamma\vdash h:P\land Q$，且 $\Gamma,p:P,q:Q\vdash R$，则 $\Gamma\vdash R$。这里 $R$ 不含临时证明名 $p,q$。

**证明。** 从给出的局部推导出发，按 7.1 节重述的 $\to I$ 先解除 $q:Q$，得到 $\Gamma,p:P\vdash Q\to R$；再解除 $p:P$，得到 $\Gamma\vdash f:P\to(Q\to R)$，其中 $f$ 是所得蕴含的证明项。另一方面，由定义 7.1 的两条消去规则，在 $\Gamma$ 下已有 $\mathsf{projL}(h):P$ 和 $\mathsf{projR}(h):Q$。用 $\to E$ 将 $f$ 应用到 $\mathsf{projL}(h)$，得到 $Q\to R$ 的证明；再把它应用到 $\mathsf{projR}(h)$，就在 $\Gamma$ 下得到 $R$，证明项可写为 $f(\mathsf{projL}(h))(\mathsf{projR}(h))$。

反过来，若把命题 7.3 的做法当作一条规则，令目标 $R$ 为 $P$，局部推导只引用 $p$，便得到左投影所给的结论；令目标为 $Q$，只引用 $q$，便得到右投影所给的结论。因此，就能推出哪些命题而言，两种写法可以互相代替。“拆开”没有增加外部假设：局部的两个名字最终都由手上那份合取证明提供证据。

## 7.3 两个见证未必是同一个

回到开头的整数。把“$2$ 是偶数”和“$5>4$”合在一起并没有错。若 $P(x)$ 表示 $x$ 是偶数，$Q(x)$ 表示 $x>4$，那么合成的命题是 $P(2)\land Q(5)$。想证明有一个整数同时通过两项检查，就得在两项里使用同一个参数。合取规则不会替我们把不同的参数改成同一个。

沿用[第二章 §2.2](02_propositions_and_quantifiers.md)的有界量词简记，把自然数所在的论域换成这里的集合所在的论域。以下用 $\mathsf{pack}_S(a,s,d)$ 表示有界存在的证明项：$a$ 是见证，$s$ 证明 $a\in S$，$d$ 证明所需谓词 $D(a)$，后两项由合取引入配在一起。消去一个有界存在时可在局部给这三项起名，但目标和其他未解除的假设不得依赖这个新见证。

**命题 7.4（同一见证可以分用）。** 对任意集合 $S$ 和定义在 $S$ 上的谓词 $P,Q$，有
$$
\bigl(\exists x\in S\, (P(x)\land Q(x))\bigr)
\;\to\;
\bigl((\exists x\in S\,P(x))\land(\exists x\in S\,Q(x))\bigr).
$$

**证明（把见证也写进证明项）。** 这是[第二章练习 2.2](02_propositions_and_quantifiers.md#习题)在一般集合上的同一推理。假设左侧的存在命题，在局部拆出见证 $a$、成员证明 $s$ 和 $h:P(a)\land Q(a)$。右侧所需的证明项可以直接写出：
$$
\bigl\langle
\mathsf{pack}_S(a,s,\mathsf{projL}(h)),\
\mathsf{pack}_S(a,s,\mathsf{projR}(h))
\bigr\rangle_{\land}.
$$
两个包里用的是同一个 $a$ 和同一份 $s$；改变的只是从 $h$ 取哪个分量。每个包的类型都把 $a$ 绑定起来，所以右侧目标没有这个局部名字的自由出现；可以关闭存在消去，再解除左侧假设。这里的记号用于纸笔推导，不是可以直接交给 Lean 的代码。

右侧的两个量词虽然都写 $x$，却分别约束各自括号里的变量。把它们分别改写成 $u$ 和 $v$，命题的意思不变。逆向推理的困难正是：这两个见证未必相同。

**例 7.5（逆向蕴含的反例）。** 取 $S=\{2,5\}$，令 $P(x)$ 表示 $x$ 是偶数，$Q(x)$ 表示 $x>4$。检验命题 7.4 的逆向蕴含在此是否成立。

**解。** $2=2\cdot 1$，所以 $2$ 见证 $\exists x\in S\,P(x)$；$5>4$，所以 $5$ 见证 $\exists x\in S\,Q(x)$。由定义 7.1，可以引入这两个存在命题的合取。然而 $2$ 不大于 $4$，而 $5$ 除以 $2$ 的余数为 $1$，不是偶数。$S$ 的两个元素都已检查，没有一个能见证 $\exists x\in S\,(P(x)\land Q(x))$。因此逆向的前提成立，结论却不成立。

若 $S$ 是空集，式中的每个存在命题都不成立，因为没有 $a\in S$。空集不是逆向失败的反例：逆向的前提在这里也不成立。命题 7.4 的证明并未预先从 $S$ 里挑选元素；局部见证来自已经假设的存在命题。

## 7.4 数据积也能配对和投影

登记一批物品时，可以把件数和复核标志放在同一行。读这一行时，也可以只取件数或者只取标志。但标志填“否”并不会让这一行无法构造。因为这里要填的是一个布尔值，不是“已经复核”的证明。

**定义 7.6（非依赖的数据积）。** 给定任意两个数据类型 $A,B$，积类型 $A\times B$ 的配对构造把 $a:A$ 和 $b:B$ 组成 $\langle a,b\rangle_{\times}:A\times B$。对任意 $t:A\times B$，第一投影 $\mathsf{fst}(t)$ 的类型是 $A$，第二投影 $\mathsf{snd}(t)$ 的类型是 $B$。对刚构造的配对，计算规则为
$$
\mathsf{fst}(\langle a,b\rangle_{\times})\longmapsto a,
\qquad
\mathsf{snd}(\langle a,b\rangle_{\times})\longmapsto b.
$$

“非依赖”指无论第一项取哪个 $a:A$，第二项所需的类型始终是同一个 $B$。它不是[第五章](05_dependent_types_and_indexed_statements.md)所说的那种按指标 $a$ 指定类型 $B(a)$ 的情形。两个分量也都不能少：若 $B$ 没有元素，$A$ 即使有元素，$A\times B$ 也没有元素；否则，对其中一项做第二投影就会得到一个 $B$ 的元素。

**例 7.7（取值不等于取证明）。** 设 $\mathbb N$ 是自然数类型，$\mathsf{Bool}$ 是有 $\mathsf{true}$ 和 $\mathsf{false}$ 两个不同值的布尔类型。取
$$
t=\langle 3,\mathsf{false}\rangle_{\times}:\mathbb N\times\mathsf{Bool}.
$$
计算 $\mathsf{fst}(t)+2$ 和 $\mathsf{snd}(t)$。若“已复核”写成命题 $\mathsf{snd}(t)=\mathsf{true}$，第二投影的结果能作为这个命题的证明吗？

**解。** 按定义 7.6，$\mathsf{fst}(t)$ 化为 $3$，所以 $\mathsf{fst}(t)+2$ 算得 $5$；$\mathsf{snd}(t)$ 化为 $\mathsf{false}$。后者的类型是 $\mathsf{Bool}$，不是等式命题的证明。代入投影的计算结果，“已复核”要求证明 $\mathsf{false}=\mathsf{true}$，但这两个布尔值不同。即使标志填的是 $\mathsf{true}$，这个值本身也不是等式的证明项。

合取与数据积的对应在于构造和投影的形状：都把两项配在一起，也都能从刚配好的两项中取回指定的一项。区别要看取出的一项具有什么类型。例如，自然数数据可以直接拿去加二；“这个数大于四”的证明虽然谈到数，取出来的却不是一个自然数。相同的投影形状，并不赋予结果相同的用法。

## 习题

[查看本章题解](SOLUTIONS.md#第七章)

<div data-mb-exercise="ch07-ex01">

**练习 7.1**　设 $P,Q,R$ 为任意命题。从 $h:(P\land Q)\land R$ 构造 $P\land(Q\land R)$ 的证明，再从 $k:P\land(Q\land R)$ 构造 $(P\land Q)\land R$ 的证明。写清每次投影取的是哪一层。若第一问的 $h$ 取为 $\langle\langle p,q\rangle_{\land},r\rangle_{\land}$，其中 $p:P,\ q:Q,\ r:R$，所得证明项会计算成什么？

</div>

<div data-mb-exercise="ch07-ex02">

**练习 7.2**　对任意命题 $P,Q,R$，证明 $(P\to Q)\land(P\to R)$ 与 $P\to(Q\land R)$ 互相蕴含。指出每条推导在何处临时引入 $P$ 的证明、在何处解除该假设，并解释为何正向推导不需要两份不同的 $P$ 的证明。

</div>

<div data-mb-exercise="ch07-ex03">

**练习 7.3**　设 $S$ 为任意集合，$P,Q$ 为定义在 $S$ 上的谓词。证明下面两个命题互相蕴含：
$$
\forall x\in S\, (P(x)\land Q(x)),
\qquad
(\forall x\in S\,P(x))\land(\forall x\in S\,Q(x)).
$$
若 $S=\varnothing$，说明两侧为何都成立。

</div>

<div data-mb-exercise="ch07-ex04">

**练习 7.4**　设集合 $S$ 至多有一个元素，即对任意 $u,v\in S$ 都有 $u=v$。设 $P,Q$ 为定义在 $S$ 上的谓词。证明在这个条件下，命题 7.4 的逆向蕴含成立。如果把条件改成“恰有一个元素满足 $P$，也恰有一个元素满足 $Q$”，逆向蕴含还一定成立吗？给出理由。

</div>

<div data-mb-exercise="ch07-ex05">

**练习 7.5**　设 $A,B$ 为任意数据类型，给定函数 $f:A\to B$。用数据积的构造和投影定义 $F:A\times B\to B\times B$，使得对任意 $a:A,\ b:B$，$F(\langle a,b\rangle_{\times})$ 算得 $\langle f(a),b\rangle_{\times}$。再取 $A=\mathsf{Bool}$、$B=\mathbb N$，令 $f$ 对每个输入都返回 $0$。此时是否存在 $G:B\times B\to A\times B$，使得每个 $t:A\times B$ 都满足 $G(F(t))=t$？证明你的判断。

</div>
