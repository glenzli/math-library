# 第一章　模型论的对象与第一个例子

一条线路上有三个站。车可以在第一站和第二站之间往返，也可以在第二站和第三站之间往返。现在问：无论站在哪一站，能不能只坐一段车就到达一个站？起点不同，能到的站也可以不同，不必事先选定一个共同的目的地。

再把三个站排成一队，换一条规则：只要目标排在出发点后面，就算可以直接到达，不要求紧挨着。刚才的问题一个字也不用改，却得重新算，尤其要看看最后一个位置。反过来，如果保留原来的线路，只把站牌上的名字全换掉，答案似乎不该变。不只是这个问题：只要提问时不指名道姓，换站牌就不该改变答案。要弄清这两种变化为什么不同，得先分开句子本身和给句子提供解释的对象。

《数学逻辑与集合论》第四章给出一般的带等号签名与满足关系。这里先回顾正元关系符号这一约定下的语法和语义，再把它们用于两个比较问题：同构何时保持真值，以及真值相同是否足以推出同构。

## 1.1 语言只规定可以怎么说

**定义 1.1（一阶语言与结构）。** 一阶语言 $L$ 指定一套非逻辑符号，分为常元符号、函数符号和关系符号。每个函数符号和关系符号都有一个固定的正整数元数，常元单列。各语言共用等号、逻辑联结词、量词和一张可数无限的变量表 $\mathrm{Var}$。$L$ 可以没有任何非逻辑符号。

一个 $L$-结构 $\mathcal A$ 由非空集合 $A$ 和对 $L$ 中各符号的解释组成。$A$ 叫作论域。常元 $c$ 的解释是元素 $c^{\mathcal A}\in A$；$n$ 元函数符号 $f$ 的解释是定义在整个 $A^n$ 上的函数 $f^{\mathcal A}:A^n\to A$；$n$ 元关系符号 $R$ 的解释是子集 $R^{\mathcal A}\subseteq A^n$。等号不由各结构另行指定，它总表示两个元素相同。

例如，语言里只有一个二元关系符号 $R$ 时，$R(x,y)$ 可以读成“从 $x$ 可以直接到 $y$”。“二元”只规定这里有两个位置，并不保证能往返，也不规定能否从一个点到它自己。这些都要看结构把哪些有序对放进 $R$ 的解释里。

**定义 1.2（项、公式与句子）。** $L$-项按以下规则有限次构成：变量和常元是项；若 $f$ 是 $n$ 元函数符号，$t_1,\ldots,t_n$ 是项，则 $f(t_1,\ldots,t_n)$ 是项。原子公式是 $t=u$ 或 $R(t_1,\ldots,t_n)$，其中各输入都是项，关系符号的元数必须与输入个数相符。从原子公式出发，有限次使用否定 $\neg$、合取 $\wedge$ 和存在量词 $\exists x$，得到 $L$-公式。其余常用记号中，$\forall x\,\varphi$ 缩写 $\neg\exists x\,\neg\varphi$，$\varphi\vee\psi$ 缩写 $\neg(\neg\varphi\wedge\neg\psi)$，$t\ne u$ 缩写 $\neg(t=u)$。

项中的变量出现，若不在约束同名变量的量词的作用范围内，就叫作自由出现；量词上标明所约束的变量本身不计为项中的出现。公式 $\varphi$ 中有自由出现的变量组成集合 $\mathrm{FV}(\varphi)$。没有自由变量的公式叫作**句子**。比如 $\exists y\,R(x,y)$ 留着 $x$ 没有指定；再在外面加上 $\forall x$，才问遍了每一个出发点。

## 1.2 给变量填值，再计算真假

图画好了，$R(x,y)$ 的答案仍可能随 $x,y$ 的填法而变。赋值负责填这些空位。处理量词时，每次只更换指定变量的值，结构里的线路或次序并不跟着改变。

**定义 1.3（赋值与满足）。** $\mathcal A$ 中的一个赋值是函数 $s:\mathrm{Var}\to A$。对 $a\in A$，用 $s[x\mapsto a]$ 表示把 $x$ 的值改为 $a$、其余变量取值不动的新赋值。

项 $t$ 在 $\mathcal A$ 中按 $s$ 取到的值记作 $t^{\mathcal A}[s]$。变量取 $s(x)$，常元取 $c^{\mathcal A}$；函数项先算各输入项，再应用结构里的函数：
$$
(f(t_1,\ldots,t_n))^{\mathcal A}[s]
=f^{\mathcal A}\bigl(t_1^{\mathcal A}[s],\ldots,t_n^{\mathcal A}[s]\bigr).
$$

记 $\mathcal A,s\models\varphi$ 表示 $\varphi$ 在这个结构和赋值下为真。等式 $t=u$ 当且仅当两项取值相同才真；关系式 $R(t_1,\ldots,t_n)$ 当且仅当各项取值组成的元组属于 $R^{\mathcal A}$ 才真。否定在子公式为假时为真，合取在两个子公式都真时为真。量词的规则是
$$
\mathcal A,s\models\exists x\,\varphi
\quad\Longleftrightarrow\quad
(\exists a\in A)\ \mathcal A,s[x\mapsto a]\models\varphi.
$$
因此，$\forall x\,\varphi$ 要求对每个 $a\in A$，更换后的赋值都使 $\varphi$ 为真。量词挑选的是论域中的元素，而不是给关系或函数另选一种解释。对句子 $\sigma$，记 $\mathcal A\models\sigma$ 表示对每个赋值 $s$ 都有 $\mathcal A,s\models\sigma$。

**命题 1.4（满足只依赖自由变量）。** 设 $\mathcal A$ 是一个 $L$-结构，$\varphi$ 是一个 $L$-公式，$s,r$ 是 $\mathcal A$ 中的赋值。若 $s,r$ 在 $\mathrm{FV}(\varphi)$ 上相同，则 $\mathcal A,s\models\varphi$ 当且仅当 $\mathcal A,r\models\varphi$。

**证明。** 先按定义 1.2 的项构造归纳。两个赋值若在项中出现的变量上相同，变量项就取相同的值；常元项本来就不依赖赋值。对于函数项，各输入项由归纳假设取值相同，再应用定义 1.3 中的同一个函数，结果也相同。

再按公式构造归纳。原子公式里的变量都是自由的，所以其中各项在两个赋值下取值相同，原子公式的真值一致。对否定和合取，每个直接子公式的自由变量都在原公式的自由变量集合中，故归纳假设给出各子公式的真值一致，再按定义 1.3 计算即可。

若公式是 $\exists x\,\psi$，两个赋值原先在 $\mathrm{FV}(\psi)\setminus\{x\}$ 上相同。对每个 $a\in A$，更新后的 $s[x\mapsto a],r[x\mapsto a]$ 在 $\mathrm{FV}(\psi)$ 上相同。由归纳假设，能使 $\psi$ 成立的 $a$ 在两边完全一样，因而存在量词的真值也一样。

特别地，计算句子的真值只需任取一个初始赋值。论域非空保证这样的赋值总能选到，例如把所有变量先赋成同一个元素。

**例题 1.5（在图和有序集中计算同一个句子）。** 设 $L$ 只有二元关系符号 $R$。取论域都是 $D=\{0,1,2\}$ 的两个结构：路径图 $\mathcal G$ 和严格有序集 $\mathcal O$，其中
$$
R^{\mathcal G}=\{(0,1),(1,0),(1,2),(2,1)\},
\qquad
R^{\mathcal O}=\{(i,j)\in D^2:i<j\}.
$$
判断 $\sigma=\forall x\,\exists y\,R(x,y)$ 在这两个结构中的真值。若换成单点无环图，或换成用严格小于解释 $R$ 的自然数序 $\mathcal N=(\mathbb N,<)$，结果又怎样？

**解。** 由命题 1.4，可先固定任意赋值。按定义 1.3 展开两个量词，先把 $x$ 设成论域中任取的 $a$，再看能否把 $y$ 设成某个 $b$，使 $(a,b)$ 属于 $R$ 的解释。

在 $\mathcal G$ 中，$a=0,1,2$ 时可分别取 $b=1,0,1$，所以 $\mathcal G\models\sigma$。在 $\mathcal O$ 中取 $a=2$，没有 $b\in D$ 使 $2<b$，所以 $\mathcal O\not\models\sigma$。自然数序没有这个末尾障碍：每个 $a$ 都可取 $b=a+1$，故 $\mathcal N\models\sigma$。单点无环图则没有任何可用的有序对，$\sigma$ 为假。若给那个点加上自环，$\sigma$ 就会变真：句子本身没有要求 $y$ 与 $x$ 不同。

## 1.3 换名字为什么不改变真值

只换站名，意味着站点可以一一对应，哪些站之间有线路也必须跟着对应。对带常元或函数的结构，还要保证指定的元素和函数的结果一起搬过去。

**定义 1.6（同构）。** 设 $\mathcal A,\mathcal B$ 是同一语言 $L$ 的结构，论域分别为 $A,B$。同构是双射 $h:A\to B$，满足下列条件。这里 $h\bar a$ 表示对元组 $\bar a$ 逐分量应用 $h$，各条件对相应类型的每个符号和每个适长元组都成立：
$$
\begin{aligned}
h(c^{\mathcal A})&=c^{\mathcal B},\\
h\bigl(f^{\mathcal A}(\bar a)\bigr)&=f^{\mathcal B}(h\bar a),\\
\bar a\in R^{\mathcal A}&\quad\Longleftrightarrow\quad h\bar a\in R^{\mathcal B}.
\end{aligned}
$$
若存在这样的 $h$，记 $\mathcal A\cong\mathcal B$。关系条件是双向的：换名不能丢掉一条边，也不能添出一条原来没有的边。

要证明所有句子的真值都不变，不能只跟踪句子。去掉一层量词之后，里面往往是有自由变量的公式，还得说明怎样把原来的赋值搬到新论域。

**命题 1.7（同构不变性）。** 设 $\mathcal A,\mathcal B$ 是一阶语言 $L$ 的结构，$h:A\to B$ 是同构。对 $\mathcal A$ 中任意赋值 $s$、任意 $L$-项 $t$ 和任意 $L$-公式 $\varphi$，都有
$$
t^{\mathcal B}[h\circ s]=h\bigl(t^{\mathcal A}[s]\bigr),
\qquad
\mathcal A,s\models\varphi
\quad\Longleftrightarrow\quad
\mathcal B,h\circ s\models\varphi.
$$
特别地，对每个 $L$-句子 $\sigma$，$\mathcal A\models\sigma$ 当且仅当 $\mathcal B\models\sigma$。

**证明。** 先对项归纳。变量项的等式就是 $(h\circ s)(x)=h(s(x))$。常元项的等式是定义 1.6 的常元条件。对于函数项，令 $a_i=t_i^{\mathcal A}[s]$。由归纳假设，该项的各个输入在 $\mathcal B$ 中是 $h(a_i)$。按定义 1.3 求值，再用定义 1.6 的函数条件，得到
$$
f^{\mathcal B}\bigl(h(a_1),\ldots,h(a_n)\bigr)
=h\bigl(f^{\mathcal A}(a_1,\ldots,a_n)\bigr),
$$
正是所需等式。

再对公式归纳。对原子等式，两项的原值相等当且仅当它们的像相等，这里用到 $h$ 的单射性。对原子关系式，各项取值组成的元组从 $\bar a$ 变成 $h\bar a$，由定义 1.6 的关系条件，真值不变。对否定和合取，归纳假设给出各子公式的真值一致，定义 1.3 的联结词规则就给出整个公式的真值一致。

设公式为 $\exists x\,\psi$。对每个 $a\in A$，
$$
h\circ\bigl(s[x\mapsto a]\bigr)=(h\circ s)[x\mapsto h(a)].
$$
两边在 $x$ 处都取 $h(a)$，在其他变量处都取原值经 $h$ 得到的像。若 $\mathcal A,s\models\exists x\,\psi$，取定义 1.3 给出的见证 $a$；由归纳假设，$h(a)$ 是右边结构中的见证。反过来，若右边有见证 $b\in B$，由满射性取 $a\in A$ 使 $h(a)=b$。对上述更新后的赋值使用归纳假设，$\psi$ 在左边也成立，所以 $a$ 是左边的见证。

对句子，命题 1.4 允许分别用 $s$ 和 $h\circ s$ 验算，不必再考虑其他赋值。这就证明了最后的结论。

例题 1.5 的 $\mathcal G$ 和 $\mathcal O$ 共用三个元素，却不可能同构：$\sigma$ 已经把它们区分开了，不必逐个试验三点间的双射。

## 1.4 句子能不能认出整个结构

**定义 1.8（初等等价）。** 同一语言 $L$ 的两个结构 $\mathcal A,\mathcal B$ 称为**初等等价**（也称基本等价），记作 $\mathcal A\equiv\mathcal B$，如果对每个 $L$-句子 $\sigma$ 都有
$$
\mathcal A\models\sigma\quad\Longleftrightarrow\quad\mathcal B\models\sigma.
$$

命题 1.7 说明，同构的结构一定初等等价。反过来，知道每个句子的真值，能不能找回元素之间的一一对应？先把语言缩到只剩等号。这时公式虽然还能问几个元素是否彼此不同，却再也不能问它们之间有没有边、谁在谁前面。

**命题 1.9（只有等号时的无限论域）。** 设 $L$ 没有非逻辑符号。若 $\mathcal A,\mathcal B$ 是 $L$-结构，且 $A,B$ 都是无限集，则 $\mathcal A\equiv\mathcal B$。

**证明。** 对任意 $L$-公式 $\varphi$，令 $F=\mathrm{FV}(\varphi)$。设 $s,r$ 分别是两结构中的赋值。我们证明：如果它们在 $F$ 上有相同的相等格局，即对每个 $v,w\in F$ 都有
$$
s(v)=s(w)\quad\Longleftrightarrow\quad r(v)=r(w),
$$
那么 $\varphi$ 在这两个赋值下真值相同。

按定义 1.2 归纳。此处项只能是变量，原子公式只能比较两个变量是否相等，所以原子情形正是格局相同的条件。对否定和合取，相等格局限制到任一子公式的自由变量上仍相同，由归纳假设和定义 1.3 即得真值一致。

设 $\varphi=\exists x\,\psi$，则 $F=\mathrm{FV}(\psi)\setminus\{x\}$。若左边有见证 $a$，分两种情形选右边的值。若 $a=s(v)$ 对某个 $v\in F$ 成立，就取 $b=r(v)$；原来的格局保证，对每个 $w\in F$，$a=s(w)$ 当且仅当 $b=r(w)$。若 $a$ 不等于任何 $s(v)$，就从 $B$ 中选一个不等于任何 $r(v)$ 的 $b$，这可以做到，因为 $F$ 有限而 $B$ 无限。这样更新两个赋值之后，$x$ 与其他自由变量的相等情况也匹配了。由归纳假设，$\psi$ 在右边更新后的赋值下为真，故 $b$ 是右边的见证。反过来，若右边有见证 $b$，当 $b=r(v)$ 时取 $a=s(v)$，否则在无限的 $A$ 中避开有限集 $\{s(v):v\in F\}$ 选 $a$。更新后的赋值同样在 $\psi$ 的自由变量上格局相同，故归纳假设给出左边的见证。

句子的自由变量集合为空，任意两个赋值都满足格局条件。因此按定义 1.3 和定义 1.8，两结构初等等价。

**例题 1.10（初等等价却不同构）。** 在没有非逻辑符号的语言中，分别取论域 $\mathbb N$ 和 $\mathcal P(\mathbb N)$。证明这两个结构初等等价，却不同构。

**解。** 两个论域都是无限集；右边已经包含所有彼此不同的单元素集 $\{n\}$。由命题 1.9，两结构初等等价。若有满射 $h:\mathbb N\to\mathcal P(\mathbb N)$，令
$$
U=\{n\in\mathbb N:n\notin h(n)\}.
$$
因为 $U\subseteq\mathbb N$，满射性给出一个 $k$ 使 $h(k)=U$。这时 $k\in U$ 当且仅当 $k\notin h(k)$，也就是 $k\notin U$，矛盾。因此不存在这样的满射，更不存在定义 1.6 所要求的双射。

## 习题

[查看本章题解](SOLUTIONS.md#第一章)

<div data-mb-exercise="ch01-ex01">

**练习 1.1。** 设 $L$ 只有常元 $c$ 和一元函数符号 $f$。结构 $\mathcal A$ 的论域是 $\{0,1,2\}$，$c^{\mathcal A}=0$，且 $f^{\mathcal A}(0)=1$、$f^{\mathcal A}(1)=2$、$f^{\mathcal A}(2)=2$。考察
$$
\theta=(f(x)=x)\wedge\bigl(\exists x\,(f(x)=f(c))\bigr),
\qquad
\psi=\exists x\,\bigl((f(x)=x)\wedge(f(x)=f(c))\bigr).
$$
分别写出两式的自由变量集合，确定哪些赋值使 $\theta$ 成立，并判定 $\psi$ 在 $\mathcal A$ 中的真值。

</div>

<div data-mb-exercise="ch01-ex02">

**练习 1.2。** 在例题 1.5 的 $\mathcal G,\mathcal O,\mathcal N$ 中，分别判定句子
$$
\eta=\exists y\,\forall x\,\bigl((x=y)\vee R(x,y)\bigr)
$$
的真值。如果删除析取式中的 $x=y$，变成 $\exists y\,\forall x\,R(x,y)$，三个结果各怎样？在所有同语言的结构中，例题的 $\sigma$ 与这里的 $\eta$ 是否有一个能推出另一个？给出理由。

</div>

<div data-mb-exercise="ch01-ex03">

**练习 1.3。** 在例题 1.5 的语言中加入常元 $c$。令 $\mathcal G_i$ 保留 $\mathcal G$ 的论域和边，并令 $c^{\mathcal G_i}=i$，其中 $i=0,1,2$。构造从 $\mathcal G_0$ 到 $\mathcal G_2$ 的同构；再写一个新语言中的句子区分 $\mathcal G_0$ 和 $\mathcal G_1$。注意，$0,1,2$ 是论域元素的外部名称，并不是语言里的三个常元。

</div>

<div data-mb-exercise="ch01-ex04">

**练习 1.4。** 对每个正整数 $k$，只用等号和逻辑符号写一个句子，使它在非空论域中为真当且仅当论域恰有 $k$ 个元素。由此判定：在没有非逻辑符号的语言中，两个结构在什么条件下初等等价？

</div>

<div data-mb-exercise="ch01-ex05">

**练习 1.5。** 设一阶语言 $L$ 的非逻辑符号只有有限多个，$\mathcal A$ 是有限非空的 $L$-结构。构造一个 $L$-句子 $\chi_{\mathcal A}$，使得对任意 $L$-结构 $\mathcal B$，
$$
\mathcal B\models\chi_{\mathcal A}\quad\Longleftrightarrow\quad
\mathcal A\cong\mathcal B.
$$
据此证明：在这些条件下，若 $\mathcal B\equiv\mathcal A$，则 $\mathcal A\cong\mathcal B$。

</div>
