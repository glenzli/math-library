# 第一章　部分信息如何改变命题真值

一次样品复核分两步公布记录。第一天能看到样品编号，第二天才补入复核结果。令 $p$ 表示“这份样品通过复核”。第一天，表里没有支持 $p$ 的记录。能不能因此就在报告上写“样品没有通过复核”？不能。第二天补入的也许正是通过记录。反过来，如果表里已经有了正式签发的通过记录，按只补录、不撤回的规则，后续的表仍然支持 $p$。

这里容易混淆两句话：“眼前的记录还不能支持 $p$”，以及“从眼前的记录出发，任何相容的补充都不会支持 $p$”。第一句只检查手里的表，第二句还约束尚未拿到的表。如果把两句话都记成 $\neg p$，一次本来只是填补空白的更新，就会看起来像是在推翻一个已经成立的判断。要分清两者，得先说明一份记录可以怎样扩充。

## 1.1 信息可以怎样补充

把一份记录所给出的信息看作一个世界。若世界 $v$ 保留了世界 $w$ 的信息，并且可能补入更多，就写 $w\le v$。这里的先后不是钟表上的先后。一份记录不作改动，也算自己的后续；两份记录则可能互不可比。例如，一份只补了复核日期，另一份只补了检测读数，谁也不包含对方的全部记录。

**定义 1.1（有限 Kripke 模型）**　固定命题字母集 $\mathsf{At}$，其中包含互异的字母 $p,q$。一个有限 Kripke 模型是三元组 $\mathcal M=(W,\le,V)$，满足：

1. $W$ 是非空有限集合，元素称为世界。
2. $\le$ 是 $W$ 上的偏序，即自反、反对称且传递的二元关系。
3. $V:\mathsf{At}\to\mathcal P(W)$ 是原子赋值，其中 $\mathcal P(W)$ 是 $W$ 的幂集。对每个 $a\in\mathsf{At}$，集合 $V(a)$ 向上闭：对任意 $w,v\in W$，若 $w\in V(a)$ 且 $w\le v$，则 $v\in V(a)$。

写 $w<v$ 表示 $w\le v$ 且 $w\ne v$。记 $\uparrow w=\{v\in W:w\le v\}$，称它为 $w$ 的后续世界集合。由自反性，$w\in\uparrow w$。若 $\uparrow r=W$，称 $r$ 为根；模型不一定有根。若 $\uparrow t=\{t\}$，称 $t$ 为终点。

$V(a)$ 列出已经支持字母 $a$ 的世界。向上闭要求已有的支持不被补录撤回，并不要求每个世界都支持 $a$。$V(a)$ 可以是空集，也可以是整个 $W$。至于复合句子，不另给一张赋值表，而是根据联结词决定怎样检查。

**定义 1.2（公式与迫真）**　命题字母和常元 $\bot$ 是公式。若 $A,B$ 是公式，则 $(A\wedge B)$、$(A\vee B)$、$(A\to B)$ 也是公式。这里只取经这些规则有限次构成的公式。

在模型 $\mathcal M$ 中，记 $\mathcal M,w\Vdash A$ 表示世界 $w$ **迫真**公式 $A$。模型固定时简写为 $w\Vdash A$。没有世界迫真 $\bot$。对任意 $w\in W$、$a\in\mathsf{At}$ 及公式 $A,B$，其余从句为：

$$
\begin{aligned}
w\Vdash a
&\Longleftrightarrow w\in V(a),\\
w\Vdash(A\wedge B)
&\Longleftrightarrow w\Vdash A\ \text{且}\ w\Vdash B,\\
w\Vdash(A\vee B)
&\Longleftrightarrow w\Vdash A\ \text{或}\ w\Vdash B,\\
w\Vdash(A\to B)
&\Longleftrightarrow
\forall v\in\uparrow w\,\bigl(v\Vdash A\Longrightarrow v\Vdash B\bigr).
\end{aligned}
$$

析取从句里的“或”允许两支都迫真。记 $w\nVdash A$ 表示关系 $w\Vdash A$ 不成立；这是对迫真关系的描述，不是公式。公式里的 $\neg A$ 是 $A\to\bot$ 的缩写。

合取与析取只查当前世界。蕴涵则要查当前世界和它的每个后续世界。右侧的 $\Longrightarrow$ 写的是一条检查规则：在某个受检查的世界，如果前件迫真，后件就必须在**同一个世界**迫真。如果没有一处迫真前件，这条要求就没有被违反。虽然蕴涵从句会到别的世界查询，但所查询的总是更小的子公式，因此这仍是按公式结构给出的定义。

**例题 1.3（只查当前够不够）**　比较同一偏序 $W=\{r,t\}$、$r<t$ 上的两个模型。两者都取 $V(p)=\{t\}$，除 $p,q$ 外的字母都赋为空集。第一个模型取 $V(q)=\{t\}$，第二个取 $V(q)=\varnothing$。求两个模型中迫真 $p\to q$ 的世界。

**解。** $t$ 是终点，所以 $\{t\}$ 向上闭；空集也向上闭。两个赋值都满足定义 1.1。在第一个模型里，从 $r$ 要查 $r,t$ 两处。$r$ 不迫真 $p$，而 $t$ 既迫真 $p$ 又迫真 $q$，所以 $r\Vdash p\to q$。从 $t$ 只查 $t$，也满足定义 1.2 的蕴涵从句。在第二个模型里，$t$ 迫真 $p$ 却不迫真 $q$，而 $t$ 同时属于 $\uparrow r$ 和 $\uparrow t$，所以两处都不迫真 $p\to q$。

两个模型的根对 $p,q$ 给出的原子信息完全相同，根对 $p\to q$ 的判断却不同。差别出在补入信息之后，而不在根手里的记录上。

## 1.2 迫真沿偏序保留

原子的支持不会因为接收新信息而丢失，这是对赋值的要求。不过，蕴涵的检查范围会随世界改变，析取也可能只有一支受到支持。要知道复合公式是否同样保留，必须逐一检查迫真从句。

**命题 1.4（迫真的单调性）**　设 $\mathcal M=(W,\le,V)$ 是定义 1.1 的有限 Kripke 模型。对任意公式 $A$ 和任意 $w,v\in W$，若 $w\le v$ 且 $w\Vdash A$，则 $v\Vdash A$。

**证明。** 对 $A$ 的结构归纳。归纳假设是：对 $A$ 的每个直接子公式，结论在模型中任意一对满足 $w\le v$ 的世界上成立。以下固定这样一对世界，并假定 $w\Vdash A$。

若 $A$ 是字母 $a$，由定义 1.2 有 $w\in V(a)$。定义 1.1 的向上闭条件给出 $v\in V(a)$，所以 $v\Vdash a$。若 $A=\bot$，按定义 1.2，没有世界满足假定 $w\Vdash A$，因此这一情形不会违反结论。

若 $A=B\wedge C$，定义 1.2 给出 $w\Vdash B$ 和 $w\Vdash C$。对两个子公式分别用归纳假设，得到 $v\Vdash B$ 和 $v\Vdash C$，所以 $v\Vdash B\wedge C$。

若 $A=B\vee C$，则 $w$ 至少迫真 $B,C$ 中的一支。哪一支在 $w$ 迫真，归纳假设就保证哪一支在 $v$ 迫真，因而按析取从句有 $v\Vdash B\vee C$。

若 $A=B\to C$，任取 $u\in\uparrow v$。由 $w\le v\le u$ 和偏序的传递性，$u\in\uparrow w$。如果 $u\Vdash B$，就可用 $w\Vdash B\to C$ 的蕴涵从句得到 $u\Vdash C$。这对每个 $u\in\uparrow v$ 都成立，所以 $v\Vdash B\to C$。定义 1.2 的所有构造情形均已覆盖。

蕴涵这一步所用的事实是：到了 $v$，要查的每个世界原来就在 $w$ 的检查范围内。单调性保留的是**已有的迫真**，并不保留原先的空白。例题 1.3 中，$r$ 不迫真 $p$，但它的后续 $t$ 迫真 $p$。

## 1.3 不迫真不是否定

现在可以精确地问：什么样的记录足以支持 $\neg p$？展开缩写，要求的是 $p\to\bot$。由于没有世界迫真 $\bot$，只要有一份相容的后续记录支持 $p$，这项要求就会失败。

**命题 1.5（否定的迫真条件）**　在定义 1.1 的任意模型 $\mathcal M=(W,\le,V)$ 中，对任意公式 $A$ 和任意 $w\in W$，
$$
w\Vdash\neg A
\quad\Longleftrightarrow\quad
\forall v\in\uparrow w\ (v\nVdash A).
$$

**证明。** 按定义 1.2，$w\Vdash A\to\bot$ 要求每个 $v\in\uparrow w$ 在迫真 $A$ 时也迫真 $\bot$。如果其中有一个 $v$ 迫真 $A$，就会要求这个 $v$ 迫真 $\bot$，而定义排除了这种情况。反过来，如果这些 $v$ 全都不迫真 $A$，就没有一处迫真前件而不迫真后件，故 $w\Vdash A\to\bot$。

因为 $w$ 自己也在检查范围内，$w\Vdash\neg A$ 必定推出 $w\nVdash A$。但只知道 $w\nVdash A$，还不能替后续世界作判断。

**例题 1.6（两个世界里的信息缺口）**　取 $W=\{r,t\}$、$r<t$，令 $V(p)=\{t\}$，其余原子赋值为空。求 $p,\neg p,\neg\neg p$ 各自的迫真世界，并在两处检验 $p\vee\neg p$、$\neg\neg p\to p$ 和 $p\to\neg\neg p$。

**解。** $\{t\}$ 向上闭，且 $\uparrow r=\{r,t\}$、$\uparrow t=\{t\}$。按定义 1.2，$r\nVdash p$，而 $t\Vdash p$。因此，$t$ 在两个后续集合中都见证了“有世界迫真 $p$”。用命题 1.5，得到 $r\nVdash\neg p$ 和 $t\nVdash\neg p$。

于是 $\uparrow r$ 和 $\uparrow t$ 中都没有世界迫真 $\neg p$。再用命题 1.5，这次令其中的 $A$ 为 $\neg p$，得到 $r\Vdash\neg\neg p$ 和 $t\Vdash\neg\neg p$。特别地，根处有
$$
r\nVdash p,\qquad r\nVdash\neg p,\qquad r\Vdash\neg\neg p.
$$

按定义 1.2，根不迫真析取 $p\vee\neg p$，因为两支都不迫真；$t$ 迫真第一支，所以迫真这个析取。对 $\neg\neg p\to p$，根自己就迫真前件而不迫真后件，因此根不迫真这个蕴涵。在 $t$ 只须查 $t$，而那里前件和后件都迫真，所以 $t$ 迫真这个蕴涵。

交换前件与后件，结果就不同了。检验 $p\to\neg\neg p$ 时，从 $t$ 只查 $t$，那里两者都迫真；从 $r$ 还要查 $r$，但 $r$ 不迫真前件，也没有违反要求。因此两个世界都迫真 $p\to\neg\neg p$。

一个世界做不出上述反例。若 $W=\{r\}$，则 $\uparrow r=\{r\}$，命题 1.5 给出 $r\Vdash\neg p$ 当且仅当 $r\nVdash p$。对 $A=\neg p$ 再用一次同一命题，就得到 $r\Vdash\neg\neg p$ 当且仅当 $r\Vdash p$。这时既不会有两支都不迫真的缺口，也不会有双重否定迫真而原命题不迫真的缺口。

## 1.4 从肯定到双重否定

例题 1.6 中，从根或终点出发，都找得到迫真 $p$ 的世界：两次都可以找 $t$。在有分支的偏序里，从不同世界出发时，找到的支持不必落在同一处。把双重否定的两层检查分开写，就能看清这里的要求。

**命题 1.7（双重否定的后续条件）**　在定义 1.1 的任意模型 $\mathcal M=(W,\le,V)$ 中，对任意公式 $A$ 和任意 $w\in W$，
$$
w\Vdash\neg\neg A
\quad\Longleftrightarrow\quad
(\forall v\in\uparrow w)(\exists u\in\uparrow v)\ u\Vdash A.
$$

**证明。** 由命题 1.5，$w\Vdash\neg\neg A$ 当且仅当每个 $v\in\uparrow w$ 都不迫真 $\neg A$。固定其中一个 $v$，再用命题 1.5：如果 $\uparrow v$ 里一处也不迫真 $A$，那么 $v\Vdash\neg A$；如果有一处迫真 $A$，那么 $v\nVdash\neg A$。所以 $v\nVdash\neg A$ 恰好要求 $\uparrow v$ 里至少有一处迫真 $A$。把这个条件代回关于每个 $v$ 的要求，即得所述等价。这里的“没有”与“至少有一个”是对模型中世界集合的判断，并不是在公式中消去双重否定。

量词的次序很重要。仅仅从 $w$ 找到一个迫真 $A$ 的后续还不够。如果另有一个后续 $v$，从那里出发再也找不到支持 $A$ 的世界，$w$ 就不迫真 $\neg\neg A$。但若某处已经迫真 $A$，从那一处继续补充信息时，可以直接利用单调性。

**命题 1.8（从肯定到双重否定）**　设 $\mathcal M=(W,\le,V)$ 是定义 1.1 的有限 Kripke 模型。对任意公式 $A$ 和任意 $w\in W$，都有
$$
w\Vdash A\to\neg\neg A.
$$
特别地，模型中的每个世界都迫真 $p\to\neg\neg p$。

**证明。** 固定 $w$。按定义 1.2 的蕴涵从句，任取 $v\in\uparrow w$，假定 $v\Vdash A$，须证明 $v\Vdash\neg\neg A$。

为检验命题 1.7 在 $v$ 的条件，再任取 $u\in\uparrow v$。因为 $v\le u$ 且 $v\Vdash A$，命题 1.4 给出 $u\Vdash A$。现在要在 $\uparrow u$ 中找一处迫真 $A$ 的世界，就取 $u$ 自己：由自反性，$u\in\uparrow u$。这项选择对每个 $u\in\uparrow v$ 都有效，所以 $v\Vdash\neg\neg A$。由于 $v$ 是任取的，$w$ 的蕴涵检查完成。

这个证明不要求 $w$ 已经迫真前件。它说的是：无论在哪一个后续世界得到了 $A$，此后的每一步都保留它。逆向就不能这样做。例题 1.6 的根处，从每个后续都能找到支持 $p$ 的地方，却不能把那份支持算作根已经拥有的信息。

## 习题

[查看本章题解](SOLUTIONS.md#第一章)

<div data-mb-exercise="ch01-ex01">

**练习 1.1**　设 $W=\{r,s,t\}$，偏序由 $r<s<t$ 给出。令 $V(p)=\{s,t\}$，$V(q)=\{t\}$，其余原子赋值为空。分别求下列公式的迫真世界集合。对于每条不迫真的蕴涵，指出使检查失败的世界。
$$
p\wedge q,\qquad p\vee q,\qquad p\to q,\qquad q\to p,\qquad (p\to q)\to q.
$$

</div>

<div data-mb-exercise="ch01-ex02">

**练习 1.2**　设 $W=\{r,a,b\}$，除自反关系外只有 $r<a$ 和 $r<b$。令 $V(p)=\{a\}$，其余原子赋值为空。求 $p,\neg p,\neg\neg p$ 各自的迫真世界集合。用根 $r$ 说明为什么“有一个后续迫真 $p$”不足以保证 $\neg\neg p$。再直接按蕴涵从句检验 $r\Vdash p\to\neg\neg p$。

</div>

<div data-mb-exercise="ch01-ex03">

**练习 1.3**　只去掉定义 1.1 中原子赋值向上闭的要求，保留非空有限偏序和定义 1.2 的迫真从句。给出一个有根的两世界例子，使 $p$ 从根到另一个世界不再保留，且根不迫真 $p\to\neg\neg p$。按从句验证这两点。

</div>

<div data-mb-exercise="ch01-ex04">

**练习 1.4**　在定义 1.1 的任意模型中，设 $A,B$ 是公式，$w$ 是世界。

1. 证明 $w\Vdash\neg\neg(A\wedge B)$ 当且仅当 $w\Vdash\neg\neg A\wedge\neg\neg B$。
2. 把上面两个 $\wedge$ 都换成 $\vee$，判断哪一方向仍对所有模型、公式和世界成立。证明成立的方向，并给出另一方向的有限反例。

</div>

<div data-mb-exercise="ch01-ex05">

**练习 1.5**　设 $\mathcal M=(W,\le,V)$ 是定义 1.1 的模型。先证明对每个 $v\in W$，集合 $\uparrow v$ 中至少有一个终点。再证明：对任意 $w\in W$ 和任意公式 $A$，$w\Vdash\neg\neg A$ 当且仅当 $\uparrow w$ 中的每个终点都迫真 $A$。

</div>
