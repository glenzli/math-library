# 习题解答

## 第一章　方向类型和自由群不变量

<div data-mb-solution="cts-01-transitive-answer" data-mb-for="cts-01-transitive">

**1.1。** 从词项的次序出发，先在第一段形成组合：
$$
 \underbrace{\mathsf N/\mathsf N}_{\rm small}\ \underbrace{\mathsf N}_{\rm bird}
 \longrightarrow \mathsf N,\qquad
 \underbrace{\mathsf{NP}/\mathsf N}_{\rm every}\ \mathsf N
 \longrightarrow\mathsf{NP}.
$$
右侧 some fish 同样由 $\mathsf{NP}/\mathsf N,\mathsf N$ 归约成 $\mathsf{NP}$。然后 sees 右边等待这个宾语，应用
$$
  \frac{(\mathsf{NP}\backslash\mathsf S)/\mathsf{NP}
                        \qquad \mathsf{NP}}
       {\mathsf{NP}\backslash\mathsf S}.
$$
最后把此前形成的左 $\mathsf{NP}$ 与该结果组合，使用向左等待的应用得到 $\mathsf S$。树的外层结构为主语片段与动词宾语片段相接，每一步只用相邻成分。

</div>

<div data-mb-solution="cts-01-reverse-order-answer" data-mb-for="cts-01-reverse-order">

**1.2。** 原顺序的两类型正好匹配向左应用，故得 $\mathsf S$。令 $p=\mathsf{NP},s=\mathsf S$ 为两个不同的自由生成元，则反序的自由群积为 $p^{-1}sp$，它已约化且不同于单独的 $s$。按定理 1.2 的必要性，该反序不能归约为 $\mathsf S$。净出现次数则会将 $p^{-1}$ 和 $p$ 消掉而漏掉此差别。

</div>

<div data-mb-solution="cts-01-language-residual-answer" data-mb-for="cts-01-language-residual">

**1.3。** $u\in A/B$ 当且仅当 $ub=ab$。在自由字串的拼接中可消去最后一个 $b$，故 $u=a$，即 $A/B=\{a\}$。$u\in B\backslash A$ 则要求 $bu=ab$，左右首字母不同而不可能，所以 $B\backslash A=\varnothing$。

对任意语言 $X$，$XB\subseteq A$ 恰好要求 $X$ 中每个词都是 $a$，即 $X\subseteq\{a\}$；$BX\subseteq A$ 则只能在 $X$ 为空时成立，恰等价于 $X\subseteq\varnothing$。两个应用包含式分别给 $\{a\}\{b\}=\{ab\}=A$ 以及 $\{b\}\varnothing=\varnothing\subseteq A$。同样一个 $B$ 从不同方向作用，结果不同。

</div>

<div data-mb-solution="cts-01-group-false-positive-answer" data-mb-for="cts-01-group-false-positive">

**1.4。** $g(\mathsf N/\mathsf N)=g(\mathsf N)g(\mathsf N)^{-1}=1$，故两类型的群积为 $g(\mathsf S)$。但 $\mathsf N/\mathsf N$ 右侧必须是 $\mathsf N$，当前右侧却是原子 $\mathsf S$；它也没有向左等待的类型。因此唯一的二叶树没有合法规则。

另一例取 $(\mathsf{NP}\backslash\mathsf S,\mathsf{NP})$，净出现次数分别是 $\mathsf S$ 一次、$\mathsf{NP}$ 零次；交换测试通过。其自由群积却为 $\mathsf{NP}^{-1}\mathsf S\mathsf{NP}$，不能约化成 $\mathsf S$。这里的两个检验展示的是不同级别的必要条件，而都没有自动构造句法树。

</div>

<div data-mb-solution="cts-01-two-trees-answer" data-mb-for="cts-01-two-trees">

**1.5。** 按词项编号 $0,1,2$，$M_{\mathsf{NP}}(0,2)=1$，因为前两词使用向右应用；$M_{\mathsf{NP}}(1,3)=1$，因为后两词使用向左应用。这两个二词段均没有别的可达类型。

整段仅在 $k=1$ 或 $k=2$ 处切分。切在 $1$ 时，左词类型 $\mathsf{NP}/\mathsf{NP}$ 向右应用于整个后段；切在 $2$ 时，右词类型 $\mathsf{NP}\backslash\mathsf{NP}$ 向左应用于整个前段。每种切法内部都各有唯一树，故 $M_{\mathsf{NP}}(0,3)=1\cdot1+1\cdot1=2$。根没有第三切点，也没有其它匹配对子，因此穷尽全部分析。

</div>

## 第二章　组合语义与量词范围

<div data-mb-solution="cts-02-evaluate-two-scopes-answer" data-mb-for="cts-02-evaluate-two-scopes">

**2.1。** 对每个 $x$，集合 $\{y:(x,y)\in R\}$ 在 $x=b_1,b_2$ 时分别为 $\{f_1\},\{f_2\}$，其它两个标号对应空集。函数 $M_F$ 在前两集合上取一，故
$$
 V_1(M_F)(E_B)=E_B(\{b_1,b_2\})=1.
$$
反过来，对每个 $y$ 考察 $\{x:(x,y)\in R\}$。在 $f_1,f_2$ 时分别为 $\{b_1\},\{b_2\}$，均未包含整个 $B$；其余两个标号的集合为空，也不包含 $B$。因此内层函数 $E_B$ 对所有 $y$ 都给零，
$$
 V_2(M_F)(E_B)=M_F(\varnothing)=0.
$$
同一玩具语句的两项类型正确的语义运算在这个有限模型中给出了不同真假。

</div>

<div data-mb-solution="cts-02-empty-and-singleton-answer" data-mb-for="cts-02-empty-and-singleton">

**2.2。** 三种含空集的情形为：

| $B$ | $F$ | $\mathsf W$ | $\mathsf H$ |
| --- | --- | --- | --- |
| 空 | 非空 | 真 | 真 |
| 非空 | 空 | 假 | 假 |
| 空 | 空 | 真 | 假 |

第一行的存在量词可以任选一个 $y\in F$，它自动满足对空的 $B$ 的全称条件；第二行任何给定 $x$ 都没有见证；第三行则是空全称和空存在比较。若 $B,F$ 均非空且 $B=\{x_0\}$，两个条件都等价于存在 $y\in F$ 使 $(x_0,y)\in R$。若 $F=\{y_0\}$，两条件则都等价于对所有 $x\in B$ 有 $(x,y_0)\in R$。故单点情况必相同。

</div>

<div data-mb-solution="cts-02-same-quantifier-answer" data-mb-for="cts-02-same-quantifier">

**2.3。** 主宾语均为全称量词时，两个函数输出的条件分别为
$$
 \forall x\in B\ \forall y\in F,\ (x,y)\in R,\qquad
 \forall y\in F\ \forall x\in B,\ (x,y)\in R.
$$
两者都说 $B\times F\subseteq R$，故等价；若一方为空，笛卡尔积为空，两者均真。

主宾语均为存在量词时，两个函数分别表达 $\exists x\in B\exists y\in F$ 和 $\exists y\in F\exists x\in B$ 满足关系。两者都说 $(B\times F)\cap R\ne\varnothing$，故也等价；若一方为空，两者均假。正是全称和存在混合时，交换范围才可能改变这个模型中的真假条件。

</div>

<div data-mb-solution="cts-02-two-by-two-answer" data-mb-for="cts-02-two-by-two">

**2.4。** 每个非零的二元行可能为 $(1,0),(0,1),(1,1)$，所以 $\mathsf W$ 有 $3^2=9$ 个矩阵。满足 $\mathsf H$ 的矩阵，第一列全一时有 $4$ 种，第二列全一时也有 $4$ 种；两列全一重复计一次，故共有 $4+4-1=7$ 种。剩余的差事件有两种，正是两种排列矩阵；它们每行都有唯一的一，但共同列不存在。

十六个矩阵同等可能，故两个概率分别为 $9/16,7/16$，差 $2/16=1/8$。定理 2.3 给 $(1-(1/2)^2)^2=9/16$ 和 $1-(1-(1/2)^2)^2=7/16$，与直接枚举一致。

</div>

<div data-mb-solution="cts-02-reversed-quantifier-strength-answer" data-mb-for="cts-02-reversed-quantifier-strength">

**2.5。** 主语值现在是 $M_B$，宾语值为 $E_F$。$V_1(E_F)(M_B)$ 表达 $\exists x\in B\,\forall y\in F$ 有 $(x,y)\in R$，即存在一个鸟标号关系到所有鱼标号；$V_2(E_F)(M_B)$ 则是 $\forall y\in F\,\exists x\in B$ 有 $(x,y)\in R$。前者给出一个共同见证，因此蕴涵后者。对练习 2.1 的两条对角关系，每个 $y$ 都存在适当的 $x$，但任何单独的 $x$ 都没有关系到全部 $y$，所以 $V_2$ 取一，$V_1$ 取零。把主语、宾语的量词换过来后，较强的不是同一个词典方案。

</div>
