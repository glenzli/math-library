# 第二章　把一阶公式解释成赋值集合

设 $R(x,y)$ 表示从 $x$ 指向 $y$ 的边。公式 $\exists y\,R(x,y)$ 描述有出边的 $x$。如果把公式的含义统一表示为整个赋值空间的子集，存在量词就可以直接用第一章的柱化计算。这一做法还区分了两个问题。在给定结构中，哪些公式表示同一个集合？如果让结构变化，需要用多少个结构才能检验两个公式处处等价？本章先证明第一个解释的运算规则，再利用可数初等子结构回答第二个问题。

## 2.1 语法与赋值集合

本章取一个可数的带等号关系语言 $L$，每个非逻辑符号都是有限正元关系符号。论域非空。个体变元是 $v_i$，指标 $i$ 取遍 $I=\mathbb N_0$。项只有变元。原子公式为 $v_i=v_j$ 和 $R(v_{i_1},\ldots,v_{i_r})$。用 $\bot,\neg,\wedge,\exists v_i$ 生成公式。析取和全称量词可由这些联结词与量词定义。这个约定中没有函数符号、常元或零元关系符号。

给定 $L$-结构 $\mathfrak M$，以 $M$ 表示其论域。对每个公式取其赋值集合
$$
\llbracket\varphi\rrbracket_{\mathfrak M}
  =\{s\in M^I:\mathfrak M,s\models\varphi\}.
$$
按一阶满足关系，原子关系式的赋值集合为
$$
\llbracket R(v_{i_1},\ldots,v_{i_r})\rrbracket_{\mathfrak M}
 =\{s:(s_{i_1},\ldots,s_{i_r})\in R^{\mathfrak M}\}.
$$
这里允许变元在一个原子式中重复出现。等式的赋值集合是 $d_{ij}^{\mathfrak M}=\{s:s_i=s_j\}$。

**定理 2.1（集合解释的运算规则）。** 在满柱状集合代数 $\mathrm{Cs}_I(M)$ 中，
$$
\begin{aligned}
\llbracket\bot\rrbracket_{\mathfrak M}&=\varnothing,\\
\llbracket\neg\varphi\rrbracket_{\mathfrak M}&=M^I\setminus\llbracket\varphi\rrbracket_{\mathfrak M},\\
\llbracket\varphi\wedge\psi\rrbracket_{\mathfrak M}
  &=\llbracket\varphi\rrbracket_{\mathfrak M}\cap\llbracket\psi\rrbracket_{\mathfrak M},\\
\llbracket\exists v_i\,\varphi\rrbracket_{\mathfrak M}
  &=c_i\llbracket\varphi\rrbracket_{\mathfrak M}.
\end{aligned}
\tag{2.1}
$$
并且 $\varphi$ 的自由变元指标集 $\operatorname{FV}(\varphi)$ 支持 $\llbracket\varphi\rrbracket_{\mathfrak M}$。

**证明。** 原子式按定义计算。$\bot$ 在每个赋值下为假，否定和合取依次对应补集和交集。对存在式，$\mathfrak M,s\models\exists v_i\,\varphi$ 当且仅当某个 $a\in M$ 满足 $\mathfrak M,s[i:=a]\models\varphi$。式 (2.1) 的最后一行恰好复述这条语义子句。

自由变元支持由公式结构归纳。原子式只读取出现的坐标，$\bot$ 读取零个坐标。否定保留原支持集，合取取两个支持集的并。对于 $\exists v_i\,\varphi$，设 $s,t$ 在 $\operatorname{FV}(\varphi)\setminus\{i\}$ 上相同。若 $s$ 有见证 $a$，则 $s[i:=a]$ 与 $t[i:=a]$ 在 $\operatorname{FV}(\varphi)$ 上相同。归纳假设把 $\varphi$ 的真值由前一个赋值传给后一个，故 $t$ 也有见证 $a$。交换 $s,t$ 得另一方向。这也适用于内层量词重新绑定同名变元，因为每一步只替换当前赋值的一个坐标。$\square$

每个公式只含有限多个自由变元，所以所有公式赋值集合都有有限支持。[第一章](01_cylindrification_and_coordinate_replacement.md)练习 1.3 给出了一个满柱状集合代数元素，它在每个柱化下都不变，却没有有限支持。于是满柱状集合代数在某些底集上严格大于公式给出的子代数。对句子 $\sigma$，支持集为空；若 $\mathfrak M\models\sigma$，则 $\llbracket\sigma\rrbracket_{\mathfrak M}=M^I$，否则等于 $\varnothing$。

**例 2.2（消去一个坐标）。** 取 $M=\{0,1,2\}$、$R^{\mathfrak M}=\{(0,1),(1,2)\}$。对 $\varphi=\exists v_1\,R(v_0,v_1)$，只要 $s_0=0$ 或 $1$ 就能找到 $v_1$ 的新取值。若 $s_0=2$ 则找不到。因此
$$
\llbracket\varphi\rrbracket_{\mathfrak M}=\{s:s_0\in\{0,1\}\}.
$$
$s_1$ 的原取值不进入计算，其余坐标也不进入计算。其原因分别是柱化和原子式的坐标范围。

## 2.2 固定结构给出的公式商

对公式定义 $\varphi\equiv_{\mathfrak M}\psi$ 当且仅当它们在 $\mathfrak M$ 的每个赋值下真值相同，亦即 $\llbracket\varphi\rrbracket_{\mathfrak M}=\llbracket\psi\rrbracket_{\mathfrak M}$。式 (2.1) 保证等价关系与 $\neg,\wedge,\exists v_i$ 相容，所以这些运算可以逐一在等价类上定义。把 $[\bot]$、$[\neg\bot]$ 与 $[v_i=v_j]$ 指定为对应常量，就得到公式商代数。映射
$$
[\varphi]_{\mathfrak M}\longmapsto\llbracket\varphi\rrbracket_{\mathfrak M}
\tag{2.2}
$$
由定义可知良定义、单射，满射到所有可由公式定义的赋值集合。式 (2.1) 表明它保持运算和常量，因此公式商具体实现为 $\mathrm{Cs}_I(M)$ 的一个子代数。

**命题 2.3。** 同一语言的两个结构 $\mathfrak M,\mathfrak N$ 满足同样的句子，当且仅当它们在公式集上诱导同一个关系 $\equiv_{\mathfrak M}=\equiv_{\mathfrak N}$。

**证明。** 任给 $\varphi,\psi$，它们的自由变元指标并集是有限集。把 $\varphi\leftrightarrow\psi$ 的所有自由变元全称闭合，所得句子在一个结构中成立，当且仅当这两个公式在其中的每个赋值下同真值。满足同样句子因而给出相同的等价关系。反过来，对每个句子 $\sigma$，$\sigma\equiv_{\mathfrak M}\neg\bot$ 当且仅当 $\mathfrak M\models\sigma$。比较 $\mathfrak M,\mathfrak N$ 的等价关系就能读出每个句子的真值。$\square$

## 2.3 全局公式代数的集合索引表示

定义 $\varphi\equiv\psi$ 当且仅当 $\varphi\equiv_{\mathfrak M}\psi$ 对每个非空 $L$-结构 $\mathfrak M$ 成立。这仍与式 (2.1) 中的运算相容，得到全局公式商代数。接下来用实际的集合索引代替遍历所有结构。

**外部输入（向下 Löwenheim–Skolem）。** 《模型论》第二章定理 2.8 证明，若 $L$ 是带等号的可数一阶语言，$\mathfrak M$ 是非空 $L$-结构，$C\subseteq M$ 至多可数，则 $\mathfrak M$ 有非空的初等子结构 $\mathfrak A\preccurlyeq\mathfrak M$，其论域 $A$ 至多可数且包含 $C$。初等性保证用 $A$ 中的有限参数计算任一公式时，两结构给出相同真值。本节从该定理只用到有限的种子集合 $C$。

**定理 2.4（只在可数结构上检验全局等价）。** 令 $\mathcal C$ 为论域是某个非空正整数子集的全体 $L$-结构。则全局公式商有一个保持运算和常量的嵌入
$$
\begin{aligned}
\mathsf F_L/{\equiv}&\longrightarrow
    \prod_{\mathfrak N\in\mathcal C}\mathrm{Cs}_I(N),\\
[\varphi]&\longmapsto
    \bigl(\llbracket\varphi\rrbracket_{\mathfrak N}\bigr)_{\mathfrak N\in\mathcal C},
\end{aligned}
\tag{2.3}
$$
其中 $\mathsf F_L$ 是 $L$-公式的集合。

**证明。** 选论域就是选 $\mathbb N_{>0}$ 的一个非空子集。每个 $r$ 元关系的解释可选自 $\mathcal P(\mathbb N_{>0}^{\,r})$，再要求它是该论域的 $r$ 次幂的子集。因此 $\mathcal C$ 是集合，可以作式 (2.3) 的直积。$\equiv$ 的定义给出良定义性，式 (2.1) 给出各坐标上的运算相容性。

若 $\varphi\not\equiv\psi$，取一个区分二者的结构 $\mathfrak M$ 和赋值 $s$。令
$$
J=\operatorname{FV}(\varphi)\cup\operatorname{FV}(\psi),\qquad
C=\{s_i:i\in J\}.
$$
$C$ 有限，向下定理给出包含 $C$ 的可数或有限初等子结构 $\mathfrak A$。在其非空论域 $A$ 中选 $a_0$，定义赋值 $t\in A^I$，在 $J$ 上令 $t_i=s_i$，其余坐标令 $t_i=a_0$。把 $t$ 视为 $\mathfrak M$ 中的赋值时，定理 2.1 保证两个公式的真值各自与在 $s$ 下相同。由于所有自由变元的取值都在 $A$ 中，初等性把这一真值差别保留到 $\mathfrak A$。把 $A$ 通过双射改名为某个非空的正整数子集，同时搬运每个关系和赋值，即得一个 $\mathcal C$ 中的结构与仍能区分二者的赋值。搬运保持原子式，并在取补、取交、选择见证时保留真值。因此式 (2.3) 的两像在这个坐标不同，嵌入为单射。$\square$

## 习题

<div data-mb-exercise="ch02-ex01">

**练习 2.1。** 在例 2.2 的结构中计算 $\llbracket\exists v_1\,(R(v_0,v_1)\wedge v_1=v_2)\rrbracket_{\mathfrak M}$。写出任一赋值 $s$ 成为成员的充要条件。

</div>

<div data-mb-exercise="ch02-ex02">

**练习 2.2。** 比较公式 $(\exists v_0\,R(v_0,v_1))\wedge R(v_0,v_1)$ 与 $\exists v_0\,(R(v_0,v_1)\wedge R(v_0,v_1))$ 的自由变元指标。在例 2.2 的 $s_0=2$、$s_1=1$ 的赋值下分别求真值。

</div>

<div data-mb-exercise="ch02-ex03">

**练习 2.3。** 对 $\varphi=\exists v_1\,\neg(v_1=v_0)$，分别在单元素结构和至少有两个元素的结构中求赋值集合。说明 $\varphi$ 在后一类结构中与 $\neg\bot$ 等价，检验其全局等价性。

</div>

<div data-mb-exercise="ch02-ex04">

**练习 2.4。** $L$ 只有等号，论域为 $\{0,1\}$。证明 $X=\{s:s_0=0\}$ 有有限支持而不能由一个 $L$-公式定义。提示是同时交换所有坐标上的 $0$ 和 $1$。

</div>

<div data-mb-exercise="ch02-ex05">

**练习 2.5。** 任给 $n\ge1$，构造两个等号语言的公式，它们在所有大小至多为 $n$ 的非空结构中等价，但在式 (2.3) 的某个坐标可区分。指出这个坐标可取什么论域。

</div>
