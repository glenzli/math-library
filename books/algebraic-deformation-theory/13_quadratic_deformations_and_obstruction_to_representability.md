# 第十三章　秩二形变的参数与不可代表性

给二次代数的生成元取定一个名字，系数就可以唯一记录下来；忘掉这个名字以后，乘一个模极大理想为 $1$ 的单位就可能改写系数。但同一个小底环上的形变还可能在两边分别有提升，合起来的结果却不唯一。下面把这两个现象分开计算，并用后一个现象排除**任何**环的形式代表性，而不只是排除一个候选参数底。

## 13.1　记住或忘掉迹零生成元

以下假设 $\operatorname{char}k\ne2$，$A=k[x]/(x^2)$，$R\in\mathsf{Art}_k$。按[第六章](06_truncated_polynomial_deformations_and_coordinate_changes.md)，每个带标记形变可写为
$$
B_R(d)=R[X]/(X^2-d),\qquad d\in\mathfrak m_R .
$$
这里 $X$ 是迹零的原生成元提升：若原关系为 $X^2=pX+q$，乘以 $X$ 的 $R$-线性迹为 $p$，于是将 $X$ 换成 $X-p/2$ 后，才有上述形式。带标记同构必须保持乘法迹，因此在两个迹零生成元之间只能把一个送到另一个的 $u$ 倍，其中 $u\in1+\mathfrak m_R$。

若把这样的迹零提升也作为额外数据保留，且同构必须送固定的生成元到固定的生成元，就得到函子 $\operatorname{Fr}_A$。在给定基 $1,X$ 下，$d$ 唯一；反过来每个 $d\in\mathfrak m_R$ 都给一个自由秩二的商与指定生成元。因此
$$
\operatorname{Fr}_A(R)\simeq h_{k[[t]]}(R),\qquad t\longmapsto d.
\tag{13.1}
$$
这个识别随底变换相容，因为新底上的关系仍为 $X^2=d$ 的底变换，迹零基也底变换为新迹零基。忘掉所选生成元，变回 $\operatorname{Def}_A$；定理 6.4 给出准确的识别规则：
$$
B_R(d)\cong B_R(e)
\quad\Longleftrightarrow\quad
d=u^2 e\text{ 对某个 }u\in1+\mathfrak m_R .
\tag{13.2}
$$
由于 $1+\mathfrak m_R$ 上的平方映射双射，也可写成“乘上某个余数为 $1$ 的单位”。这不是任意单位：保持特殊纤维上已选的标记，使缩放系数的余数必须是 $1$。在双数上，$u^2=1+2\varepsilon c$ 而 $d\in(\varepsilon)$，故 $u^2d=d$，所以忘掉框架在一阶仍是双射。由[第十二章](12_formal_smoothness_and_compatible_parameter_lifting.md)，(13.1) 到 $\operatorname{Def}_A$ 的忘却映射是 hull；下面不依赖这一事实来否定形式代表性。

## 13.2　在一条截断弧上数参数与自同构

**命题 13.1（截断一元底上的完整计数）。** 令 $R_a=k[\varepsilon]/(\varepsilon^a)$，$a\ge2$。每个形变恰由以下之一表示：零参数，或者 $d=c\varepsilon^e$，其中 $1\le e<a$ 且 $c\in k^\times$。对非零参数的自同构群由 $u\in1+\varepsilon^{a-e}R_a$ 给出；对零参数则由整个 $1+\varepsilon R_a$ 给出。

**证明。** 任一非零 $d$ 可按首次非零系数写成 $d=c\varepsilon^e v$，其中 $v\in1+\varepsilon R_a$。这种单位乘法不改变首次非零项的次数和系数；另一方面 (13.2) 允许用这样的单位逆消掉 $v$，所以分类恰如陈述。自同构条件为 $(u^2-1)d=0$，且 $u+1$ 是单位（其余数为 $2$），故等价于 $(u-1)d=0$。$d=c\varepsilon^e$ 的零化理想正是 $\varepsilon^{a-e}R_a$，由逐项乘 $\varepsilon^e$ 可直接看出；$d=0$ 则没有附加限制。

特别地，$k=\mathbb F_q$ 时，同构类数为 $1+(a-1)(q-1)$，非零类 $c\varepsilon^e$ 的自同构数为 $q^e$，零类为 $q^{a-1}$。因此参数不唯一、自同构不唯一、以及底变换能否抬升一个给定自同构，是三个不同的问题。例取 $R_{a+1}\to R_a$ 且两边都用 $d=\varepsilon$，大底自同构系数为 $1+\varepsilon^a b$，模 $\varepsilon^a$ 后恒为 $1$；而小底的自同构允许系数 $1+\varepsilon^{a-1}b$。故小底可用的某些对齐不会从大底的同一关系提升上来。

## 13.3　一个纤维中有整整一条 $k$

**引理 13.2（表示函子保持纤维积）。** 设 $R_1\to R_0\leftarrow R_2$ 在 $\mathsf{Art}_k$ 中有纤维积 $R_\star$，且 $T$ 为完备局部 $k$-代数。则
$$
h_T(R_\star)\longrightarrow h_T(R_1)\times_{h_T(R_0)}h_T(R_2)
$$
为双射。因此若一个函子由某个 $T$ 形式代表，它必满足这个双射条件。

**证明。** 两个向 $R_i$ 的态射在 $R_0$ 里相同，恰当逐元素组成的有序对都属于 $R_\star$；这样得到的映射唯一，并保运算。若二者均局部，极大理想中元素在两边都被送入各自的极大理想，故配对映射局部。两边各杀掉 $\mathfrak m_T$ 的某个幂，因此共同杀掉足够高的一个幂，配对映射也连续。反向投影显然，故得双射。这个必要条件只用表示函子的定义，不需假设它光滑。

**定理 13.3（形变函子不被任何参数环形式代表）。** 对 $A=k[x]/(x^2)$ 及 $\operatorname{char}k\ne2$，$\operatorname{Def}_A$ 不由任何完备局部 $k$-代数形式代表。更确切地，对任意 $n\ge2$，在 $R_{n+1}\to R_n\leftarrow R_{n+1}$ 的纤维积上，限制到两边的形变均为 $B_{R_{n+1}}(\varepsilon)$ 的那些同构类恰由 $k$ 参数化。

**证明。** 对 $R_\star=R_{n+1}\times_{R_n}R_{n+1}$ 记 $v=(\varepsilon,\varepsilon)$、$z=(0,\varepsilon^n)$。相容两元组的截断前系数相同，只有最后一级系数可相差，故 $1,v,\ldots,v^n,z$ 为 $k$-基，且 $v^{n+1}=vz=z^2=0$。

设在所问纤维内，取一个迹零参数 $d\in\mathfrak m_{R_\star}$。两边按命题 13.1 都是一阶首项 $\varepsilon$，故 $d=v\,w(v)+c z$，其中 $w(v)$ 是常数项为 $1$ 的多项式，$c\in k$ 唯一。乘上 $w(v)^{-1}\in1+\mathfrak m_{R_\star}$ 不改变类，且 $w(v)^{-1}z=z$，于是可归一为 $v+c z$。反过来这种参数在左边投影为 $\varepsilon$，右边投影为 $\varepsilon+c\varepsilon^n$，二者均代表指定的一阶首项 $\varepsilon$ 的类。再检查不同 $c$ 不会被识别：任何余数为 $1$ 的单位乘 $v+c z$，只能改变 $v^2,\ldots,v^n$ 的系数，不能改变 $z$ 系数，因为 $v z=z^2=0$。所以 $c$ 恰给出这个纤维的全部不同类。

特别是 $c=0$ 和 $c=1$ 给出两个不同的 $R_\star$ 形变，左右同构类却完全相同；这违背了引理 13.2 的单射性，故没有环能形式代表 $\operatorname{Def}_A$。$n=2$ 时也可与[第七章](07_base_change_and_artin_fiber_product_gluing.md)的拼接计算对照：若记录左右形变**以及**它们在共同底上的同构，$c$ 来自无法被两侧提升的对齐差异；只记录左右的同构类会遗忘这项信息。这里的障碍因此不是不存在平坦提升，而是丢掉对齐后无法唯一拼接。

## 习题

[查看本章题解](SOLUTIONS.md#第十三章)

<div data-mb-exercise="ch13-ex01">

**练习 13.1。** 在 $R_4=\mathbb F_3[\varepsilon]/(\varepsilon^4)$ 上，列出所有不同同构类的规范二次参数，分别给出 $d=0$ 与 $d=\varepsilon^2$ 的带标记自同构群大小。

</div>

<div data-mb-exercise="ch13-ex02">

**练习 13.2。** 设 $\operatorname{char}k\ne2$，在 $R_4$ 上比较 $\varepsilon^2+2\varepsilon^3$、$\varepsilon^2$、$2\varepsilon^2$ 三个参数。写出前两个之间的具体带标记同构，说明第三个为何不能和它们识别。

</div>

<div data-mb-exercise="ch13-ex03">

**练习 13.3。** 在 $R_4\times_{R_3}R_4$ 上写出两个不同的二次形变，使它们在两个 $R_4$ 上的限制分别同构。求一个把右边的限制同构到标准参数 $\varepsilon$ 的具体缩放，并说明它为何不产生纤维积上的全局同构。

</div>

<div data-mb-exercise="ch13-ex04">

**练习 13.4。** 在 $R_4\to R_3$ 上两边用同一关系 $X^2=\varepsilon^2$。求两边带标记的自同构群，写出还原映射的像和核，并给出小底上一个不能从大底还原得到的自同构。

</div>

<div data-mb-exercise="ch13-ex05">

**练习 13.5。** 若改在剩余域 $k$ 上作纤维积，即任取 $R_1,R_2$ 考虑 $R_1\times_k R_2$，证明
$$
\operatorname{Def}_A(R_1\times_k R_2)
 \longrightarrow \operatorname{Def}_A(R_1)\times\operatorname{Def}_A(R_2)
$$
反而是双射。指出本题与定理 13.3 的构造在单位配对上有什么不同。

</div>
