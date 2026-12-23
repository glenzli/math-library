# 第十七章　关系表的概念格与完备格表示

一张表的行是标本，列是特征，表格里的记号表示这件标本具备这个特征。任选几件标本，找它们的共同特征，然后找齐满足这些特征的全部标本。往返一次就够了吗？若每列又能用来从上方描述某个完整格中的元素，那么格的全部并和交能否仅靠这样一张二元表恢复？本章把这些问题化成两类反单调运算。

## 17.1　全满矩形怎样扩到不能再大

令 $G$ 为对象集、$M$ 为属性集，关系 $R\subseteq G\times M$ 表示对象具有相应属性，三元组 $(G,M,R)$ 称为一个**形式背景**。对 $A\subseteq G$、$B\subseteq M$ 定义
$$
A^{\triangleright}=\{\mu\in M:(\forall g\in A)\ gR\mu\},\qquad
B^{\triangleleft}=\{g\in G:(\forall \mu\in B)\ gR\mu\}.
$$
一个**形式概念**是满足 $A^{\triangleright}=B$ 和 $B^{\triangleleft}=A$ 的对 $(A,B)$；$A$ 称外延，$B$ 称内涵。若有 $A\times B\subseteq R$，只能推出 $A\subseteq B^{\triangleleft}$、$B\subseteq A^{\triangleright}$；再满足两个等号，才说明矩形在按两坐标包含排序时达到极大。若有一个严格包含可扩大对应一侧，反之任意更大的全满矩形都必须逐坐标满足这些包含，无法越过两个等号。空行族的共同属性是全体 $M$，空属性族的共同对象是全体 $G$，这些边界也用同一公式。

按外延包含给概念排序。对两个概念有
$$
(A,B)\le(C,D)\quad\Longleftrightarrow\quad A\subseteq C
\quad\Longleftrightarrow\quad D\subseteq B .
$$
两个等价来自反单调性及两个定义等式；所以对象越多，完整的共同属性越少。因
$$
B\subseteq A^{\triangleright}\quad\Longleftrightarrow\quad A\subseteq B^{\triangleleft},
$$
这正是[第四章](04_galois_connections_and_closures.md)的反单调 Galois 连接，两个复合分别为闭包。

**命题 17.1（概念格）。** 形式概念构成完备格。对任意一族概念 $(A_i,B_i)$，其下确界和上确界分别为
$$
\begin{aligned}
\bigwedge_i(A_i,B_i)
&=\left(\bigcap_i A_i,\left(\bigcap_i A_i\right)^{\triangleright}\right),\\
\bigvee_i(A_i,B_i)
&=\left(\left(\bigcup_i A_i\right)^{\triangleright\triangleleft},
              \bigcap_i B_i\right).
\end{aligned}
\tag{17.1}
$$

**证明。** 一个概念由外延唯一确定，外延集合恰是闭包 $A\mapsto A^{\triangleright\triangleleft}$ 的不动点。因此与[第十六章](16_dedekind_macneille_completion_and_density.md)的计算一样，任意交已闭，而任意并需取闭包。交已闭也可直接看出：$\bigcap_i A_i=(\bigcup_i B_i)^{\triangleleft}$，右端是反向取共同对象的像，自动不动。并的内涵是 $(\bigcup_i A_i)^{\triangleright}=\bigcap_i B_i$，因为加上双闭包不改变共同属性。这样便得到 (17.1)；空交按各自全集读。

**例 17.2（一张六概念的表）。** 三个对象的属性分别为
$$
R_a=\{u,v\},\qquad R_b=\{v,w\},\qquad R_c=\{u\}.
$$
从空行族、各单行及各多行取交，得到的不同内涵恰是 $\{u,v,w\},\{u,v\},\{v,w\},\{u\},\{v\},\varnothing$。其外延依次为 $\varnothing,\{a\},\{b\},\{a,c\},\{a,b\},\{a,b,c\}$。例如只拿对象 $c$ 会记录属性 $u$；回读 $u$ 后，把同样有 $u$ 的 $a$ 一起收进，外延是 $\{a,c\}$，而不是 $\{c\}$。并运算中的“先合后闭”正是这种补充。

## 17.2　行与列怎样把完整格托起来

令对象概念 $\gamma(g)$ 为外延 $\{g\}^{\triangleright\triangleleft}$ 所给的概念，属性概念 $\eta(\mu)$ 为外延 $\{\mu\}^{\triangleleft}$ 所给的概念。$\gamma(g)$ 是含 $g$ 的最小外延；$\eta(\mu)$ 是所有具备 $\mu$ 的对象一起给出的概念。因此
$$
gR\mu\quad\Longleftrightarrow\quad \gamma(g)\le\eta(\mu).
\tag{17.2}
$$
若 $gR\mu$，则 $\eta(\mu)$ 的外延是一个含 $g$ 的闭集，包含 $\gamma(g)$ 的外延；反之，这个外延包含 $g$，所以比较关系迫使 $gR\mu$。

对任意概念 $(A,B)$，有
$$
(A,B)=\bigvee_{g\in A}\gamma(g)
      =\bigwedge_{\mu\in B}\eta(\mu).
\tag{17.3}
$$
第一式中，$A$ 闭且含 $g$，所以包含该对象概念的外延；这些外延的并又包含每个 $g\in A$，于是恰是 $A$。第二式中，属性概念外延的交是 $B^{\triangleleft}=A$。所以行标签的像并稠密，列标签的像交稠密，不要求任意两行或两列的标签映射是单射。

**定理 17.3（关系表表示定理）。** 设 $L$ 是完备格，$j:G\to L$ 的像并稠密，$m:M\to L$ 的像交稠密。定义 $gR\mu$ 当且仅当 $j(g)\le m(\mu)$。则 $L$ 与此背景的概念格同构，同构把 $j(g)$ 送到 $\gamma(g)$，把 $m(\mu)$ 送到 $\eta(\mu)$。

**证明。** 对 $t\in L$，置
$$
A_t=\{g:j(g)\le t\},\qquad B_t=\{\mu:t\le m(\mu)\}.
$$
由于 $t=\bigvee_{g\in A_t}j(g)$，条件 $\mu\in A_t^{\triangleright}$ 等价于 $t\le m(\mu)$，故 $A_t^{\triangleright}=B_t$。交稠密给 $t=\bigwedge_{\mu\in B_t}m(\mu)$，故 $B_t^{\triangleleft}=A_t$。映射 $t\mapsto(A_t,B_t)$ 保序；它反映序，因为 $t$ 是其外延中行标签值的并。若给定概念 $(A,B)$，令 $t=\bigvee_{g\in A}j(g)$，即得 $B_t=A^{\triangleright}=B$，从而 $A_t=B_t^{\triangleleft}=A$。故映射满射，是完备格同构。$A_{m(\mu)}=\{\mu\}^{\triangleleft}$ 直接给出属性概念；而 $B_{j(g)}=\{g\}^{\triangleright}$ 给出对象概念。其中特别允许用空并或空交得到极端元素。

这是概念格基本定理的表示方向；和 (17.3) 合看，它说明从表得到的完备格，恰能由原来的行与列稠密地表示。取 $G=M=L$ 并用 $\le$ 作为关系，任一完备格都可以这样表示；但通常能挑更短的行列标签。更多例子可参阅 [Bernhard Ganter、Rudolf Wille，*Formal Concept Analysis* 的概念格章节](https://link.springer.com/book/10.1007/978-3-642-59830-2)。

## 17.3　缩短一张表而不改变格

在有限格 $L$ 中，非最小元 $p$ 称为**并不可约元**，若 $p=x\vee y$ 迫使 $p=x$ 或 $p=y$；非最大元上的交不可约对偶定义。任何 $t$ 都是它下方并不可约元的并：最小元由空并得到；$t$ 非最小且不是并不可约时，可写为两个严格较小元素的并，反复分解必在有限格中终止。对偶地，每个元素也是其上方交不可约元的交。故定理 17.3 可以只用并不可约元为行、交不可约元为列，填入相应的比较，便恢复整个有限格。

还有一个直接的删行规则。记 $R_g=\{g\}^{\triangleright}$。若某行满足
$$
R_{g_0}=\bigcap_{g\in H}R_g,\qquad H\subseteq G\setminus\{g_0\},
$$
则删去 $g_0$ 不改变概念格的同构类型。理由是 (17.1) 给出 $\gamma(g_0)=\bigvee_{g\in H}\gamma(g)$。在原概念格中，保留行标签仍然并稠密：每次用到 $\gamma(g_0)$，可换成这几个行标签的并。属性标签未删，仍交稠密。用定理 17.3 和 (17.2)，保留行列构成的比较关系就是删行后的表，因而它仍表示原格。这个规则处理的是“通过若干其他行的交得到这行的属性”，比只查重复行多一步；也不能任意删掉不满足条件的行。

## 习题

[查看本章题解](SOLUTIONS.md#第十七章)

<div data-mb-exercise="ch17-ex01">

**练习 17.1。** 对例 17.2 的表，写出对象概念 $\gamma(a),\gamma(b),\gamma(c)$ 与属性概念 $\eta(u),\eta(v),\eta(w)$ 的外延。计算 $\gamma(a)\vee\gamma(b)$、$\gamma(a)\wedge\gamma(b)$ 和 $\gamma(b)\vee\gamma(c)$。

</div>

<div data-mb-exercise="ch17-ex02">

**练习 17.2。** 在例 17.2 的表上新增一行 $d$，其属性为 $\{v\}$。说明删去 $d$ 何以不改概念格。再从原三行表删掉 $c$，给出改变概念格的一个判据。

</div>

<div data-mb-exercise="ch17-ex03">

**练习 17.3。** 对四元链 $0<a<b<1$，只用并不可约元为行、交不可约元为列写出关系表。列出四个概念的外延，并说明哪一个对应 $0$，哪一个对应 $1$。

</div>

<div data-mb-exercise="ch17-ex04">

**练习 17.4。** 设 $\mathscr F$ 是集合 $X$ 上任意交封闭的子集族，包含空交 $X$。取对象为 $X$ 中的点，属性为 $\mathscr F$ 中的集合，关系为 $xRF$ 当且仅当 $x\in F$。写出外延的闭包公式，并证明概念格按外延与 $(\mathscr F,\subseteq)$ 同构。

</div>

<div data-mb-exercise="ch17-ex05">

**练习 17.5。** 给定偏序 $P$，取对象、属性各为一份 $P$，关系 $pRq$ 当且仅当 $p\le q$。证明此背景的概念格是 $\operatorname{DM}(P)$，并分别求 $\gamma(p)$ 与 $\eta(p)$。将关系表转置（对象和属性交换）后，说明概念格与原格的顺序关系。

</div>
