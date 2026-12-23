# 第十六章　怎样用一张运算表写出一个反模型

在三元 Heyting 链里，中间那个值若被迫成真，整张表便可能退化成二元表。我们要用一个公式区分「真的出现了三元链」与「只是假装按三元链计算」。办法是给每个元素取一个命题变量，用合取抄下整张运算表，再用唯一的最大非真值检验有没有发生退化。真正的见证往往出现在目标代数的一个商里，而不是原代数中。

## 16.1 在一个真值之下做计算

记 $\leftrightarrow$ 为双向蕴涵的合取；代数中写成 $x\Leftrightarrow y=(x\Rightarrow y)\wedge(y\Rightarrow x)$。它等于 $1$ 当且仅当 $x=y$。取 Heyting 代数 $H$ 与 $d\in H$，令 $H_{\le d}=\{x\in H:x\le d\}$，保留交、并和底元，顶元改成 $d$。

**命题 16.1（主截断是一个 Heyting 同态像）。** 在 $H_{\le d}$ 中，蕴涵是 $x\Rightarrow_d y=d\wedge(x\Rightarrow y)$。映射 $\pi_d(x)=d\wedge x$ 从 $H$ 满射到 $H_{\le d}$，并保持 Heyting 运算。

**证明。** 对 $z\le d$，$z\le d\wedge(x\Rightarrow y)$ 与 $z\wedge x\le y$ 等价，故前式正是截断区间的蕴涵。$\pi_d$ 固定该区间的每个元素，所以满射；保交、并和端点由结合律与分配律得到。对任意 $a,b\in H$ 和 $z\le d$，有
$$
z\wedge(d\wedge a)\le d\wedge b
\quad\Longleftrightarrow\quad z\wedge a\le b .
$$
此处 $z\wedge a$ 本就低于 $d$。因此 $\pi_d(a)\Rightarrow_d\pi_d(b)$ 和 $\pi_d(a\Rightarrow b)$ 在所有 $z\le d$ 上有相同的下界条件，它们相等。

于是要求「$d$ 变成真」可以由 $\pi_d$ 实现：$\pi_d(x)=d$ 当且仅当 $d\le x$。这就是由主滤子 $\uparrow d$ 给出的商的一种具体表示；即使 $H$ 无限，此处也不需要讲一般滤子商定理。

## 16.2 把有限代数的整个表写成公式

设 $A$ 是有限非平凡 Heyting 代数，并有最大非顶元 $\omega_A$，意指 $\omega_A<1$ 且每个 $a<1$ 都满足 $a\le\omega_A$。在有限格里，这等价于顶元恰有一个直接前驱。给每个 $a\in A$ 一个不同的新命题字母 $p_a$（包括 $p_0,p_1$）。写
$$
\begin{aligned}
\Delta_A={}&(p_0\leftrightarrow\bot)\wedge(p_1\leftrightarrow\top)\\
&{}\wedge\bigwedge_{\substack{a,b\in A\\ \star\in \{\wedge,\vee,\to\}}}
\bigl(p_{a\star_A b}\leftrightarrow(p_a\star p_b)\bigr),\\
\chi_A={}&\Delta_A\to p_{\omega_A}.
\end{aligned}
\tag{16.1}
$$
这里 $\top$ 是 $\bot\to\bot$ 的缩写，$\star_A$ 是 $A$ 的实际运算，右边 $\star$ 是公式联结词。$\Delta_A$ 只有有限多个合取项。一个赋值使 $\Delta_A$ 为顶，恰好说明 $a\mapsto p_a$ 的值定义了一个 Heyting 同态；单靠这些等式不能要求它是单射。

**引理 16.2（保住最大非顶元就没有压扁任何两项）。** 若 $h:A\to B$ 是 Heyting 同态且 $h(\omega_A)<1_B$，则 $h$ 单射。

**证明。** 如果 $a\ne b$ 而 $h(a)=h(b)$，则 $a\Leftrightarrow b<1_A$，所以 $a\Leftrightarrow b\le\omega_A$。同态保持蕴涵与合取，故 $h(a\Leftrightarrow b)=h(a)\Leftrightarrow h(b)=1_B$。由保序得 $h(\omega_A)=1_B$，矛盾。反过来，任一单射同态必把 $\omega_A$ 和 $1_A$ 保持为不同元素。于是抄表再保住一个非顶元素，已经能区分原表的全部元素。

## 16.3 Jankov 特征公式何时失败

写 $H\models\chi_A$ 表示每个赋值都给公式值 $1_H$。同态嵌入必须保持 Heyting 蕴涵以及有界格运算，不只是一个保序嵌入。

**定理 16.3（代数形式的 Jankov 判据）。** 对任意 Heyting 代数 $H$，下列条件等价：

1. $H\not\models\chi_A$；
2. 存在 $d\in H$，使 $A$ 嵌入 $H_{\le d}$；
3. $A$ 嵌入 $H$ 的某个 Heyting 同态像。

**证明。** 从 1 取反赋值 $\nu$，令 $d=\nu(\Delta_A)$。由蕴涵性质有 $d\not\le\nu(p_{\omega_A})$。在 $\pi_d:H\to H_{\le d}$ 中，$\pi_d(d)=d$ 是顶。故在商中每条抄表等式都为真，映射 $a\mapsto\pi_d(\nu(p_a))$ 是同态；$\omega_A$ 的像不是顶，因为若等于 $d$ 就会有刚才所排除的不等式。用引理 16.2 得到嵌入，故 1 推出 2。由命题 16.1，2 方中的截断本来就是同态像，故 2 推出 3。

从 3，设满同态 $q:H\to B$ 与嵌入 $j:A\to B$ 已给定。给每个 $p_a$ 选 $j(a)$ 的一个原像作为赋值，则商中 $q(\nu(\Delta_A))=1_B$，而 $q(\nu(p_{\omega_A}))=j(\omega_A)<1_B$。于是 $\nu(\Delta_A)\not\le\nu(p_{\omega_A})$，否则其像会有 $1_B\le j(\omega_A)$，矛盾。故 3 推出 1。

在 $A$ 本身，给 $p_a$ 赋值 $a$，前件为真而后件值为 $\omega_A$，所以 $\chi_A$ 失败。从这个显然的反模型到定理的广泛结论，关键是把某个不满的前件值 $d$ 通过商变成真，而不是误以为反赋值起初就满足整张运算表。历史来源见 [Yankov（Jankov）1963](https://www.mathnet.ru/eng/dan28461)。

## 习题

<div data-mb-exercise="ch16-ex01">

**练习 16.1。** 对任意 $a,b,d\in H$，证明 $\pi_d(a)=\pi_d(b)$ 当且仅当 $d\le a\Leftrightarrow b$。在四元链 $0<u<v<1$ 中取 $d=v$，写出各元素的像与 $\pi_v(1)\Rightarrow_v\pi_v(u)$。

</div>

<div data-mb-exercise="ch16-ex02">

**练习 16.2。** 在三元链 $A=\{0<m<1\}$ 到二元代数的映射中，固定 $0,1$。比较把 $m$ 送到 $0$ 或 $1$ 的两种方案，判断哪一种赋值会让 $\Delta_A$ 为真；它是否区分了 $m$ 与 $1$？

</div>

<div data-mb-exercise="ch16-ex03">

**练习 16.3。** 取四元布尔代数 $A=\{0,a,b,1\}$，其中 $a,b$ 为互补的两个原子。错误地把 $a$ 当作 $\omega_A$，仍写 $\Delta_A\to p_a$。构造该式在二元布尔代数中的反赋值，并说明定理 16.3 在哪里不再成立。

</div>

<div data-mb-exercise="ch16-ex04">

**练习 16.4。** 令 $A$ 是三元链。证明对任意 $H$，$H\models\chi_A$ 当且仅当它对所有 $x$ 满足 $x\vee\neg x=1$。若这些等式中有一条失败，试用 $x\vee\neg x$ 直接在 $H$ 内构造三元链。

</div>

<div data-mb-exercise="ch16-ex05">

**练习 16.5。** 若 $U$ 是偏序 $P$ 的一个向上闭子集，证明 $\operatorname{Up}(P)_{\le U}$ 与 $\operatorname{Up}(U)$ 自然同构，并说明原来的主截断 $\pi_U$ 在框架上对应什么。

</div>

[本章习题解答](SOLUTIONS.md#第十六章)
