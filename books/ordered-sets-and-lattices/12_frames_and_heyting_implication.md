# 第十二章　框架与 Heyting 蕴含

在实直线上，$U=(0,2)$ 和 $V=(1,3)$ 是开集。要找一个尽量大的**开集** $W$，使得 $W$ 中凡是落在 $U$ 里的点都在 $V$ 中，就不能直接把所有合格点收起来：逐点得到的是 $\mathbb R\setminus(0,1]$，它包含边界点 $0$，却不含 $0$ 的任何整个邻域。真正的答案还要去掉 $0$。在开集格里，“如果在 $U$ 就在 $V$”是一种带约束的取最大问题，不是直接取补集再求并。

[第四章](04_galois_connections_and_closures.md)已用伴随把一个比较移到另一边。本章把同一方法用在固定的交运算上：对哪些完备格，给定 $a,b$ 总能找出使 $x\wedge a\le b$ 成立的最大 $x$？答案恰好由一条无限分配律控制。最后考虑每一个参与相交的项本身都是任意并的情形，看看哪种逐项选择能够给出整个交。

## 12.1　让取交具有右伴随

**定义 12.1（框架）。** 若完备格 $L$ 对每个 $a\in L$ 和每族 $(b_\lambda)_{\lambda\in I}$ 满足
$$
a\wedge\bigvee_{\lambda\in I}b_\lambda
=\bigvee_{\lambda\in I}(a\wedge b_\lambda),
\tag{12.1}
$$
就称 $L$ 为**框架**（frame）。空族在内，其上确界是底元 $0$；顶元记作 $1$。一项固定的交要与任意多项的并交换，但定义没有要求任意多项的交与任意多项的并都能交换。

**命题 12.2（相对伪补与分配律）。** 设 $L$ 是完备格。它是框架，当且仅当对任意 $a,b\in L$ 存在 $a\Rightarrow b\in L$，满足对每个 $x\in L$，
$$
x\wedge a\le b\quad\Longleftrightarrow\quad x\le a\Rightarrow b .
\tag{12.2}
$$
此元素是唯一的，称为 **Heyting 蕴含**，也称 $a$ 关于 $b$ 的相对伪补。它是所有使左边成立的元素的最大者。相应的带蕴含的完备格也叫完备 Heyting 代数。

**证明。** 若有 (12.1)，取
$$
a\Rightarrow b=\bigvee\{x\in L:x\wedge a\le b\}.
$$
右侧不是任取一个较大的上界；它本身合格。确实，把 $a$ 与这个并相交后，(12.1) 让我们分别与每个合格元相交再取并，每项都不超过 $b$，故整个结果也不超过 $b$。因此，$x$ 合格就不超过 $a\Rightarrow b$；反之，不超过这个合格最大元的 $x$ 也合格。

若存在 (12.2)，固定 $a$ 及一族 $b_\lambda$。任取 $t\in L$，有
$$
\begin{aligned}
a\wedge\bigvee_\lambda b_\lambda\le t
&\iff\bigvee_\lambda b_\lambda\le a\Rightarrow t\\
&\iff(\forall\lambda)\ b_\lambda\le a\Rightarrow t\\
&\iff(\forall\lambda)\ a\wedge b_\lambda\le t\\
&\iff\bigvee_\lambda(a\wedge b_\lambda)\le t .
\end{aligned}
$$
分别把两边的元素代入 $t$，得它们互相不超过，故相等。唯一性来自合格集只可能有一个最大元。式 (12.2) 就是 $(-\wedge a)\dashv(a\Rightarrow-)$。

有限分配格一定是框架，因为每族只有有限多个不同值，(12.1) 可由有限分配律逐项推出。单有**完备性加二元分配律**却不够。例如实直线的闭集按包含构成完备格：交取集合交，并取集合并的闭包。有限并已闭，所以它满足二元分配律。可是取 $A=\{0\}$、$B_n=\{1/n\}$（$n\ge1$），则 $A\wedge\bigvee_n B_n=\{0\}$，而每个 $A\wedge B_n=\varnothing$，故 (12.1) 失败。对这格里的 $a=A,b=\varnothing$，各 $B_n$ 都合格，但任何盖住所有 $B_n$ 的闭集都含 $0$，所以没有一个合格的最大元。

## 12.2　用任意测试元推导蕴含恒等式

可以不枚举 $a\Rightarrow b$ 的候选元，把整个等式放在 (12.2) 中检验。下面的等式在任意框架中成立，任意族包括空族：
$$
\begin{aligned}
a\Rightarrow\bigwedge_{\lambda\in I} b_\lambda
&=\bigwedge_{\lambda\in I}(a\Rightarrow b_\lambda),\\
\left(\bigvee_{\lambda\in I} a_\lambda\right)\Rightarrow b
&=\bigwedge_{\lambda\in I}(a_\lambda\Rightarrow b),\\
(a\wedge b)\Rightarrow c&=a\Rightarrow(b\Rightarrow c).
\end{aligned}
\tag{12.3}
$$
**证明。** 对第一式，$x$ 不超过左边恰在 $x\wedge a\le b_\lambda$ 对每个 $\lambda$ 成立时；分别用 (12.2) 就是 $x$ 不超过右边。第二式用 (12.1) 将 $x\wedge\bigvee_\lambda a_\lambda$ 写成各 $x\wedge a_\lambda$ 的并，这个并不超过 $b$ 恰好等价于每项都不超过 $b$；再用 (12.2) 即得。第三式中，$x\wedge a\wedge b\le c$ 先转成 $x\wedge a\le b\Rightarrow c$，再转成 $x\le a\Rightarrow(b\Rightarrow c)$。每次都是两边有完全相同的下界，因此给出元素相等。

例如 $a\Rightarrow b=1$ 当且仅当 $a\le b$，这是在 (12.2) 用 $x=1$。固定 $a$ 时它随 $b$ 增大，因合格集变大；固定 $b$ 时它随 $a$ 增大而减小，因合格集变小。式 (12.3) 没有说 $a\Rightarrow-$ 保持并；右伴随在这里自动保持的是**交**。练习 12.4 会用三个点验证这个差别。

## 12.3　下闭集与开集的公式

**例题 12.3（沿序向下检查）。** 在[第六章](06_distributive_lattices_and_finite_downsets.md)的下闭集格 $\mathcal D(P)$ 上，任意并和交仍是下闭集，由相应的集合运算给出；所以集合中交并的分配律说明它是框架。对 $U,V\in\mathcal D(P)$，
$$
U\Rightarrow V=\{p\in P:\downarrow p\cap U\subseteq V\}.
\tag{12.4}
$$
右侧是下闭集，因为从 $p$ 换到一个更小的点，只会减少需要检查的元素。若下闭集 $W$ 满足 $W\cap U\subseteq V$，则每个 $p\in W$ 的 $\downarrow p\subseteq W$，所以 $W$ 包含于右侧。反过来，右侧中的点若在 $U$，由于 $p\in\downarrow p$，它自己就在 $V$，所以右侧确实合格。这就证明了最大性。公式在空偏序集上也成立；此时整个格只有一个元素。

若 $P$ 是反链，则 $\downarrow p=\{p\}$，于是公式退化成 $(P\setminus U)\cup V$。若 $P$ 有可比点，不能只检查 $p$ 自身。比如 $p<q$ 是两点链，$U=\{p\}$、$V=\varnothing$；虽然 $q$ 自身不在 $U$，但是选入 $q$ 必须同时选入 $p$，所以 $q$ 不在 $U\Rightarrow V$ 中，所得蕴含是空集。

**例题 12.4（不是每个合格点都有合格邻域）。** 对拓扑空间 $X$，开集格 $\Omega(X)$ 的任意并是集合并；任意交在格中指集合交的内部；有限交已经开，故不需再取内部。它是框架，因为有限交对集合并分配。若 $U,V$ 都开，开集 $W$ 满足 $W\cap U\subseteq V$ 当且仅当 $W\subseteq (X\setminus U)\cup V$，故
$$
U\Rightarrow V
=\operatorname{int}\bigl((X\setminus U)\cup V\bigr)
=X\setminus\overline{U\setminus V}.
\tag{12.5}
$$
第二个等号来自“补集的内部等于闭包的补集”：一个点不在 $U\setminus V$ 的闭包里，恰有邻域完全避开它。以开头两区间为例，$\overline{(0,2)\setminus(1,3)}=[0,1]$，所以结果是 $(-\infty,0)\cup(1,+\infty)$。与 (12.4) 对照，一个情形查向下的所有点，另一个情形查是否能找一个完全合格的开邻域。

## 12.4　伪补何时成为真正的补

给定框架 $L$，记 $\neg a=a\Rightarrow0$，称为 $a$ 的**伪补**。它是与 $a$ 相交为零的最大元素，因此 $a\wedge\neg a=0$；把同一条关系用于 $\neg a$，或直接用 (12.2)，得到 $a\le\neg\neg a$。但 $a\vee\neg a$ 未必是顶元。

**命题 12.5（框架中的经典判据）。** 对框架 $L$，以下条件等价：
1. $L$ 是 Boolean 代数，即有界分配格中每个元素都有补元。
2. 对每个 $a\in L$，$a\vee\neg a=1$。
3. 对每个 $a\in L$，$\neg\neg a=a$。

**证明。** 若 $a'$ 是 $a$ 的补元，而 $x\wedge a=0$，有限分配律给出 $x=x\wedge(a\vee a')=x\wedge a'\le a'$。另一方面 $a'$ 本身与 $a$ 相交为零，所以 $a'=\neg a$，因而第一条推出第二条。第二条也直接给出补元 $\neg a$，因为它与 $a$ 的交是零，于是推出第一条。

再假设第二条，计算
$$
\neg\neg a
=\neg\neg a\wedge(a\vee\neg a)
=(\neg\neg a\wedge a)\vee(\neg\neg a\wedge\neg a)
=a .
$$
最后一步用到 $a\le\neg\neg a$ 以及伪补与被补元素的交为零。若第三条成立，由 (12.3) 和伪补定义，
$$
\neg(a\vee\neg a)=\neg a\wedge\neg\neg a=0,
$$
所以 $\neg\neg(a\vee\neg a)=\neg0=1$，再用第三条得到 $a\vee\neg a=1$。

实直线上的开集 $(0,+\infty)$ 的伪补是 $(-\infty,0)$，两者并集漏掉 $0$。事实上 $(0,+\infty)$ 本身是双重伪补的不动点，这说明命题 12.5 比较的是**对每个元素**成立的条件，不能用一个元素的 $\neg\neg a=a$ 去断言它和伪补在原框架里并到 $1$。对稠密开集 $\mathbb R\setminus\{0\}$，伪补为空，双重伪补则是整个实直线。下一章会重新规定一个框架里的并，使得这些不动点组成的格真正变成 Boolean 代数。

## 12.5　把任意多行的并同时展开

在下闭集格里，设有任意多行，每一行列出若干下闭集。一个点属于各行并集的交，当且仅当每一行都可选出一个含该点的集合。这些选中集合的交共同贡献原来的点。要把这套计算搬到任意完备格，需要允许同时从所有行选择。以下使用通常的选择公理。

**定义 12.6（完全分配律）。** 完备格 $L$ 称为**完全分配格**，若任意以集合 $I$ 为行指标的子集族 $(S_i)_{i\in I}$ 满足
$$
\bigwedge_{i\in I}\bigvee S_i
=
\bigvee_{f\in\prod_{i\in I}S_i}\ \bigwedge_{i\in I} f(i).
\tag{12.6}
$$
乘积表示所有逐行选择函数。若某行为空，两边都是底元。若没有任何一行，则有唯一的空选择，且两边都是顶元。一般总有右边不超过左边，因为每个 $\bigwedge_{i\in I}f(i)$ 都不超过各行的并。取两行且第一行只有一个元素，(12.6) 就给出框架律 (12.1)。

要证明另一个方向的比较，可以先找一些足够小的元素。对 $a,b\in L$，记 $a\triangleleft b$，若任意 $S\subseteq L$ 只要 $b\le\bigvee S$，就有一个 $s\in S$ 满足 $a\le s$。称 $a$ **完全低于** $b$（totally below）。取 $S=\{b\}$ 得 $a\le b$；取空集可知，没有元素完全低于底元。这个关系检查任意覆盖 $b$ 的并，覆盖中的成员可以互不可比。

**定理 12.7（Raney 判据）。** 完备格 $L$ 完全分配，当且仅当每个 $b\in L$ 都满足
$$
b=\bigvee\{a\in L:a\triangleleft b\}.
\tag{12.7}
$$

**证明。** 假设 (12.6)。把所有满足 $b\le\bigvee S$ 的集合 $S\subseteq L$ 都看成一行。每一行的并都在 $b$ 之上，且其中有一行 $\{b\}$，所以各行并的交恰是 $b$。完全分配律把它写成各个 $\bigwedge_S f(S)$ 的并。每个这样的交都完全低于 $b$，因为对任一覆盖 $b$ 的 $S$，交不超过选中的 $f(S)\in S$。于是 (12.7) 右边至少为 $b$。反方向的比较来自 $a\triangleleft b$ 蕴含 $a\le b$。

反过来，设 (12.7) 成立。对 (12.6) 左边的值 $b$，任取 $a\triangleleft b$。因为对每行都有 $b\le\bigvee S_i$，该行存在某个 $s\in S_i$ 满足 $a\le s$。用选择公理同时作出这些选择，就有 $a\le\bigwedge_i f(i)$。因此每个完全低于 $b$ 的元素都不超过 (12.6) 右边，取并即得 $b$ 也不超过右边。若 $b=0$，同一句比较由空并给出。

这一逼近关系也叫 completely below，见 [Huth、Jung 与 Keimel，《Linear Types and Approximation》§5，定理 5.1](https://achimjungbham.github.io/pub/papers/Huth-Jung-Keimel-2000-Linear-types-and-approximation.pdf#page=10)。

**例题 12.8（两种开集计算走到哪里）。** 在 $\mathcal D(P)$ 中，$A\triangleleft B$ 当且仅当有 $p\in B$ 使 $A\subseteq\downarrow p$。对必要性，把 $B$ 写成其所有主下集的并。对充分性，若一族下闭集的并盖住 $B$，其中有一个下闭集含 $p$，也就含整个 $\downarrow p$。因此每个 $B$ 都是完全低于自己的主下集的并，(12.7) 给出完全分配性，空下集由空并给出。

在实直线的开集格中，任取非空开集 $A\subseteq B$，从 $A$ 取两个不同的点 $p,q$。两个开集 $B\setminus\{p\}$、$B\setminus\{q\}$ 的并恰是 $B$，但任何一个都无法包含 $A$。若 $A$ 本身不含于 $B$，单行 $\{B\}$ 即可排除 $A\triangleleft B$。于是对任何非空开集 $B$，完全低于它的只有空开集，(12.7) 失败。例题 12.4 已证明这仍是一个框架。

**推论 12.9（从下闭集保交地取并）。** 对任意完备格 $L$，映射 $\pi:\mathcal D(L)\to L$，$D\mapsto\bigvee D$，满射且保持任意并。它还保持任意交，当且仅当 $L$ 完全分配。

**证明。** 每个 $b$ 都是 $\downarrow b$ 的并，故满射。并的保持来自源格的并就是集合并。若 $L$ 完全分配，设 $b=\bigwedge_i\pi(D_i)$。任取 $a\triangleleft b$，由 $b\le\bigvee D_i$ 可找到一个 $d\in D_i$ 盖住 $a$，下闭性给出 $a\in D_i$。这对每个 $i$ 均成立，所以 $a\in\bigcap_i D_i$。用 (12.7) 得 $b\le\pi(\bigcap_i D_i)$，而单调性给出反向不等式。若没有任何一个 $D_i$，则 $\pi(L)=1$，与空交相符。

反过来，$\mathcal D(L)$ 由例题 12.8 已知完全分配。若 $\pi$ 保持任意并和交，则可对 $L$ 中 (12.6) 的每行，用 $\downarrow s$ 替换其中的每个 $s\in S_i$。在 $\mathcal D(L)$ 中用完全分配律，再应用 $\pi$。每个 $\pi(\downarrow s)=s$，每个逐行选择也一一对应，故得到 $L$ 中的 (12.6)。

## 习题

[查看本章题解](SOLUTIONS.md#第十二章)

<div data-mb-exercise="ch12-ex01">

**练习 12.1（下闭性改变最大选择）。** 取四点偏序 $P=\{o,p,q,t\}$，满足 $o<p<t$、$o<q<t$，$p,q$ 不可比。令 $U=\downarrow p$、$V=\downarrow q$。求 $U\Rightarrow V$、$V\Rightarrow U$、$\neg U$、$\neg\neg U$ 及 $U\vee V$，指出哪一步与逐点的集合补集不同。

</div>

<div data-mb-exercise="ch12-ex02">

**练习 12.2（有候选项却没有最大候选项）。** 五元菱形格 $M_3=\{0,a,b,c,1\}$ 的三个中间元两两不可比。判断 $a\Rightarrow0$ 是否存在，并用同一组选项直接展示 (12.1) 失败。再证明在任意完备链中，$a\Rightarrow b$ 在 $a\le b$ 时为 $1$，在 $a>b$ 时为 $b$。

</div>

<div data-mb-exercise="ch12-ex03">

**练习 12.3（补集、闭包与无穷交）。** 在 $\Omega(\mathbb R)$ 计算 $(0,2)\Rightarrow(1,3)$、$\neg(0,2)$ 和 $\neg\neg\bigl((0,1)\cup(1,2)\bigr)$。再求开集族 $(-1/n,1/n)$（$n\ge1$）在开集格中的下确界，并与它们的集合交比较。

</div>

<div data-mb-exercise="ch12-ex04">

**练习 12.4（蕴含可接续，却未必分配到并）。** 在框架中证明 $(a\Rightarrow b)\wedge(b\Rightarrow c)\le a\Rightarrow c$，并在两元格中给出严格不等的例子。另取三点偏序 $p,q<t$、$p,q$ 不可比，令 $A=\{p,q\}$、$U=\{p\}$、$V=\{q\}$，用下闭集算出 $A\Rightarrow(U\vee V)$ 和 $(A\Rightarrow U)\vee(A\Rightarrow V)$。

</div>

<div data-mb-exercise="ch12-ex05">

**练习 12.5（连续映射拉回开集，能否拉回蕴含）。** 称 $h:L\to M$ 为框架同态，若它保持任意并（含空并）和有限交（含空交）。证明 $h(a\Rightarrow b)\le h(a)\Rightarrow h(b)$。对连续映射 $f:X\to Y$ 的开集逆像，给出一个严格不等的例子；再证明若 $f$ 还把每个开集映为开集，则逆像保持蕴含。

</div>

<div data-mb-exercise="ch12-ex06">

**练习 12.6（实区间里的完全低于）。** 在通常序的 $[0,1]$ 中，精确求出 $a\triangleleft b$ 的条件，再证明它是完全分配格。比较有限链上非底元素 $b$ 是否满足 $b\triangleleft b$。

</div>

<div data-mb-exercise="ch12-ex07">

**练习 12.7（用开区间行直接破坏展开）。** 在实直线的开集格中，对每个 $n\ge1$ 取一行 $S_n=\{((k-1)2^{-n},(k+1)2^{-n}):k\in\mathbb Z\}$。计算 (12.6) 的两边。说明各行的并在什么地方已经用到，以及右边为什么要检查任意交在格中的含义。

</div>

<div data-mb-exercise="ch12-ex08">

**练习 12.8（完备 Boolean 代数原子化）。** 称非零且下方只有自身与零的元素为原子。证明在完备 Boolean 代数中，非零的 $a$ 满足 $a\triangleleft b$ 当且仅当 $a$ 是一个不超过 $b$ 的原子。推出完全分配性当且仅当每个非零元之下都有原子。由第十三章的正则开集例子给出一个完备 Boolean 代数反例。

</div>
