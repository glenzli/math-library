# 第四十六章　添齐所有并以后，左乘和右乘还认得原来的次序吗

把一个元素换成它下面的所有元素，可以把难以直接求并的对象变成一族集合。可若这些元素还要相乘，两个集合的逐点乘积并不一定向下封闭。向下补一次能够解决集合的形状问题；更值得问的是，这种补法是否保持结合律、单位和两侧的乘法余量，又是否会把旧偏序已经有的并改掉。

## 46.1 两个下集相乘，再往下补齐一次

设 $(P,\le,\cdot,1_P)$ 为有序幺半群：乘法在左右两个变量各自单调，不要求交换。写 $\downarrow S=\{x\in P:\exists s\in S,\ x\le s\}$、$\downarrow a=\downarrow\{a\}$。所有下集组成的格 $\mathcal D(P)$ 以包含为序，并是并集，交是交集，最小下集是空集。定义
$$
 D*E=\downarrow\{de:d\in D,\ e\in E\},\qquad
 \mathbf 1=\downarrow 1_P.
 \tag{46.1}
$$
例如在加法幺半群 $\{0,2,3,4,\ldots\}$ 上取通常顺序，$D=E=\{0,2\}$ 是下集。逐点和只有 $0,2,4$，漏掉较小的 $3$；(46.1) 把它恰好补回。

**命题 46.1。** $\mathcal D(P)$ 为有单位的 quantale，即一个完备格，其结合乘法在左右两个变量各自保持任意并，且有乘法单位。主下集映射 $a\mapsto\downarrow a$ 是保序并反映序的幺半群嵌入。

**证明。** 对任意点集 $A,B$，若 $a'\le a\in A$ 且 $b'\le b\in B$，就有 $a'b'\le ab$。所以先向下补齐某个因子，再将乘积下闭，结果与只在最后补一次一样。连续将这条事实用到三因子上，$(D*E)*F$ 和 $D*(E*F)$ 分别是所有 $(de)f$ 和 $d(ef)$ 的下闭；由 $P$ 的结合律二者相同。因为 $d1_P=d$，而任意 $u\le1_P$ 都给 $du\le d$，右乘 $\mathbf 1$ 不改 $D$；左侧同理。

点乘按每次选取的两个因子取值，向下闭包也保持并集，故 (46.1) 对任意并左右分配，包括空并。最后 $\downarrow a\subseteq\downarrow b$ 当且仅当 $a\le b$；每个 $a'b'$ 若 $a'\le a,b'\le b$ 时不超过 $ab$，而 $ab$ 本身出现，遂有 $\downarrow a*\downarrow b=\downarrow(ab)$。因此主下集嵌入也保乘法和单位。$\square$

注意 $\mathbf 1$ 不一定是最大下集 $P$。例如在通常序的加法群 $(\mathbb Z,+)$ 中，单位对应 $\downarrow0$，最大下集是整个 $\mathbb Z$。

## 46.2 一侧放什么，由放的那一侧确定

下面的剩余不要求 $P$ 本身已经有除法。给定下集 $A,B$，定义
$$
 A\backslash B=\{x\in P:\forall a\in A,\ ax\in B\},\qquad
 B/A=\{x\in P:\forall a\in A,\ xa\in B\}.
 \tag{46.2}
$$
在左边的集合中固定候选 $x$，逐个令左乘因子 $a$ 取遍 $A$；在右边的集合中则让相同的 $a$ 放到 $x$ 右侧。这两集合由单调性皆向下封闭。对每个下集 $X$，由于 $B$ 自身向下封闭，
$$
 A*X\subseteq B\ \Longleftrightarrow\ X\subseteq A\backslash B,
 \qquad
 X*A\subseteq B\ \Longleftrightarrow\ X\subseteq B/A .
 \tag{46.3}
$$
例如第一个等价的两边都在断言：对所有 $a\in A$ 与所有 $x\in X$，$ax\in B$。左、右余量是各自满足乘积约束的最大下集。

若 $P$ 本来就有剩余，即 $ax\le b\Longleftrightarrow x\le a\backslash b$ 与 $xa\le b\Longleftrightarrow x\le b/a$，则下集中的两种剩余也保持在主下集上。第一个式子只须检查 $a$ 这个最大左乘因子，其余较小因子由单调性处理，故 $(\downarrow a)\backslash(\downarrow b)=\downarrow(a\backslash b)$；另一个方向检查最大右乘因子，同样保持。这个内外一致性不能靠把乘法交换来证明。

## 46.3 补并的自由性

**定理 46.2。** 若 $Q$ 是任一有单位 quantale，$f:P\to Q$ 保序、保单位及乘法，则有唯一保持任意并、单位和乘法的 $\overline f:\mathcal D(P)\to Q$ 延拓 $f$（经主下集嵌入），公式为
$$
 \overline f(D)=\bigvee_{d\in D} f(d).
 \tag{46.4}
$$

**证明。** 单调性与 $d\in\downarrow d$ 给 $\overline f(\downarrow d)=f(d)$。由于 $D=\bigcup_{d\in D}\downarrow d$，任何保并延拓必须由 (46.4) 给出。该式直接保并，且对单位取 $\overline f(\downarrow1_P)=f(1_P)$。对乘积，使用 $f$ 单调可从 $D*E$ 的并中只保留生成它的点积，这些点积本身都属于 $D*E$。所以
$$
 \overline f(D*E)
 =\bigvee_{d\in D,\ e\in E} f(de)
 =\bigvee_{d\in D,\ e\in E}f(d)f(e)
 =\overline f(D)\,\overline f(E).
 \tag{46.5}
$$
最后一步恰用 $Q$ 两侧均保任意并，空因子时也成立。$\square$

定理添加了所有并，却不要求主下集映射保持原来已经存在的并。例如在两坐标布尔格中，两个原子 $\downarrow(1,0)$ 与 $\downarrow(0,1)$ 的并集不含 $(1,1)$，但原来原子的并就是 $(1,1)$。下一章在另一个层面修补这一点：保留旧确界的同时，给下集乘法再加一层相容的闭包。

## 习题

<div data-mb-exercise="ch46-ex01">

**46.1** 在 $(\mathbb Z,+,\le)$ 的下集 quantale 中，以 $D_a=\downarrow a$、$\bot=\varnothing$、$\top=\mathbb Z$ 表示全部元素。求 $D_a*D_b$、$\top*D_b$、$\top*\bot$ 及 $D_a\backslash D_b$、$\top\backslash D_b$、$\bot\backslash D_b$，解释最后两个余量为何恰好相反。

</div>

<div data-mb-exercise="ch46-ex02">

**46.2** 令 $P$ 是二点集 $\{0,1\}$ 上的全部自映射，按复合相乘（右边先作用），序为等号。记 $c_0,c_1$ 为两个常值函数，令 $A=\{c_0\}$。计算 $A\backslash A$ 与 $A/A$，写清在右余量里逐个检查的是函数的哪个输入。

</div>

<div data-mb-exercise="ch46-ex03">

**46.3** 在 $P=\{0,1\}^2$ 上用逐坐标顺序和逐坐标最小值乘法。举出主下集嵌入不保二元并的一对元素，并证明它仍保任意已经存在的交，包括空交。

</div>

<div data-mb-exercise="ch46-ex04">

**46.4** 从 $(\mathbb Z,+,\le)$ 向 $\mathcal D(\mathbb Z)$ 取映射 $n\mapsto\downarrow(-n)$。它保幺半群结构吗？能否延拓成由下集格到自身的保并映射？解释单调性在定理 46.2 中为何不可省。

</div>

<div data-mb-exercise="ch46-ex05">

**46.5** 令 $P$ 是两字母自由幺半群（序为等号），取 $f(w)=\downarrow |w|$ 到 $(\mathbb N,+,\le)$ 的下集 quantale。求 (46.4) 在空语言、有界词长的非空语言、及词长无界语言上的值。这样的延拓一定是单射吗？

</div>

[查看本章题解](SOLUTIONS.md#第四十六章)
