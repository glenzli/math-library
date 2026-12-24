# 第四十四章　把公式的编号代回去，怎样得到真正的自指

第三十八章把有守卫的模态方程解成公式，本章改走算术编码的路。要得到一个谈自己证明编号的句子，不能光说“设句子是它自己说不出自己”；必须给出固定的编号、可核验的代换，以及在算术里怎样证明那句话确实指向自己。再用两份证明谁出现得更早的比较，就能把经典的不完备性论证的假设降到一致性，而无须先假定理论说的每句话都真。

## 44.1 数字、数码和句子是三种对象

设 $T$ 为包含 Peano 算术 $\mathrm{PA}$ 的可枚举一阶算术理论，$\bar n$ 表示标准自然数 $n$ 的数码项。给有限语法树和有限证明选一套有效的 Gödel 编号，使句法检查、指定自由变量的数码代换和否定编号都是原始递归。写 $\#A$ 表示句子 $A$ 在外部的编号；出现在算术公式里的 $\ulcorner A\urcorner$ 是数码 $\overline{\#A}$，不是把句子放进公式当一项。

本章用原始递归函数在 $\mathrm{PA}$ 中的通常可表示性作为算术化输入：对固定的标准输入，函数图公式在 $\mathrm{PA}$ 内等价于输出等于相应的数码；原始递归关系的真、假标准实例都有相应的证明与反证。不从本章重新证明一般可表示性定理。对可枚举的非逻辑公理，证明码附上各公理被枚举出的有限计算记录，以便检查一个给定证明码是原始递归的；不要求“是否某条非逻辑公理”本身可判定。公理中含 $\mathrm{PA}$ 可通过在证明检查器中直接容许其公理来保证。

记 $\operatorname{Prf}_T(p,x)$ 为这个证明检查关系的一种标准算术表示。固定 $x=\ulcorner A\urcorner$ 后，索引 $p$ 仍遍历所有候选证明码；若换句子，就必须换第二个槽。记 $\operatorname{Prov}_T(x)=\exists p\,\operatorname{Prf}_T(p,x)$，可令它为 $\Sigma_1$ 公式。真值的两个层次要分开：在标准 $\mathbb N$ 中，该式成立恰好有一份实际有限证明；在任意 $T$ 模型中，存在量词的见证可能不是任何一个标准数码所指的元素。

## 44.2 对角引理不需要无限拼接公式

**定理 44.1（对角引理）。** 给定只有自由数变量 $x$ 的算术公式 $F(x)$，存在句子 $G$ 使
$$
T\vdash G\leftrightarrow F(\ulcorner G\urcorner).
$$

**证明。** 定义外部函数 $d(n)$：若 $n$ 编的是以指定变量 $u$ 为唯一可能自由变量的公式，代入数码 $\bar n$ 并返回结果编号，否则输出一个固定默认值。代入可避开束缚冲突，因而 $d$ 原始递归。取它的图公式 $D(u,v)$，满足每个标准 $n$ 上有
$$
T\vdash D(\bar n,v)\leftrightarrow v=\overline{d(n)}.
$$
先改名确保各变量不冲突，令 $H(u)=\exists v\,(D(u,v)\land F(v))$。取外部编号 $h=\#H$，再令 $G=H(\bar h)$。由 $d$ 的定义，$d(h)=\#G$；用图公式在这个固定输入上的功能式，得
$$
T\vdash G\leftrightarrow
\exists v\,(v=\overline{d(h)}\land F(v))
\leftrightarrow F(\ulcorner G\urcorner).
$$
构造只代入一次已经给出的公式 $H$，不要求 $G$ 的字符串里真的嵌着一份自身全文。$\square$

取 $F(x)=\neg\operatorname{Prov}_T(x)$ 就得到 Gödel 句。若 $T$ 一致，$T$ 不证明 $G$：一旦有实际证明，可用其标准编码证明 $\operatorname{Prov}_T(\ulcorner G\urcorner)$，而 $G$ 又推出其否定。若还假设 $T$ 的 $\Sigma_1$ 定理在标准自然数中都真，则 $T$ 也不证明 $\neg G$：否则将证明 $\operatorname{Prov}_T(\ulcorner G\urcorner)$，但刚刚已排除了实际证明。这里第二向用了额外假设，不能把它悄悄收到“一致”二字里。

## 44.3 Rosser 句只比较有限的区间

**定理 44.2（Rosser 型第一不完备）。** 若 $T$ 一致，则存在句子 $R$，使 $T$ 既不证明 $R$，也不证明 $\neg R$。

**证明。** 对角引理应用到“每份对这个编号的证明，都有编号不大的反面证明”。其中否定编号可通过原始递归函数的图来表达。在固定点自身的标准编号上，图公式识别出 $\ulcorner\neg R\urcorner$，得到
$$
T\vdash R\leftrightarrow
\forall p\bigl(\operatorname{Prf}_T(p,\ulcorner R\urcorner)
\ \longrightarrow\
\exists q\le p\,\operatorname{Prf}_T(q,\ulcorner\neg R\urcorner)\bigr).
$$
假设 $T$ 有一份 $R$ 的实际证明，记其标准编号为 $n$。由一致性，没有 $\neg R$ 的实际证明。因此固定的有限区间 $0,\ldots,n$ 里每个 $q$ 都有一份标准实例反证，$\mathrm{PA}$ 把这些证明合为关于 $q\le\bar n$ 的有界全称式（它证明该变量只能等于这有限多个数码之一）。同时 $T$ 可验证证明码 $\bar n$。用 $R$ 及上式在 $p=\bar n$ 取实例，就既得该区间有反面证明，又得没有，矛盾。

若 $T$ 有一份 $\neg R$ 的实际证明，记标准编号为 $m$。一致性说明没有 $R$ 的实际证明，故可检查所有 $p<\bar m$ 并证明其中没有 $R$ 的证明码。而对任意 $p\ge\bar m$，同一份反证 $\bar m$ 就是要求的 $q$。两种情况覆盖所有 $p$；在 $T$ 内由上式右侧得 $R$，仍矛盾。$\square$

两向分别固定 $n$ 和 $m$ 后，只有范围一端是未知变量。从没有说理论应能同时验证所有编号都不是某句话的证明。历史来源可对照 [Gödel (1931)](https://doi.org/10.1007/BF01700692) 与 [Rosser (1936)](https://doi.org/10.2307/2269028)。

## 44.4 练习

<div data-mb-exercise="ch44-ex01">

**44.1** 对角引理的证明里，区分 $h$、$\bar h$、$d(h)$ 与 $\ulcorner G\urcorner$。说明为何不能把 $h$ 直接当成 $G$ 的编号，再把 $H(u)$ 和 $G$ 的关系写出来。

</div>

<div data-mb-exercise="ch44-ex02">

**44.2** 用 $\mathrm{PA}$ 证明 $p\le\bar 2$ 蕴涵 $p=\bar0\lor p=\bar1\lor p=\bar2$，并说明怎样把对这三个数码的 $P$ 反证合成 $\forall p\le\bar2\,\neg P(p)$。这是否证明了 $\forall p\,\neg P(p)$？

</div>

<div data-mb-exercise="ch44-ex03">

**44.3** 设 $G$ 是本章的 Gödel 句。若一致的 $T$ 证明 $\neg G$，写出一个它必须证明但在标准 $\mathbb N$ 中为假的 $\Sigma_1$ 句子。指出哪一边只靠一致性、哪一边另靠 $\Sigma_1$ 可靠性。

</div>

<div data-mb-exercise="ch44-ex04">

**44.4** Rosser 句若把 $q\le p$ 一律改成 $q<p$，本章的两向论证还能成立吗？若第二向使用了边界等号，补上对应的有限区间检查，并说明索引上界如何改变。

</div>

<div data-mb-exercise="ch44-ex05">

**44.5** 假设一致理论 $T$ 有单个算术谓词 $\operatorname{Tr}(x)$，对每个算术句子 $A$ 都能证明 $A\leftrightarrow\operatorname{Tr}(\ulcorner A\urcorner)$。用对角引理导出矛盾。注意这个假设包括谓词仍属于同一种算术语言。

</div>
