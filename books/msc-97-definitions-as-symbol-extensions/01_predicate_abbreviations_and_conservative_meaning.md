# 第一章　给旧性质一个新名字时，旧命题会不会改变

三张卡片之间画着有向箭头。如果我们给「至少有一条箭头从这张卡片出发」这个性质起个短名字 P，三张卡片和原有箭头并没有因此增加或减少。它只是让接下来讨论性质时少写几句话。然而若我们又说每张卡片必须都有性质 P，就可能排除原先完全许可的箭头图。这就是课堂上一个重要的语言区别：定义一个新词，与在定义之后主张这个词对所有对象都成立，属于不同的数学行为。

## 把「起名字」写成模型上的操作

以 $\mathcal L$ 表示旧语言，含一些固定元数的关系符号、函数符号和常量符号。旧结构 $\mathcal M$ 给出非空对象集 $D$，为每个关系符号提供相应的元组集合，为每个函数符号提供相应元数的全函数，为每个常量提供对象。等号解释为该集合中对象相等。用 $\mathcal M\models\sigma$ 表示旧句子 $\sigma$ 在此结构中为真。

例如 $\mathcal L$ 只含二元关系符号 $R$，$R(x,y)$ 可以在课堂的有限实例中表示有一条从 $x$ 到 $y$ 的有向箭头。我们现在希望引入一个原来不存在的一元谓词 $P$，规定
$$
\forall x\,\big(P(x)\leftrightarrow \exists y\,R(x,y)\big).
$$
新语言中保留所有旧符号及其解释，仅增加 $P$ 的解释。这种在同一对象集上保留旧符号解释并增加新解释的结构，称为原结构的扩张。

## 定义为什么既能实现又没有歧义

**定理 1.1（新谓词的显式定义）。** 设 $P$ 为新加入的 $r$ 元谓词符号，$r\ge1$；$\varphi(x_1,\ldots,x_r)$ 是旧语言公式，其全部自由变元都包含在所列的互异变元中（不含 $P$）。记下定义
$$
D_P:\quad \forall x_1\cdots\forall x_r
  \big(P(x_1,\ldots,x_r)\leftrightarrow\varphi(x_1,\ldots,x_r)\big).
$$
则每个旧结构 $\mathcal M$ 恰有一个满足 $D_P$ 的扩张。在这个扩张中，每个旧句子的真值与原结构相同。

**证明。** 对给定对象组 $\bar a=(a_1,\ldots,a_r)$，公式 $\varphi$ 在令各 $x_i$ 取 $a_i$ 时的真值已经由旧结构决定。它不受别的变元取值影响：对原子式是因为只需读取其中出现的项，经过否定与连接词时性质逐步保留，遇到量词时相应变元遍历整个对象集，原来的该变元取值不再起作用。这个归纳论证给出自由变元的性质，故可定义
$$
P'=\{\bar a\in D^r:\varphi(\bar a)\text{ 在 }\mathcal M\text{ 中为真}\}.
$$
把 $P$ 解释为 $P'$，所得扩张对每个 $\bar a$ 都满足定义，故存在。任何满足定义的扩张都必须逐元组给出完全相同的真值，故其 $P$ 的解释只能是 $P'$。对旧句子没有增加或更改其中任何符号的解释，也没有改变所有量词遍历的对象集。按原子式、连接词与量词的递归真值定义，旧句子的真值相同。$\square$

令 $T$ 为旧语言中的一组句子，$T\models\sigma$ 表示所有满足 $T$ 的旧结构也都满足旧句子 $\sigma$。这称为语义后承关系。

**推论 1.2（纯显式定义对旧句子保守）。** 在上述假设下，对于每个旧句子 $\sigma$，
$$
T\cup\{D_P\}\models\sigma\quad\Longleftrightarrow\quad T\models\sigma.
$$

**证明。** 若 $T\models\sigma$，每个满足新理论的扩张，其旧部分满足 $T$，因而满足 $\sigma$，新结构上的真值也相同。若 $T\not\models\sigma$，存在一个满足 $T$ 却不满足 $\sigma$ 的旧结构；由定理 1.1，它能够扩张成满足新定义的结构，而且旧句子 $\sigma$ 在扩张中仍为假。因此新理论也不能语义推出 $\sigma$。$\square$

这条结论只允许把新名字定义为旧语言已表达的性质，并没有额外要求该性质一定成立。若定义之后另加 $\forall x\,P(x)$ ，那就要求原来每个对象都满足 $\varphi(x)$；这可能是一个真正新增的条件。课堂读写定义时，可以让大家先选一张有孤立卡片的箭头图，核对定义本身是否能够满足，再检查新添的全称句是否仍然成立。两次检查使用的对象一样，但检查的是不同的话。

## 习题

<div data-mb-exercise="definition-language-finite-arrow-names">

**1.1** 取 $D=\{1,2,3\}$，$R=\{(1,2),(2,3)\}$。分别定义 $P(x)\leftrightarrow\exists y\,R(x,y)$ 和 $Q(x)\leftrightarrow\exists y\,R(y,x)$（均对全部对象成立）。求 $P,Q$ 的解释，并判断 $\exists x(P(x)\land Q(x))$ 与 $\forall x(P(x)\leftrightarrow Q(x))$ 的真值。

</div>

<div data-mb-exercise="definition-language-definition-vs-loop-axiom">

**1.2** 定义 $P(x)\leftrightarrow R(x,x)$ 后，有人又写下 $\exists x\,P(x)$。举一个箭头图，证明定义本身不限制旧图，但是这个附加句子可能限制旧图。

</div>

<div data-mb-exercise="definition-language-sequential-abbreviations">

**1.3** 先定义新词 $P(x)\leftrightarrow\exists y\,R(x,y)$，再定义新词 $Q(x)\leftrightarrow\neg P(x)$。证明这两个依次加入的定义对原来只含 $R$ 的语言仍是语义保守的，并写出 $Q$ 的纯旧语言表达。

</div>

<div data-mb-exercise="definition-language-circular-label">

**1.4** 固定具有 $n\ge1$ 个对象的旧结构，比较两条分别作为新增要求的句子：$\forall x(P(x)\leftrightarrow P(x))$ 与 $\forall x(P(x)\leftrightarrow\neg P(x))$。每一条分别允许几个 $P$ 的解释？说明为什么它们不是定理 1.1 所说的显式定义。

</div>

<div data-mb-exercise="definition-language-unlisted-free-parameter">

**1.5** 在 $D=\{0,1\}$ 上，有人想把一元谓词 $P(x)$ 定义成 $x=y$，却没有说明 $y$。若硬写成 $\forall x\forall y(P(x)\leftrightarrow x=y)$，证明无解。提出两种不同的合法修复，明确写出定义式。

</div>
