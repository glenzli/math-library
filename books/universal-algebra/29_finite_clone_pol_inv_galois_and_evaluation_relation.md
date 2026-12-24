# 第二十九章　有限集合的 Pol–Inv Galois 对应与评价表分离

前两章通过 Boolean 代数代数正规形和几类封闭性质讨论运算的生成能力。一般有限集合上的运算族也可用“保持某些关系”的语言研究。一个关系可以规定哪些元组被允许，一个运算则必须将许多允许元组逐坐标组合成另一个允许元组。这种描述不需要预先知道运算的某个公式。反过来，如果一个运算不属于某个已经对复合封闭的克隆，能否找出一个有限关系明确区分二者？本章直接用有限评价表构造这样的分离证据。

## 29.1 逐坐标保持关系

固定非空有限集合 $A$。本章所有运算的元数都是正整数，关系的元数同样为正整数；关系本身允许为空。对 $n$ 元运算 $f:A^n\to A$ 和 $m$ 元关系 $R\subseteq A^m$，称 $f$ 保持 $R$，若任意 $n$ 个关系元组

$$
r^{(1)},\ldots,r^{(n)}\in R
$$

逐坐标应用 $f$ 后仍位于 $R$：

$$
\big(f(r^{(1)}_1,\ldots,r^{(n)}_1),\ldots,
f(r^{(1)}_m,\ldots,r^{(n)}_m)\big)\in R.
$$

这里 $n$ 是运算输入个数，$m$ 是关系元组的坐标数。允许 $n$ 个输入关系元组重复。这个条件在 $R=\varnothing$ 时自动成立，因为 $n\ge1$，不存在可供测试的输入元组组。

给定关系族 $\mathcal R$，记

$$
\operatorname{Pol}(\mathcal R)=
\{f:f\text{ 保持 }\mathcal R\text{ 中每个关系}\}.
$$

给定运算族 $\mathcal F$，记

$$
\operatorname{Inv}(\mathcal F)=
\{R:\mathcal F\text{ 中每个运算都保持 }R\}.
$$

这些分别称为关系族的多态运算（polymorphisms）和运算族的不变关系。保持关系的要求必须适用于所有输入元组；单个成功例子只能证明这个例子被保持，不能替代全称条件。

## 29.2 为什么 Pol 族对复合封闭

一个运算克隆 $\mathcal C$ 是所有正元数运算中的一个子族，包含任意正元数 $n$ 的全部投影 $\pi_i^n:A^n\to A$，并且在复合下封闭：若 $f$ 为 $m$ 元、$g_1,\ldots,g_m$ 都为 $n$ 元且属于 $\mathcal C$，则新 $n$ 元运算

$$
h(x_1,\ldots,x_n)
=f(g_1(x_1,\ldots,x_n),\ldots,g_m(x_1,\ldots,x_n))
$$

仍属于 $\mathcal C$。

**命题 29.1（保持关系的闭包性质）。** 对任意关系族 $\mathcal R$，$\operatorname{Pol}(\mathcal R)$ 都是克隆。若 $\mathcal F$ 为任意运算族，$\langle\mathcal F\rangle$ 表示包含它的最小克隆，则

$$
\operatorname{Inv}(\langle\mathcal F\rangle)=\operatorname{Inv}(\mathcal F).
$$

**证明。** 投影逐坐标选回原来的某个关系元组，所以保持任意关系。若一个关系为 $f$ 及全部 $g_j$ 所保持，对 $n$ 个关系元组先分别逐坐标应用 $g_j$，得到 $m$ 个仍在关系中的元组，再逐坐标应用 $f$，仍在关系中。这正是复合运算 $h$ 的测试，故保持性在复合下封闭。

最小克隆包含原运算族，因此它的不变关系也被原运算族保持。反向地，若关系 $R$ 被 $\mathcal F$ 保持，那么克隆 $\operatorname{Pol}(\{R\})$ 包含 $\mathcal F$，所以包含其生成克隆 $\langle\mathcal F\rangle$，因而 $R$ 亦为生成克隆的不变关系。$\square$

由定义直接得到一个反向的 Galois 对应，对任意运算族与关系族，

$$
\mathcal F\subseteq\operatorname{Pol}(\mathcal R)
\quad\Longleftrightarrow\quad
\mathcal R\subseteq\operatorname{Inv}(\mathcal F).
$$

添加运算会减少共同的不变关系，添加关系也会减少共同的保持运算。特别地，$\mathcal F\subseteq\operatorname{Pol}\operatorname{Inv}(\mathcal F)$；要确认右侧恰为生成克隆，需要真正的反向论证，而不能仅靠 Galois 对应的单侧包含。

## 29.3 用评价表分离一个不属于克隆的运算

设 $\mathcal C$ 为 $A$ 上一个克隆，固定 $n\ge1$。由于 $A$ 有限，输入集合 $A^n$ 也有限，按任意次序列为

$$
a^{(1)},\ldots,a^{(M)},\qquad M=|A|^n.
$$

对 $n$ 元运算 $g$，定义它在所有输入上的评价向量

$$
\operatorname{ev}_n(g)=\big(g(a^{(1)}),\ldots,g(a^{(M)})\big)\in A^M.
$$

评价向量唯一决定运算本身。现在构造一个 $M$ 元关系

$$
R_{\mathcal C,n}=\{\operatorname{ev}_n(g):g\in\mathcal C,\ g\text{ 为 }n\text{ 元运算}\}.
$$

这里输入的元数 $n$ 被用于挑选评价行，而关系元数 $M$ 是全部输入数，可能远大于 $n$。虽然原克隆包含所有正元数的运算，这个关系只记录它的固定 $n$ 元部分。

**定理 29.2（有限评价表分离）。** 若 $f:A^n\to A$ 不属于克隆 $\mathcal C$，则有限关系 $R_{\mathcal C,n}$ 被 $\mathcal C$ 中所有运算保持，但不被 $f$ 保持。

**证明。** 先取任意 $m$ 元运算 $h\in\mathcal C$ 及关系中的任意 $m$ 个元组，它们分别为 $\operatorname{ev}_n(g_1),\ldots,\operatorname{ev}_n(g_m)$。逐坐标应用 $h$ 得到的向量恰是

$$
\operatorname{ev}_n\big(h(g_1,\ldots,g_m)\big).
$$

由于克隆在复合下封闭，内部是 $\mathcal C$ 中的一个 $n$ 元运算，所以得到的评价向量仍在 $R_{\mathcal C,n}$。任意 $h$ 都保持关系。

其次，全部 $n$ 个投影 $\pi_1^n,\ldots,\pi_n^n$ 都属于 $\mathcal C$，故其评价向量都在 $R_{\mathcal C,n}$ 中。对这些向量逐坐标应用 $f$，得到第 $j$ 个坐标

$$
f(\pi_1^n(a^{(j)}),\ldots,\pi_n^n(a^{(j)}))
=f(a^{(j)}),
$$

所以整个输出恰为 $\operatorname{ev}_n(f)$。但 $f\notin\mathcal C$，且评价向量唯一决定运算，故这个输出并不属于 $R_{\mathcal C,n}$。因此 $f$ 不保持此关系。$\square$

这是一个存在性分离证明，不要求根据某个小运算基立即高效枚举全部 $n$ 元克隆运算。它给出的关系元数至多 $\lvert A\rvert^n$，且说明了证据应该如何组织：既要验证整族已知运算保持，又要展示待排除运算在具体输入元组上失败。

由定理立刻得到有限基集上的完整运算侧对应：

$$
\operatorname{Pol}(\operatorname{Inv}(\mathcal C))=\mathcal C,
\qquad
\operatorname{Pol}(\operatorname{Inv}(\mathcal F))=\langle\mathcal F\rangle.
$$

第一式的包含 $\supseteq$ 来自定义；若反向失败，定理提供一个不属于其保持族的 $\mathcal C$ 不变关系，产生矛盾。第二式用命题29.1 将不变关系族换成生成克隆的一样的关系族，再应用第一式。有限性的作用在这里是关键：全评价表只有有限坐标，否则这个具体分离关系可能不再是有限元关系。

## 29.4 从熟悉的关系读出运算性质

以 Boolean 集合 $A=\{0,1\}$ 为例，二元序关系 $R_\le=\{(0,0),(0,1),(1,1)\}$ 的保持运算恰是单调 Boolean 运算。理由是取 $n$ 份二元关系元组，相当于给定两份输入 $x,y\in A^n$ 且 $x_i\le y_i$；输出在关系中等价于 $f(x)\le f(y)$。

一元关系 $\{0\}$ 和 $\{1\}$ 的共同保持运算则要求同时满足 $f(0,\ldots,0)=0$ 及 $f(1,\ldots,1)=1$。相异关系 $R_{\ne}=\{(0,1),(1,0)\}$ 的保持运算等价于 Boolean 自对偶性质 $f(\bar x)=1-f(x)$；其中 $\bar x$ 对输入逐坐标取反。这些普通关系用非常简短的语句刻画了前面 Boolean 克隆的典型条件。

然而有些运算不属于一个克隆，不一定能用同样小的关系立即区分。定理29.2 解决的是普遍分离问题：即使没有现成的低元数关系，也总能由目标元数的完整评价表找到一个有限的关系证据。下一章将从关系这一侧问相反的问题：若一个关系被某一族关系的所有多态运算保持，它能否仅用那一族关系的合取、等式与存在量词定义？

## 习题

<div data-mb-exercise="ch29-ex01">

在 $A=\{0,1\}$ 上，验证 Boolean 合取与析取保持序关系 $R_\le$，而取反不保持之。对取反给出一个明确的关系元组反例。

</div>

<div data-mb-exercise="ch29-ex02">

证明二元加法模二 $f(x,y)=x\oplus y$ 不保持 Boolean 相异关系 $R_{\ne}$，并说明为何任意奇数元的模二和却保持该关系。

</div>

<div data-mb-exercise="ch29-ex03">

设 $\mathcal C$ 为只包含各元数投影的克隆。在 Boolean 基集上按输入次序 $(0,0),(0,1),(1,0),(1,1)$，写出 $R_{\mathcal C,2}$，并用它分离二元合取。

</div>

<div data-mb-exercise="ch29-ex04">

令 $\mathcal C$ 为所有非空有限个输入变量的合取运算构成的 Boolean 克隆（允许忽略其他变量但不允许空合取）。写出完整二元评价关系 $R_{\mathcal C,2}$，用它分离二元析取。

</div>

<div data-mb-exercise="ch29-ex05">

若 $\mathcal F_1\subseteq\mathcal F_2$ 为有限基集上的两个运算族，证明 $\operatorname{Inv}(\mathcal F_2)\subseteq\operatorname{Inv}(\mathcal F_1)$。再证明二者有完全相同的不变关系，当且仅当生成克隆相同。

</div>
