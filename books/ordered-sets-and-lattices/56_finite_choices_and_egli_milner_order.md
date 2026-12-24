# 第五十六章　有好几个可能结果时，哪一次选择算是改进

比较两个单独结果，已有一张偏序表；比较两组可能结果，却可以问三种不同的问题。是要求旧结果里的每一种都还能往上走，还是要求新出现的结果都有旧结果作为起点？两种要求并非同一句话的正反面。本章逐一写出量词，消掉重复表示，再看“把两个备选集合合在一起”为何未必等于求上确界。

## 56.1 同一张偏序，两个不同覆盖方向

取非空偏序 $P$，令 $\mathcal F(P)$ 为其非空有限子集的集合。约定
$$
\downarrow A=\{x\in P:\exists a\in A,\ x\le a\},\qquad
\uparrow A=\{x\in P:\exists a\in A,\ a\le x\}.
$$
对固定的 $A,B\in\mathcal F(P)$ 定义
$$
\begin{aligned}
A\preceq_{\mathrm H}B
 &\iff \forall a\in A\ \exists b\in B\ (a\le b),\\
A\preceq_{\mathrm S}B
 &\iff \forall b\in B\ \exists a\in A\ (a\le b).
\end{aligned}
$$
第一种是 Hoare 预序，第二种是 Smyth 预序；两行中不等号都是 $a\le b$，只是由哪一侧发出“每一个”的要求不同。将两条一起要求得到 Egli–Milner 预序 $A\preceq_{\mathrm{EM}}B$。

直接有
$$
A\preceq_{\mathrm H}B\iff\downarrow A\subseteq\downarrow B,\qquad
A\preceq_{\mathrm S}B\iff\uparrow B\subseteq\uparrow A.
$$
第一条由 $A\subseteq\downarrow B$ 后取下闭包即得；第二条同理从 $B\subseteq\uparrow A$ 出发。这也证明三种关系都是预序。设 $0<1<2$。以 $A=\{1\},B=\{0,2\}$ 为例，$1$ 有 $2$ 可以接住，故 Hoare 成立；但新结果 $0$ 没有旧的下方来源，故 Smyth 不成立。交换 $A,B$ 则得到反过来的失配。

## 56.2 两层的交说明哪些点只是重复表示

在 Egli–Milner 预序里互相小于，恰等于上下闭包各自相同。定义
$$
\operatorname{co}(A)=\downarrow A\cap\uparrow A
=\{x\in P:\exists a_0,a_1\in A,\ a_0\le x\le a_1\}.
$$
称子集序凸，若包含任意两个可比点，就包含它们之间的整个序区间。

**命题 56.1。** $\operatorname{co}(A)$ 是含 $A$ 的最小序凸集，且
$$
\downarrow\operatorname{co}(A)=\downarrow A,\qquad
\uparrow\operatorname{co}(A)=\uparrow A.
$$
因此 $A,B$ 在 Egli–Milner 商中相等，当且仅当 $\operatorname{co}(A)=\operatorname{co}(B)$。

**证明。** 交集式和区间式等价，因为分别落在上、下闭包正好各给一个端点。可比的 $x,y$ 属于交集时，处于二者之间的 $z$ 仍在某个 $A$ 点上方、某个 $A$ 点下方，故也在交集。任何含 $A$ 的序凸集不得遗漏这些区间，得到最小性。由 $A\subseteq\operatorname{co}(A)\subseteq\downarrow A$，取下闭包即得第一等式；上方同理。商相等便与序凸包相等互相推出。$\square$

对有限 $P$，每个非空序凸集都是自身的序凸包，所以直接用这些序凸集作商的代表。若 $P$ 无限，有穷种子的序凸包可以无限；例如通常序下 $\{0,1\}$ 在 $\mathbb R$ 中的序凸包是 $[0,1]$。此时正确口径是由非空有限集生成的序凸包，不是任意序凸集。

## 56.3 备选并集的序作用要在每一种序里重查

在三种预序中，若 $A\preceq B$、$C\preceq D$，则 $A\cup C\preceq B\cup D$：Hoare 从旧并集任取一项时，可以在该项所在旧侧对应的新侧找见证；Smyth 则从新并集选项，再到对应旧侧找见证。故并集下沉到三种按双向比较作成的商里，记
$$
[A]\oplus[B]=[A\cup B].
$$
运算结合、交换、幂等。它在 Hoare 商中是上确界，在 Smyth 商中是下确界：前者把它变为按包含序的下闭包并，后者把它变为按反包含序的上闭包并。但在 Egli–Milner 商中它一般既不是上确界，也不是下确界。以两点链 $0<1$ 为例，
$$
[\{0\}]<[\{0,1\}]<[\{1\}].
$$
左右的单点已有明确的上、下确界，而备选并落在二者之间。这个运算是“合起两套备选”，不是先在外部偏序中找一个更大或更小的近似元。单点映入 $x\mapsto[\{x\}]$ 在三种商中都是序嵌入，因为单点间两种覆盖要求都化为同一个 $x\le y$。

## 56.4 练习

<div data-mb-exercise="ch56-ex01">

**56.1** 若 $P$ 是非空有限反链，分别写出三种预序的集合条件。解释为何在 Egli–Milner 商中可以并两套不同备选，却不能把这件事解释为找它们的上界。

</div>

<div data-mb-exercise="ch56-ex02">

**56.2** 在有限链上，证明 Hoare 只比较最大元素、Smyth 只比较最小元素。用该判据判断 $\{0,2\}$ 与 $\{0,1,2\}$ 在链 $0<1<2$ 的 Egli–Milner 商中是否相同。

</div>

<div data-mb-exercise="ch56-ex03">

**56.3** 在两点链上直接核对 $[\{0\}]<[\{0,1\}]<[\{1\}]$。写出两个单点类的上、下确界，并解释这与 $\oplus$ 的结合幂等性没有冲突。

</div>

<div data-mb-exercise="ch56-ex04">

**56.4** 若 $h:P\to Q$ 单调，证明 $A\mapsto h[A]$ 诱导三种商上的单调映射，并保持 $\oplus$。若原来有两个元素在 $h$ 下重合，论证中需要为它们另找不同的对应点吗？

</div>

<div data-mb-exercise="ch56-ex05">

**56.5** 设 $P=\{\bot,a,b,\top\}$ 是菱形偏序，$a,b$ 不可比且都夹在 $\bot,\top$ 之间。分别算出 $\operatorname{co}(\{a,b\})$ 和 $\operatorname{co}(\{\bot,\top\})$，并用两向条件比较这两个集合的 Egli–Milner 类。

</div>
