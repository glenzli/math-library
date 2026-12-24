# 第九十四章　大归纳维数与三种维数的一致性

小归纳维数以单个点附近的低维边界作为递归条件。若把一个点换成任意闭子空间，便得到另一种经典定义：大归纳维数。直观上，能够同时围住任意复杂闭集似乎比分别围住每个点更难，但在紧度量空间中，这两种条件和覆盖维数都等价。本章使用第九十一章对任意不交闭集的低维分隔，以及第九十二章的局部边界判据，证明这一完整等价，并讨论几个维数保持与下降的具体情形。

## 94.1　大归纳维数的定义

约定空空间 $\operatorname{Ind}\varnothing=-1$，非空空间不满足 $\operatorname{Ind}X\leq-1$。对整数 $d\geq0$，定义 $\operatorname{Ind}X\leq d$：任给闭集 $F\subseteq X$ 和开集 $O$ 包含 $F$，都存在开集 $U$ 使
$$
F\subseteq U\subseteq\overline U\subseteq O,\qquad
\operatorname{Ind}(\partial U)\leq d-1.
\tag{94.1}
$$
若存在满足条件的整数，最小者称为大归纳维数；若不存在，定义为无穷。在本章仅使用紧度量空间，所有闭集与边界仍为紧度量空间，因而可以递归地使用同一范畴内的结论。

该定义也可用不交闭集的分隔描述：给定 $F$ 和 $O$，对应另一闭集就是 $X\setminus O$。反过来给定 $A,B$ 两个不交闭集，可以取 $F=A$、$O=X\setminus B$。若 $U$ 满足 (94.1)，则 $X\setminus\overline U$ 是包含 $B$ 的开集，而 $\partial U$ 将 $U$ 与 $X\setminus\overline U$ 分开。我们在以下证明中直接使用这一关系。

## 94.2　正向：从覆盖维数围住任意闭集

**命题 94.1（闭集的低维边界邻域）。** 若 $X$ 非空紧度量且 $\dim X\leq d$，则任给闭集 $F\subseteq O$（$O$ 开），存在开集 $U$ 满足
$$
F\subseteq U\subseteq\overline U\subseteq O,\qquad
\dim\partial U\leq d-1.
\tag{94.2}
$$

**证明。** 若 $F=\varnothing$，取 $U=\varnothing$；若 $O=X$，取 $U=X$，其边界为空。以下假设两侧闭集 $F$、$X\setminus O$ 均非空。

当 $d=0$ 时，零维开闭基保证对每个 $x\in F$ 都存在开闭邻域 $V_x$ 满足 $x\in V_x\subseteq O$。由 $F$ 紧，选择有限子覆盖，其并 $U$ 仍开闭且包含 $F$ 并包含于 $O$，边界为空，得到 (94.2)。

当 $d\geq1$ 时，对 $F$ 与 $X\setminus O$ 用推论 91.1 得连续符号函数 $h$，其在前者负、在后者正，零点集为空或维数不超过 $d-1$。取 $U=\{h<0\}$，则 $F\subseteq U$，$\overline U\subseteq\{h\leq0\}\subseteq O$；边界包含于 $h^{-1}(0)$，闭子空间维数单调性给 $\dim\partial U\leq d-1$。证毕。

## 94.3　反向：只需特别选择单点闭集

**定理 94.1（紧度量空间的大归纳维数等价）。** 对每个紧度量空间 $X$，
$$
\operatorname{Ind}X=\operatorname{ind}X=\dim X.
\tag{94.3}
$$
允许维数为 $-1$ 或无穷。

**证明。** 小归纳维数与覆盖维数相等已由定理 92.2 证明。现在用归纳法对所有紧度量空间证明
$$
\operatorname{Ind}X\leq d\quad\Longleftrightarrow\quad\dim X\leq d
\qquad(d\geq-1).
$$
$d=-1$ 的两边都恰表示空空间，起始成立。假设在 $d-1$ 已证明。若 $\dim X\leq d$，对于任意闭集 $F$ 与开邻域 $O$，命题 94.1 给出 (94.2) 的 $U$。边界是紧度量空间，归纳假设给 $\operatorname{Ind}\partial U\leq d-1$，因而满足 (94.1)，即 $\operatorname{Ind}X\leq d$。

反之若 $\operatorname{Ind}X\leq d$，任取点 $x$ 及开邻域 $O$，单点 $\{x\}$ 为闭集，利用 (94.1) 得 $x\in U\subseteq\overline U\subseteq O$，且 $\operatorname{Ind}\partial U\leq d-1$。边界上归纳假设保证 $\dim\partial U\leq d-1$，因此对每点及邻域都满足定理 92.1 的边界判据，得到 $\dim X\leq d$。这完成归纳。由于所有有限上界等价，最小有限上界也相等；若无有限上界，则双方均为无穷。结合定理 92.2 即得 (94.3)。证毕。

这里没有把任意闭集的邻域条件机械地当成单点邻域条件的有限并：有限并的边界虽然可控，但直接归纳维数的闭和性质仍需证明。我们采用的是先用覆盖维数和低维零点集构造整体分隔，再由统一维数等价回到归纳定义。

## 94.4　大归纳维数的分隔描述

**推论 94.1（分隔版递归）。** 在紧度量空间内，对于非负整数 $d$，$\operatorname{Ind}X\leq d$ 当且仅当任意不交闭集 $A,B$ 存在分隔集 $L$ 满足 $\operatorname{Ind}L\leq d-1$。

**证明。** 若 $\operatorname{Ind}X\leq d$，取 $F=A$、$O=X\setminus B$ 使用大归纳定义，得开集 $U$、边界 $L=\partial U$ 与 $V=X\setminus\overline U$。这构成 $A,B$ 的分隔，且边界满足所需大归纳上界。

反向令闭集 $F\subseteq O$ 对应两闭集 $A=F$、$B=X\setminus O$，按假设选 $L$ 及 $U,V$ 为两侧开集。因为 $V$ 开且与 $U$ 不交，$\overline U\subseteq X\setminus V$，所以 $\overline U\subseteq O$。又 $\partial U\subseteq L$，其为 $L$ 的闭子空间；由定理 94.1，大归纳维数等于覆盖维数，后一维数对闭子空间单调，故 $\operatorname{Ind}\partial U\leq\operatorname{Ind}L\leq d-1$。由大归纳定义可知 $\operatorname{Ind}X\leq d$。证毕。

## 94.5　用统一维数理解分隔任务

例如非空零维紧度量空间内任意两个不交闭集都可由一个开闭集及其开补集分开，即分隔集为空。非退化连通紧空间不可能具有这种性质，故其大归纳维数至少一。

对闭平面圆盘，三种维数均为二。因此任意两个不交闭集可以选择一维或零维的分隔集（允许为空），但不能总选零维分隔集，否则依推论 94.1 得大归纳维数至多一，矛盾。注意这与第九十三章正方形相对面的本质族有关，但陈述并不相同：前者询问单个分隔集的维数，后者询问多个分隔集能否共同避开全部点。

## 习题

[查看本章题解](SOLUTIONS.md#第九十四章)

<div data-mb-exercise="ch94-ex01" data-mb-answer="ch94-ex01-answer">

**练习 94.1（零维闭集邻域）。** 若 $X$ 为零维紧度量空间，闭集 $F$ 被开集 $O$ 包含，证明存在开闭集 $U$ 使 $F\subseteq U\subseteq O$。

</div>

<div data-mb-exercise="ch94-ex02" data-mb-answer="ch94-ex02-answer">

**练习 94.2（大归纳维数的闭子空间单调性）。** 利用定理 94.1 和覆盖维数单调性，证明 $Y\subseteq X$ 闭时 $\operatorname{Ind}Y\leq\operatorname{Ind}X$。

</div>

<div data-mb-exercise="ch94-ex03" data-mb-answer="ch94-ex03-answer">

**练习 94.3（闭区间的大归纳维数）。** 计算闭区间的大归纳维数，证明任何两不交非空闭集都能找到零维分隔集，同时说明为什么不能保证分隔集为空。

</div>

<div data-mb-exercise="ch94-ex04" data-mb-answer="ch94-ex04-answer">

**练习 94.4（二维闭圆盘）。** 利用闭圆盘的精确覆盖维数与推论 94.1，证明存在一对不交闭集不能由维数至多零的分隔集分开。

</div>

<div data-mb-exercise="ch94-ex05" data-mb-answer="ch94-ex05-answer">

**练习 94.5（可数闭覆盖公式）。** 若紧度量空间 $X$ 是可数闭子空间 $F_n$ 的并，证明 $\operatorname{Ind}X=\sup_n\operatorname{Ind}F_n$ 与 $\operatorname{ind}X=\sup_n\operatorname{ind}F_n$。

</div>
