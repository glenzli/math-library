# 第二十一章　用同一个简单测试，承接整层 Borel 集

问一个二进序列是不是还有无穷多个 $1$，看起来只是一种很窄的判定。不过给定任意可数列开条件，可以把检查进度编码成二进序列：每当通过了更多前置检查，就输出一个 $1$。无穷多个 $1$ 正好意味着所有开条件终有一天都通过了。关键在于每个输出位是用有限可读的信息决定的，所以这不是事后按答案填一个标签，而是连续的转换。

## 21.1　连续规约保留的是层次，不是集合的形状

**定义 21.1（连续规约与完全性）。** 对 $A\subset X$、$B\subset Y$，若有连续 $f:X\to Y$ 满足 $A=f^{-1}(B)$，记 $A\le_c B$。对某个 Borel 层类 $\Gamma$，若 $B\in\Gamma(Y)$，且任意 $A\in\Gamma(X)$（这里源空间取 Baire 或 Cantor 空间）都能这样规约到 $B$，就称 $B$ 是该层完全的。

连续原像保层，故若 $B$ 在某层，所有规约到它的 $A$ 都在该层。反过来，要证明某个 $B$ 不在某层，可以取已经知道不在该层的 $A$，再构造 $A\le_c B$。这和[第十四章](14_borel_reducibility_and_tail_nonsmoothness.md)的 Borel 等价关系规约不是同一概念：此处匹配的是单点是否属于集合，而且要求转换连续。若 $A=f^{-1}(B)$，同一个 $f$ 还原像对应两边的补集。

## 21.2　检查进度为什么能表达每个 $G_\delta$ 集

在 $2^{\mathbb N}$ 上置
$$
\mathrm{INF}=\{z:\text{有无穷多个 }n\text{ 使 }z(n)=1\},\qquad
\mathrm{FIN}=2^{\mathbb N}\setminus\mathrm{INF}.
$$
$\mathrm{INF}=\bigcap_N\bigcup_{n\ge N}\{z:z(n)=1\}$ 是 $G_\delta$，$\mathrm{FIN}$ 是 $F_\sigma$。

**定理 21.2（两个第二层完全测试）。** $\mathrm{INF}$ 为 $\Pi_2^0$ 完全，$\mathrm{FIN}$ 为 $\Sigma_2^0$ 完全。

**证明。** 设 $A=\bigcap_{j\ge0}U_j$，其中各 $U_j\subset X$ 开。将 $U_j$ 写成可数个开闭柱集的并；用其前 $s$ 项的有限并 $U_{j,s}$ 逼近。这些近似随 $s$ 增大，空集可处处取空、有限列可在末尾重复或保持不变。设 $k_0(x)=0$，对 $s\ge1$ 令
$$
k_s(x)=\max\left\{k\le s:\ x\in\bigcap_{j<k}U_{j,s}\right\},
\qquad z(x)(s-1)=\mathbf1_{\{k_s(x)>k_{s-1}(x)\}}.
\tag{21.1}
$$
$k=0$ 总满足空条件，故最大值存在。各近似和层数上限都单调增，故 $k_s(x)$ 非降。固定 $s$，判断任意 $k_s\ge k$ 只需对有限个开闭集作测试，故 $k_s$ 是到有限离散集的连续函数，每个 $z(x)$ 的坐标也连续。输出空间用乘积拓扑，所以 $x\mapsto z(x)$ 连续。

若 $x\in A$，对每个 $k$，有限个条件 $j<k$ 各有一个最终生效的柱证据，取最大生效阶段并保证 $s\ge k$，得 $k_s(x)\ge k$。故 $k_s(x)$ 无界，有无穷多次严格增加。若 $x\notin A$，存在某 $j$ 使 $x\notin U_j$，这后一条件永远不能通过，故 $k_s(x)\le j$、只会增加有限次。于是 $A=z^{-1}(\mathrm{INF})$，证明完全性。对任意 $F_\sigma$ 集的补集使用同一构造再取补，即得 $\mathrm{FIN}$ 完全。

**例 21.3（用规约证明不能降层）。** [第二十章](20_transfinite_borel_hierarchy_and_universal_diagonalization.md)已经存在 $\Pi_2^0$ 非 $\Sigma_2^0$ 的对角集合。它能连续规约到 $\mathrm{INF}$；若 $\mathrm{INF}$ 是 $\Sigma_2^0$，连续原像保层就把这个对角集合也降成 $\Sigma_2^0$，矛盾。故 $\mathrm{INF}$ 不是 $F_\sigma$；对补集得到 $\mathrm{FIN}$ 不是 $G_\delta$。这与第一章的 Baire 类别证明互相校验，但规约所给的信息更强：它转换了每个同层集合，而不只区分一个例子。

## 21.3　再叠一层：每行最终为零

把 $2^{\mathbb N\times\mathbb N}$ 看成二进数组的乘积空间，$a_i$ 表示它的第 $i$ 行。令
$$
\mathrm{AllFin}=\{a:\forall i,\ a_i\in\mathrm{FIN}\},\qquad
\mathrm{SomeInf}=\{a:\exists i,\ a_i\in\mathrm{INF}\}.
$$

**定理 21.4（逐行承接第三层）。** $\mathrm{AllFin}$ 为 $\Pi_3^0$ 完全，$\mathrm{SomeInf}$ 为 $\Sigma_3^0$ 完全。

**证明。** 每行投影连续，故 $\mathrm{AllFin}$ 由可数个 $\Sigma_2^0$ 条件相交而成，在 $\Pi_3^0$。对任意 $A\in\Pi_3^0(X)$，写成 $A=\bigcap_i A_i$、$A_i\in\Sigma_2^0(X)$。按定理 21.2，对各 $i$ 取连续 $z_i:X\to 2^{\mathbb N}$，使 $x\in A_i$ 当且仅当 $z_i(x)\in\mathrm{FIN}$。将各 $z_i(x)$ 排成数组，第 $i$ 行就是 $z_i(x)$；每个输出坐标都是某个连续坐标函数，因此整张数组的映射连续。于是 $x\in A$ 当且仅当该数组在 $\mathrm{AllFin}$。取补集得到另一个完全性。数组空间可用固定的坐标配对双射与 Cantor 空间互换，因而这里的完全性不依赖是用一条序列还是一张表收纳数据。

不要仅凭可数个条件就给层数加一：可数并仍保持 $\Sigma_2^0$、可数交仍保持 $\Pi_2^0$。例如「至少一行最终为零」仍在 $\Sigma_2^0$，而「每行最终为零」落入下一层并能接收第三层的所有测试。起作用的是量词排列与无法降层的规约，而不是条件数目。

## 习题

<div data-mb-exercise="ch21-ex01">

**习题 21.1。** 在 Cantor 空间取 $U_j=\{x:x(j)=1\}$，令 $U_{j,s}=U_j$ 对 $j<s$、其余为空。用 (21.1) 算出「前两个位为一，第三位为零」时的输出，以及全为一时的输出。

</div>

<div data-mb-exercise="ch21-ex02">

**习题 21.2。** 不用 Baire 类别论，单用通用对角集合与连续规约，重新证明 $\mathrm{FIN}\notin\Pi_2^0$。若有人声称 $\mathrm{FIN}\in\Delta_2^0$，哪一个已知集合会被迫降层？

</div>

<div data-mb-exercise="ch21-ex03">

**习题 21.3。** 对数组测试「至少一行最终为零」与「每行都有无穷多个一」，判定它们的层次并证明完全性。提示：把给定的一条序列复制到全部行。

</div>

<div data-mb-exercise="ch21-ex04">

**习题 21.4。** 证明 $\mathrm{AllFin}$ 既不能连续规约到 $\mathrm{FIN}$，也不能连续规约到 $\mathrm{INF}$。但是转置数组给「每一列最终为零」的什么规约？

</div>

<div data-mb-exercise="ch21-ex05">

**习题 21.5。** 证明任意连续函数 $\mathbb R\to2^{\mathbb N}$ 为常函数。若 $\emptyset\ne A\ne\mathbb R$ 是 Borel 集，而 $\emptyset\ne B\ne2^{\mathbb N}$，说明为何不可能从 $A$ 连续规约到 $B$，但可以用 Borel 可测函数做原像转换。

</div>

[本章习题解答](SOLUTIONS.md#第二十一章)
