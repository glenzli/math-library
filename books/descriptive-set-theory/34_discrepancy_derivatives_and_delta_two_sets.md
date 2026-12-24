# 第三十四章　给两种颜色留够空隙，什么时候能用一个简单的集合隔开

闭集可以隔开一些互不接触的点，但两组点若在同一区域里反复逼近彼此，闭分离就可能失败。若允许分隔集合和它的补集都是可数个闭集的并，能走多远？这里不要求给空间里的每个点预先上色。我们只固定两组必须分离的点，在每一轮删去已经看不见某一色的相对开区，再问余下的闭集会不会耗尽。

## 34.1 闭剩余层从哪里来

令 $X$ 为 Polish 空间，固定两组互不相交的集合 $A,B\subseteq X$，不先假设它们 Borel。对任意闭集 $F\subseteq X$，定义
$$
 D_{A,B}(F)=\overline{F\cap A}\cap\overline{F\cap B}.
 \tag{34.1}
$$
闭包在 $X$ 中取。由于 $F$ 闭，结果包含于 $F$，用 $F$ 的相对闭包也等价。在这个定义中，$F$ 是当前留存的点集，$A,B$ 始终是那两组固定标签。若 $x\in F$，则 $x$ 留在导集中，准确地说是它的每个邻域同时遇到 $F\cap A$ 和 $F\cap B$；$x$ 自己可以不属于任何一组。

固定 $A,B$ 以后，从 $F_0=X$ 出发令
$$
 F_{\xi+1}=D_{A,B}(F_\xi),\qquad
 F_\lambda=\bigcap_{\xi<\lambda}F_\xi
 \quad(\lambda\text{ 为非零可数极限序数}).
 \tag{34.2}
$$
导数随 $F$ 包含单调，整列递减且每一层闭。若 $B=X\setminus A$，这正是[第二十七章](27_oscillation_derivatives_and_countable_depth.md)对指标函数 $\mathbf1_A$ 在精度 $1$ 处的振荡导数。但对于一般的 $A,B$，未上色的点不提供任何一种颜色的证据，不能直接把它们当成反色。

**引理 34.1（可数稳定）。** 存在可数序数 $\xi$ 使 $F_\xi=F_{\xi+1}$；此后的层都等于 $F_\xi$。

**证明。** 选 $X$ 的一个可数基并按自然数编号。每一步若 $F_{\xi+1}\subsetneq F_\xi$，则有基开集碰到 $F_\xi$ 但不碰 $F_{\xi+1}$：在差集中选一点，利用 $F_{\xi+1}$ 闭，往其补集里缩一个邻域。规定取最小编号的这种基开集。后续各层都在 $F_{\xi+1}$ 内，这个基开集不可能再被记录。因而严格后继步至多可数，不可能每个可数阶段都严格缩小。一旦等号成立，按导数在后继步重复同一操作和极限步取交，后续层不再改变。$\square$

## 34.2 什么时候存在双向可数闭分隔

**定理 34.2（两组点的分隔判据）。** 存在 $C\in\Delta^0_2(X)$ 使 $A\subseteq C$ 且 $C\cap B=\varnothing$，当且仅当 (34.2) 在某个可数阶段变空。这里 $C\in\Delta^0_2(X)$ 指 $C$ 和 $X\setminus C$ 都是 $F_\sigma$ 集。

**证明。** 先设有这样一个 $C$，把 $C$ 和它的补集分别写成闭集的可数并。对任意非空闭集 $F$，这些闭集与 $F$ 的交构成 $F$ 的可数闭覆盖。由于 $F$ 是 Baire 空间，其中必有一项在 $F$ 内含非空相对开集。该开集全在 $C$ 或其补中，所以它避开 $F\cap B$ 或 $F\cap A$。因此 $D_{A,B}(F)\subsetneq F$。由引理 34.1，首次稳定的层只能为空。

反向设 $F_\delta=\varnothing$。对每个固定的 $\xi<\delta$，将差 $F_\xi\setminus F_{\xi+1}$ 不交地拆成
$$
 \begin{aligned}
 P_\xi &=F_\xi\setminus\overline{F_\xi\cap B},\\
 Q_\xi &=\overline{F_\xi\cap B}\setminus\overline{F_\xi\cap A}.
 \end{aligned}
 \tag{34.3}
$$
前者避开 $B$，后者避开 $A$，并集确是当轮删去的点。两块都局部闭，即闭集与开集的交；在度量空间中开集是 $F_\sigma$，故两块都是 $F_\sigma$。因为极限层只取交，任何点第一次消失都在某个后继步；所以这些差层不交并成 $X$。令 $C=\bigcup_{\xi<\delta}P_\xi$，则 $X\setminus C=\bigcup_{\xi<\delta}Q_\xi$。两个并都是可数并，给出了所需的分隔。$\square$

若某点既不靠近 $F_\xi\cap A$，也不靠近 $F_\xi\cap B$，它并没有被预先规定归哪边。(34.3) 选择把这种点划给 $P_\xi$，使这一层的两个部分既不重叠又能覆盖。特别地，当 $B=X\setminus A$ 时，分隔集只能是 $A$ 本身，因而 (34.2) 的删空判据恰好刻画 $\Delta^0_2$。

## 习题

<div data-mb-exercise="ch34-ex01">

**练习 34.1。** 在 $X=\{0\}\cup\{1/n:n\ge1\}$ 中取 $A=\{1/(2n):n\ge1\}$、$B=\{1/(2n+1):n\ge1\}$。算出最初两次导数，写出两个 $\Delta^0_2$ 分隔集，其中一个含 $0$，另一个不含 $0$。

</div>

<div data-mb-exercise="ch34-ex02">

**练习 34.2。** 在 $\mathbb R$ 中取 $A=\mathbb Q$ 与 $B=\sqrt2+\mathbb Q$。证明它们不交、各自都是 $F_\sigma$，却不存在 $\Delta^0_2$ 分隔。指出 $F_\sigma$ 假设究竟没有强到哪里。

</div>

<div data-mb-exercise="ch34-ex03">

**练习 34.3。** 在子空间 $Y\subseteq X$ 中，对 $A\cap Y,B\cap Y$ 运行同样的导数，记剩余层为 $G_\xi$。证明总有 $G_\xi\subseteq F_\xi\cap Y$，而 $Y$ 开时有等号。举一个闭子空间中严格包含的例子。

</div>

<div data-mb-exercise="ch34-ex04">

**练习 34.4。** 设 $f:Y\to X$ 连续。在 $Y$ 上用 $f^{-1}(A),f^{-1}(B)$ 定义导数层 $G_\xi$，证明 $G_\xi\subseteq f^{-1}(F_\xi)$ 对每个可数 $\xi$ 成立。举例说明即使 $f$ 是常值映射，右边也可能严格大于左边。

</div>

<div data-mb-exercise="ch34-ex05">

**练习 34.5。** 若 $E\subseteq X\setminus(A\cup B)$ 且 $\overline E\cap\overline B=\varnothing$，证明把 $A$ 扩成 $A\cup E$ 不改变任何导数层。去掉两个闭包不交的假设，给一个只添加单点就改变删空轮数的例子。

</div>

[查看本章题解](SOLUTIONS.md#第三十四章)
