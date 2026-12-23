# 第二十二章　解析集为何对每个有限 Borel 测度都可测

闭集的投影可以不是 Borel 集，但这还没回答一个更具体的问题：能不能给「存在见证的参数」算概率？这里不能先把各个投影当成可测，再从一棵树上删去坏点。我们先为每个前缀选一个尽量小的 Borel 外包；一个点若留在某层外包里，却不进入任何下一层外包，就记成一个例外。这些例外都是零测集，所以抛掉它们之后便能沿外包一路走下去，再用闭性把见证找回来。

## 22.1　外包存在，且多余的可测部分必是零测

设 $X$ 为 Polish 空间，$\mu$ 为有限 Borel 测度。对任意子集 $A\subseteq X$，先不要求可测，定义
$$
\mu^*(A)=\inf\{\mu(B): A\subseteq B,\ B\subseteq X\text{ 为 Borel 集}\}.
\tag{22.1}
$$
取 Borel 集列 $B_n\supseteq A$，使其测度趋近这个下确界。交集 $B=\bigcap_n B_n$ 仍含 $A$，且 $\mu^*(A)\le\mu(B)\le\inf_n\mu(B_n)$。于是 $\mu(B)=\mu^*(A)$，称 $B$ 为 $A$ 的一个 **Borel 包络**。不需要先知道 $A$ 有测度；这里做的是挑选已能测量的覆盖。

**引理 22.1（可测的空耗必为零）。** 若 $B$ 是 $A$ 的 Borel 包络，且 $D$ 为一个 Borel 集满足 $A\subseteq D\subseteq B$，则 $\mu(B\setminus D)=0$。

**证明。** $D$ 是一个 Borel 覆盖，故 $\mu^*(A)\le\mu(D)\le\mu(B)=\mu^*(A)$。用有限可加性相减即可。相同道理说明，只要 $H$ 是包含 $A$ 的 Borel 集，把任意包络与 $H$ 相交仍是包络。

记 $\bar\mu$ 为 $\mu$ 的完备化。在它的定义下，一个任意子集 $A$ 可测，当且仅当存在 Borel 集 $B^-,B^+$ 使
$$
B^-\subseteq A\subseteq B^+,\qquad \mu(B^+\setminus B^-)=0 .
\tag{22.2}
$$
的确，若满足式（22.2），则 $A$ 是在 Borel 集 $B^-$ 上加了一个 Borel 零集的子集；反过来，完备化里的元素与一个 Borel 集相差于某 Borel 零集内，在这个 Borel 集上删掉或加上该零集就得所需夹逼。本文所说**普遍可测**，是指对每个有限 Borel 测度的完备化都可测。不同测度不要求用同一对夹逼集。

## 22.2　把投影展开成闭的前缀树

写 $\mathcal N=\mathbb N^{\mathbb N}$ 为 Baire 空间，有限序列 $s$ 的柱集为 $[s]$。沿用[第三章](03_analytic_sets_and_universal_projection.md)的闭投影表述：解析集 $A$ 是某个闭集 $C\subseteq X\times\mathcal N$ 在 $X$ 上的投影。若从「$\mathcal N$ 的连续像」来定义解析集，连续映射的闭图（按坐标次序交换）就给出这个表示；空集取空闭关系。

对每个有限序列 $s$ 记
$$
A_s=\pi_X\bigl(C\cap (X\times[s])\bigr),\qquad
F_s=\overline{A_s}.
$$
前者是有一份见证从 $s$ 开始的参数集，后者是其在 $X$ 中的闭包。空前缀对应 $A_\varnothing=A$；令 $s^\frown j$ 表示在 $s$ 后接数字 $j$，则 $A_s=\bigcup_j A_{s^\frown j}$，且 $F_{s^\frown j}\subseteq F_s$。

**引理 22.2（闭树表示）。** 有等式
$$
A=\bigcup_{u\in\mathcal N}\ \bigcap_{n\ge0} F_{u|n}.
\tag{22.3}
$$

**证明。** 若 $(x,u)\in C$，则 $x\in A_{u|n}\subseteq F_{u|n}$ 对每个 $n$ 成立。反之，若 $x\in F_{u|n}$ 对每个 $n$ 成立，在 $X$ 的相容度量中可取 $x_n$ 与 $x$ 相距小于 $2^{-n}$，并取 $u_n\in[u|n]$ 满足 $(x_n,u_n)\in C$。由于 $u_n$ 与 $u$ 的共同前缀越来越长，$u_n\to u$；连同 $x_n\to x$，闭性给出 $(x,u)\in C$。注意假设的是沿**同一条** $u$ 都落在闭包里，不是说每一层分别有某一条不相关的前缀。

例如，取 $X=[0,1]$，要求 $x\ge 1/(u(0)+1)$。这个 $C$ 是闭集：收敛的 $u$ 在首位上最终固定，此时约束就是一个闭区间。投影是 $(0,1]$；根的闭包反而是 $[0,1]$。式（22.3）没有把 $0$ 加回来，因为取定首位后，该分支的所有闭条目都排除 $0$。

## 22.3　沿包络走，直到找到真实见证

**定理 22.3（解析集的普遍可测性）。** Polish 空间中的每个解析集 $A$ 对任何有限 Borel 测度的完备化都可测，且 $\bar\mu(A)=\mu^*(A)$。余解析集也普遍可测。

**证明。** 固定 $\mu$ 并用上述 $A_s,F_s$。逐层取 $A_s$ 的 Borel 包络 $B_s$，同时要求
$$
B_s\subseteq F_s,\qquad B_{s^\frown j}\subseteq B_s .
$$
做法是把每个初始包络与 $F_s$ 以及已选父包络相交；它们都含 $A_s$，故仍是包络。对于每个 $s$，既有
$$
A_s=\bigcup_j A_{s^\frown j}\subseteq\bigcup_j B_{s^\frown j}
  \subseteq B_s ,
$$
便可用引理 22.1 得到 Borel 零集 $N_s=B_s\setminus\bigcup_j B_{s^\frown j}$。有限序列一共可数，所以 $N=\bigcup_s N_s$ 仍是 Borel 零集。

若 $x\in B_\varnothing\setminus N$，从根起每到一个含 $x$ 的 $B_s$，都可选一个也含 $x$ 的 $B_{s^\frown j}$。比如总取最小的 $j$，得到一条 $u$。于是 $x$ 属于沿该分支的所有 $B_{u|n}$，更属于所有 $F_{u|n}$；由式（22.3）得 $x\in A$。因此
$$
 B_\varnothing\setminus N\ \subseteq A\ \subseteq B_\varnothing .
$$
夹逼集都是 Borel，相差一个零集，由式（22.2）得到可测性以及测度等式。每个有限 Borel 测度都可各自重复这个构造。余解析集是解析集的补，而对各完备化可测的集合对取补封闭。

这个结论没有把解析集降为 Borel。它只说每给定一份测度，就能忽略其相应的零测例外。与第三章的非 Borel 例子合起来看，两个判断标准的差异十分具体。

延伸阅读：[Cornell 描述集合论讲义中关于解析集、Souslin 运算和可测性的一节](https://pi.math.cornell.edu/~justin/Limited2Cornell/DST_lecture_notes.pdf#page=27)。

## 习题

<div data-mb-exercise="ch22-ex01">

**练习 22.1。** 设 $B,B'$ 均为同一 $A$ 的 Borel 包络。证明 $\mu(B\mathbin{\triangle} B')=0$。再证明若 Borel 集 $E\subseteq B$ 与 $A$ 不交，则 $\mu(E)=0$。

</div>

<div data-mb-exercise="ch22-ex02">

**练习 22.2。** 给定任意递增子集列 $A_0\subseteq A_1\subseteq\cdots$，不假设这些集合可测。用各自的 Borel 包络构造递增的包络列，并证明 $\mu^*(\bigcup_n A_n)=\lim_n\mu^*(A_n)$。

</div>

<div data-mb-exercise="ch22-ex03">

**练习 22.3。** 对 $C=\{(x,u)\in[0,1]\times\mathcal N:x\ge 1/(u(0)+1)\}$，明确写出 $A_s,F_s$。逐个说明 $x=0$ 和 $x=1/3$ 是否能沿闭前缀树找到见证；对后者给出允许的首位。

</div>

<div data-mb-exercise="ch22-ex04">

**练习 22.4。** 设 $(\mu_n)_{n\ge0}$ 为任意一列有限 Borel 测度。证明对任一解析集 $A$，存在同一对 Borel 夹逼集 $B^-,B^+$，相差部分对每个 $\mu_n$ 都是零测。可先构造一个有限的加权和测度。

</div>

<div data-mb-exercise="ch22-ex05">

**练习 22.5。** 假设对某 $A$ 存在同一对 Borel 夹逼集，对所有有限 Borel 测度而言差集都是零集。用点质量测度证明 $A$ 本身是 Borel 集，并解释为什么这不与定理 22.3 冲突。

</div>

[核对本章题解](SOLUTIONS.md#第二十二章)
