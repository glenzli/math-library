# 第四十章　投影以后不一定还是 Borel，为什么仍有 Baire 性质

把一份闭关系的见证坐标丢掉以后，得到的集合可能不是 Borel。可是若我们只问它是否在某个开集上除去了一小片，在可数分支的树结构中仍能得到肯定答案。办法不是声称每条分支上都有一致的见证，而是先给每段见证前缀找一个刚刚够大的 Baire 外包，再把所有断掉的分支边界归到一个稀少集中。

## 40.1 不知道集合是否可测，也能找一个外包

在 Polish 空间 $X$ 中，“稀少”指可数个无处稠密集的并；有 Baire 性质指与某个开集相差一个稀少集，沿用[第六章](06_baire_property_and_generic_continuity.md)。若 $S\subseteq X$ 任意（不预设 Borel 或 Baire 性质），记 $U_S$ 为所有满足 $S\cap U$ 稀少的开集 $U$ 的并。

**引理 40.1（Baire 包络）。** 对任意 $S\subseteq X$，集合
$$
 H_S=(X\setminus U_S)\cup(S\cap U_S)
 \tag{40.1}
$$
有 Baire 性质、包含 $S$，且每个有 Baire 性质的 $D\subseteq H_S\setminus S$ 都稀少。

**证明。** 固定一组可数开基。每个落在某个合格开集 $U$ 内的基本集本身合格，且这些基本集覆盖 $U_S$。因此 $S\cap U_S$ 稀少，$H_S$ 是闭集与稀少集的并，有 Baire 性质，并包含 $S$。若有不稀少的 $D$ 如上，由 Baire 性质可选非空开集 $V$，使 $V\setminus D$ 稀少。由于 $D\cap U_S$ 稀少，$V\cap U_S$ 若非空，就会是一个包含于 $(V\setminus D)\cup(D\cap U_S)$ 的非空稀少开集，违反 Baire 定理。故 $V$ 与 $U_S$ 不交。另一方面 $S\cap V\subseteq V\setminus D$ 也稀少，按 $U_S$ 的定义又有 $V\subseteq U_S$，矛盾。$\square$

若已有一个有 Baire 性质的集合 $E$ 包含 $S$，还可以把包络换成 $H_S\cap E$：它仍包含 $S$，而且其中与 $S$ 不交的有 Baire 性质的子集依然稀少。这让一棵树上各节点的包络能够逐层相容。

## 40.2 把可数多个断头一次收走

设 $A_s$（$s\in\mathbb N^{<\mathbb N}$）是一族具有 Baire 性质的集合。对每条序列 $b\in\mathbb N^\mathbb N$，记 $b{\upharpoonright}n$ 为长度 $n$ 的前缀。**Suslin 运算**取集合
$$
 \mathcal A(A_s)=\bigcup_{b\in\mathbb N^\mathbb N}
                  \ \bigcap_{n\ge0} A_{b{\upharpoonright}n}.
 \tag{40.2}
$$
这不是可数并：指标 $b$ 有不可数多种。先以有限交 $\bigcap_{t\preceq s}A_t$ 替换 $A_s$，不改变 (40.2)，因而以下可假定 $A_{s^\frown k}\subseteq A_s$。

**定理 40.2。** 若各 $A_s$ 有 Baire 性质，则 $\mathcal A(A_s)$ 有 Baire 性质。

**证明。** 对每个固定有限串 $s$，用 $S_s$ 表示只让 $b$ 延伸 $s$ 所得到的 (40.2) 分支并。于是 $S_s\subseteq A_s$，而
$$
 S_s=\bigcup_{k\in\mathbb N} S_{s^\frown k}.
 \tag{40.3}
$$
这里求并时固定前缀 $s$，仅遍历紧接它的下一个值 $k$；$S_s$ 本身仍允许所有以 $s$ 开头的无限序列。由引理 40.1，对每个 $S_s$ 选包络 $H_s$。根的包络与 $A_\varnothing$ 相交；在后继节点，把所选包络与 $A_s$ 及父节点包络相交。因为 $S_s$ 同时包含于这些限制，取交后仍是引理末句所描述的包络。于是 $H_s\subseteq A_s$、$H_{s^\frown k}\subseteq H_s$，并且
$$
 D_s=H_s\setminus\bigcup_{k\in\mathbb N}H_{s^\frown k}
 \tag{40.4}
$$
有 Baire 性质，由 (40.3) 又与 $S_s$ 不交，故稀少。

去掉可数并 $D=\bigcup_s D_s$ 后，每个留在 $H_\varnothing\setminus D$ 中的点 $x$ 若已在 $H_s$，一定还在至少一个子包络里。每步选最小的可用 $k$，便得到一条序列 $b$，使同一个 $x$ 一直在 $H_{b{\upharpoonright}n}$，故也在 $A_{b{\upharpoonright}n}$。因此
$$
 H_\varnothing\setminus D\ \subseteq\ \mathcal A(A_s)\
 \subseteq\ H_\varnothing .
$$
内外只差在稀少集中，所以目标集有 Baire 性质。$\square$

## 40.3 把解析投影写成前缀运算

**推论 40.3。** Polish 空间中的解析集以及余解析集都有 Baire 性质。

**证明。** 按[第三章](03_analytic_sets_and_universal_projection.md)，解析的 $S\subseteq X$ 可写成某个闭集 $C\subseteq X\times\mathbb N^\mathbb N$ 在第一坐标上的投影。固定前缀 $s$，令 $[s]$ 为延伸它的全部无限序列，并取
$$
 A_s=\overline{\pi_X\bigl(C\cap(X\times[s])\bigr)}.
 \tag{40.5}
$$
若 $(x,b)\in C$，则 $x\in A_{b{\upharpoonright}n}$ 对每个 $n$ 成立。反过来，对固定的 $(x,b)$，若对每个 $n$ 有这个包含，可在 $C$ 里选 $(x_n,b_n)$，使 $x_n$ 距 $x$ 小于 $2^{-n}$，且 $b_n{\upharpoonright}n=b{\upharpoonright}n$。因为第 $n$ 项锁住的是同一个 $b$ 的前 $n$ 位而非任意见证，故 $b_n\to b$；由 $C$ 闭得 $(x,b)\in C$。因此 (40.5) 代入 (40.2) 恰给 $S$。定理 40.2 适用，因为所有 $A_s$ 都闭；补集结论由 Baire 性质对补封闭。$\square$

## 习题

<div data-mb-exercise="ch40-ex01">

**40.1** 在实线上分别取 $S=\mathbb Q$ 和 $S=\mathbb R\setminus\mathbb Q$，计算 (40.1) 的 $U_S,H_S$。用它们区分这里的“包络”和通常闭包。

</div>

<div data-mb-exercise="ch40-ex02">

**40.2** 设 $H$ 是引理 40.1 那样的包络，$E$ 有 Baire 性质且 $S\subseteq E$。证明 $H\cap E$ 仍是包络；给例子说明把交改成并未必成立。

</div>

<div data-mb-exercise="ch40-ex03">

**40.3** 式 (40.2) 中，用 $A'_s=\bigcap_{t\preceq s}A_t$ 代换。对每条固定的分支逐项证明交集不变，并解释这种代换为什么不需要对所有无限分支同时选见证。

</div>

<div data-mb-exercise="ch40-ex04">

**40.4** 若 $C\subseteq X\times2^{\mathbb N}$ 闭，证明其投影到 Polish 空间 $X$ 仍闭。再在 $\mathbb R\times\mathbb N^\mathbb N$ 中给一个闭关系，使第一投影不含其序列极限 $0$。

</div>

<div data-mb-exercise="ch40-ex05">

**40.5** 在定理 40.2 的证明中，若一个点 $x$ 属于根包络但不属于结果集，证明 $x$ 至少落在一个 $D_s$。能否只去掉根节点的 $D_\varnothing$？用一个仅在深层有断头的例子解释。

</div>

[查看本章题解](SOLUTIONS.md#第四十章)
