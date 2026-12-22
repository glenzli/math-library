# 第六章　去掉一层又一层例外，还能剩下哪些点

有限前缀读不出一条无限记录会不会最终全是零。事实上，最终全是零的记录与不是这种记录的点，都能出现在每一个给定的前缀里。但两者的拓扑地位仍然很不一样：前者可以分解成可数个没有内部的闭集，后者却能同时满足一列稠密开条件。本章把这种区分做成一套可计算的规则，也解释为什么一个处处不连续的函数，去掉一批这样的例外后，限制到剩下的点上反而可以连续。

## 6.1 稠密与稀小可以同时成立

设 $Y$ 为拓扑空间。若 $\operatorname{int}\overline A=\varnothing$，称 $A\subseteq Y$ **无处稠密**；这要求闭包没有内部，不只是要求 $A$ 自己没有内部。若 $M$ 被可数个无处稠密集覆盖，则称 $M$ **稀少**（meagre）；等价地，可以要求用可数个闭的无处稠密集覆盖，因为每项可以取闭包。令 $\mathcal M(Y)$ 表示这些集合。它对取子集、可数并封闭。若 $Y\setminus C$ 稀少，则称 $C$ **余稀少**（comeagre）。这些词常用于开子空间 $U$；此时默认闭包和内部都在 $U$ 中计算。

**定理 6.1（Baire 纲定理，完备度量情形）。** 若 $(Y,d)$ 完备，且 $U_j\subseteq Y$ 都是稠密开集（$j\ge1$），则 $\bigcap_j U_j$ 稠密。等价地，在 $Y$ 中，没有非空开集是稀少的。

**证明。** 任取非空开集 $W$。由于 $U_1$ 稠密开，可取一闭球 $\overline B(y_1,r_1)\subseteq W\cap U_1$、$0<r_1\le2^{-1}$。若已取第 $j$ 个球，在非空开集 $B(y_j,r_j)\cap U_{j+1}$ 内取闭球 $\overline B(y_{j+1},r_{j+1})$，并令半径不超过 $2^{-(j+1)}$。这样的闭球可从任一个内部点出发缩小半径得到。所有更后的中心都在旧球中，直径趋零，中心序列因此是 Cauchy 列。其极限存在，并由闭性落在每个球内，故属于 $W\cap\bigcap_j U_j$。对于等价性，稠密开集的补集是闭的无处稠密集；反过来，覆盖稀少集时可将各项取成这类闭集，再取补集。于是稠密开交的补不可能包含非空开集，且任何关于非空开集的稀少覆盖都会给出一列交集不稠密的稠密开集。

把满足上述稠密开交性质的空间称为 **Baire 空间**。这与书首把 $\mathbb N^{\mathbb N}$ 这一个具体对象称为 Baire 空间并不冲突；第一章已经用前缀嵌套法证明它满足这条性质。本定理不要求空间可分。任一稀少集的补都含一个 $G_\delta$ 型余稀少子集：取它的闭无处稠密覆盖，再把覆盖的补交起来；若空间是 Baire，这个 $G_\delta$ 还稠密。

**引理 6.2（开子空间中的稀少集）。** 若 $U\subseteq Y$ 开，$A\subseteq U$，则 $A$ 在 $U$ 中稀少，当且仅当在 $Y$ 中稀少。

**证明。** 若 $F$ 在 $Y$ 中无处稠密，则 $F\cap U$ 在 $U$ 中无处稠密：若相对闭包含非空相对开集，它也将给出 $\overline F$ 内的非空 $Y$ 开集。反之，若 $F\subseteq U$ 在 $U$ 中无处稠密，则 $\overline F$ 在 $Y$ 中若包含非空开集 $V$，必有 $V\subseteq\overline U$，所以 $V\cap U$ 非空。于是 $\overline F\cap U$ 含非空相对开集，与 $\overline F\cap U=\overline F^{\,U}$ 矛盾。对可数覆盖逐项应用即可。

## 6.2 Borel 集可以用开集近似到稀少差异

**定义 6.3（Baire 性质）。** 若存在开集 $U\subseteq Y$，使对称差 $A\triangle U=(A\setminus U)\cup(U\setminus A)$ 在 $Y$ 中稀少，则称 $A$ 有 Baire 性质。

**命题 6.4（Baire 性质是一个 $\sigma$-代数）。** 有 Baire 性质的集合包含全体开集，并且对补集与可数并封闭。因此所有 Borel 集都有 Baire 性质。

**证明。** 开集取自身为近似集即可。若 $A\triangle U$ 稀少，则 $(Y\setminus A)\triangle(Y\setminus U)=A\triangle U$。闭集 $Y\setminus U$ 不一定是开集，但它与自身内部的差是开集 $U$ 的边界 $\overline U\setminus U$。这个边界闭且无处稠密：任何非空开集若包含在 $\overline U$ 中，必遇到 $U$，不能全在边界里。故用 $\operatorname{int}(Y\setminus U)$ 近似 $Y\setminus A$，仍只付出一个稀少的对称差。若 $A_j\triangle U_j$ 稀少，则
$$
\left(\bigcup_j A_j\right)\triangle\left(\bigcup_j U_j\right)
\subseteq\bigcup_j(A_j\triangle U_j)
$$
也稀少。最后用 Borel 族的最小性。

**例题 6.5（稠密的最终零序列）。** 在 $X=\mathbb N^{\mathbb N}$ 中，令 $A$ 为最终全零的序列集。任意前缀均可接上全零尾部，所以 $A$ 稠密。对每个 $m\in\mathbb N$，要求所有位置 $j\ge m$ 都为零得到一个闭集，而且任意前缀都能在尚未指定且不小于 $m$ 的位置填一个 $1$ 来避开它，故该闭集无处稠密。取 $m$ 的可数并，得 $A$ 稀少。补集也是稠密的，却是余稀少的：稠密性没有区分它们，Baire 性质则允许分别用 $\varnothing$ 和 $X$ 作为开近似。

## 6.3 只在剩下的点之间连续

**定理 6.6（余稀少集上的相对连续性）。** 设 $Y$ 是 Baire 空间、$Z$ 有可数拓扑基。若 $f:Y\to Z$ 对每个开集的原像都有 Baire 性质，则存在稠密 $G_\delta$ 集 $G\subseteq Y$，使限制 $f|_G:G\to Z$ 连续。特别地，上述结论适用于 Borel 映射。

**证明。** 取 $Z$ 的可数基 $(V_j)$。对每个 $j$ 选开集 $U_j\subseteq Y$，使 $f^{-1}(V_j)\triangle U_j$ 稀少。把所有这些差异的并用闭无处稠密集可数覆盖，令 $G$ 为覆盖的补；它是稠密 $G_\delta$。在 $G$ 上不再有这些差异，所以 $(f|_G)^{-1}(V_j)=G\cap U_j$ 是 $G$ 中的相对开集。基上的原像已足以检验连续性。这里说的是限制映射连续，不能推出 $f$ 作为定义在整个 $Y$ 上的映射于 $G$ 的点也连续。

## 6.4 改有限个坐标不影响归属时

**命题 6.7（尾不变集的范畴零一律）。** 设 $A\subseteq X=\mathbb N^{\mathbb N}$ 有 Baire 性质，并且只改一个序列有限个坐标，不改变它是否属于 $A$。则 $A$ 稀少或余稀少。用二元序列空间 $2^{\mathbb N}$ 替代 $X$，结论也成立。

**证明。** 若 $A$ 不稀少，则定义 6.3 中近似它的开集不能是空集，可取非空柱集 $[s]$ 包含在开近似内。因为 $[s]\setminus A$ 被对称差覆盖，故在 $[s]$ 中稀少。设 $m=|s|$；对任意同长度前缀 $t$，把前缀 $s$ 换成 $t$ 而保持此后的项不变，是 $[s]$ 到 $[t]$ 的同胚，也是对有限个坐标的改动。由不变性，$[t]\setminus A$ 在 $[t]$ 中也稀少。按引理 6.2 它在全空间中稀少。全空间是可数个同长度柱集的并，所以 $X\setminus A$ 稀少。二元情形的同一证明只用二元前缀；两个空间均非空且完备，所以稀少与余稀少在这里不会同时成立。

这是拓扑意义下的零一律，不使用任何概率测度，也不保证一个指定的尾事件该落在哪一边。下一章会把范畴方法用在树空间，同时区分稀少性和是否 Borel；它们是两条不同的分类轴。关于纲定理和 Baire 性质的更一般背景，可参阅 [Kechris《Classical Descriptive Set Theory》](https://link.springer.com/book/10.1007/978-1-4612-4190-4) 的 Baire category 部分。

## 习题

[查看本章题解](SOLUTIONS.md#第六章)

<div data-mb-exercise="ch06-ex01">

**练习 6.1**　证明 $X=\mathbb N^{\mathbb N}$ 中，同时有无穷多个零和无穷多个一的序列组成稠密 $G_\delta$ 集，但不是整个 $X$。

</div>

<div data-mb-exercise="ch06-ex02">

**练习 6.2**　证明 $\mathbb Q$ 在 $\mathbb R$ 中稠密而稀少。由此证明它不是 $G_\delta$ 集，并说明为何这不是“稠密 $F_\sigma$ 不存在”的结论。

</div>

<div data-mb-exercise="ch06-ex03">

**练习 6.3**　令 $f:\mathbb R\to\{0,1\}$ 是 $\mathbb Q$ 的指示函数，值域取离散拓扑。证明 $f$ 是 Borel 映射且满定义域上处处不连续，同时为定理 6.6 找到一个具体 $G$。

</div>

<div data-mb-exercise="ch06-ex04">

**练习 6.4**　在 $2^{\mathbb N}$ 中记 $d_m(x)=m^{-1}\sum_{i=0}^{m-1}x(i)$（$m\ge1$）。证明 $\liminf_m d_m=0$ 且 $\limsup_m d_m=1$ 的点构成稠密 $G_\delta$ 集，继而判定“$d_m$ 收敛”这一尾不变事件是稀少还是余稀少。

</div>

<div data-mb-exercise="ch06-ex05">

**练习 6.5**　设 $Y$ 为 Baire 空间，$U,V$ 为开集且 $U\triangle V$ 稀少。证明 $\overline U=\overline V$，并说明为何仍不能推出 $U=V$。若额外假设 $U=\operatorname{int}\overline U$、$V=\operatorname{int}\overline V$，答案如何改变？

</div>
