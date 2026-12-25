# 第一百七十一章　拟阵的对偶、删除与收缩：知道一组基，怎样描述它的补和局部

一棵生成树必须从所有边里选出足以连通、又无圈的部分。把被选中的边与没被选中的边互换角色，未必还能把新集合直接看成原图的生成树，但它们仍会组成另一个拟阵的基。这个对偶也揭示了「不用某元素」与「预先选定某元素」两种缩小问题的操作为何成对出现。在对偶中交换基的补集以后，删除与收缩的秩公式也随之互换角色。

## 171.1 只给基，已经足以重建独立性

先记一个判据：若有限集合 $E$ 上有非空等大小集合族 $\mathcal B$，满足
$$
 B_1,B_2\in\mathcal B,\ x\in B_1\setminus B_2
 \ \Longrightarrow\
 \exists y\in B_2\setminus B_1:\ B_1-x+y\in\mathcal B,
 \tag{171.1}
$$
那么它正是一个拟阵的基族。确实，将独立集定义为 $\mathcal B$ 中某一成员的子集，空集与向下封闭显然。若两个这样的集合 $I,J$ 有 $|I|<|J|$，假定没有 $I+x$（$x\in J\setminus I$）独立。选 $B_2\in\mathcal B$ 含 $J$，再在含 $I$ 的所有基中选一个 $B_1$，使 $|B_1\cap B_2|$ 最多。按照假定，$B_1$ 不能含 $J\setminus I$，所以
$$
 |B_2\setminus B_1|\ge |J\setminus I|>|I\setminus J|
                      \ge |I\setminus B_2|.
$$
$B_1,B_2$ 等大，因此 $B_1\setminus B_2$ 中存在 $x\notin I$。由式 (171.1) 换入 $y\in B_2\setminus B_1$，新基仍含 $I$，但和 $B_2$ 相交的点更多，矛盾。故增广成立。独立族中的每个极大成员必等于包含它的某个 $\mathcal B$ 成员，因此基族正是所给的 $\mathcal B$。

**定理（对偶拟阵）。** 设 $\mathcal M$ 是地面集 $E$ 上的拟阵，基族为 $\mathcal B$。所有 $E\setminus B$（$B\in\mathcal B$）组成另一拟阵的基族；称它为 $\mathcal M^*$。其秩满足
$$
 r^*(A)=|A|-r(E)+r(E\setminus A).
 \tag{171.2}
$$

**证明。** 对候选对偶基 $E\setminus B_1,E\setminus B_2$，若待移除 $x\in(E\setminus B_1)\setminus(E\setminus B_2)$，则原拟阵中 $x\in B_2\setminus B_1$。在 $B_1+x$ 中唯一的[基本回路](167_matroid_independence_rank_and_circuits.md)必有一个旧元素 $y\in B_1\setminus B_2$，否则回路全在独立集 $B_2$ 中。删去这个 $y$，得到原基 $B_1-y+x$；取补正是将候选对偶基移去 $x$、添入 $y$。所以式 (171.1) 成立，得到拟阵。

在任一拟阵中，一个集合的秩等于它与地面集某个基的最大交大小（独立部分可扩到基）。所以
$$
 r^*(A)=\max_{B\in\mathcal B}|A\setminus B|
 =|A|-r(E)+\max_{B\in\mathcal B}|B\cap(E\setminus A)|
 =|A|-r(E)+r(E\setminus A).
$$
对基再取一次补就恢复原基，故 $(\mathcal M^*)^*=\mathcal M$。证毕。

## 171.2 删除不许用，收缩先用足

给 $A\subseteq E$。**删除** $\mathcal M\setminus A$ 是把独立性限制在 $E\setminus A$，因此对 $X\subseteq E\setminus A$，有 $r_{\mathcal M\setminus A}(X)=r(X)$。**收缩** $\mathcal M/A$ 的做法不同：先在 $A$ 中选一个极大独立集 $I_A$，再规定 $E\setminus A$ 中的 $J$ 独立，当且仅当 $I_A\cup J$ 在原拟阵中独立。

**命题（收缩的秩）。** 收缩定义给出一个拟阵，且不依赖于在 $A$ 中选了哪组 $I_A$。对 $X\subseteq E\setminus A$，
$$
 r_{\mathcal M/A}(X)=r(A\cup X)-r(A).
 \tag{171.3}
$$

**证明。** 空集与向下封闭显然，若 $J,J'$ 独立且 $|J|<|J'|$，两者加上同一组 $I_A$ 后仍是独立的，按原增广公理，可加入一个来自 $J'\setminus J$ 的元素，因此收缩是拟阵。固定 $X$ 时，将 $I_A$ 扩为 $A\cup X$ 中的极大独立集。新增元素必都在 $X$ 内，因为 $I_A$ 在 $A$ 里已极大；这些新增元素在收缩中独立，共 $r(A\cup X)-r(A)$ 项。反过来，收缩中 $X$ 内的任何独立集和 $I_A$ 合在一起，都不能超过 $A\cup X$ 的秩，故得到公式。右边与 $I_A$ 的选择无关，且独立性由「该集秩等于自身大小」判定，因此得到的是同一个拟阵。证毕。

## 171.3 对偶把删除与收缩换位

对 $X\subseteq E\setminus A$，将式 (171.2) 用于删除后的拟阵，得到
$$
 r_{(\mathcal M\setminus A)^*}(X)=|X|-r(E\setminus A)+r((E\setminus A)\setminus X).
$$
而对 $\mathcal M^*/A$ 使用式 (171.3)，得到 $r^*(X\cup A)-r^*(A)$；代入式 (171.2) 后同样化为上式。由于秩确定独立性，结论是
$$
 (\mathcal M\setminus A)^*=\mathcal M^*/A,
 \qquad
 (\mathcal M/A)^*=\mathcal M^*\setminus A.
 \tag{171.4}
$$
第二式由第一个对偶等式和双对偶性质得到。

在图拟阵里删边就是删除。若 $e$ 不是环，收缩它相当于合并它的端点并去掉该边，其他边的身份保留，允许平行边或新环；图拟阵仍以无圈边集为独立。对其余边集 $X$，原图中 $(V,X+e)$ 与缩边后用 $X$ 的图有同样多的连通分量，而顶点数少一。因此缩边图的秩是 $r(X+e)-1$，恰与式 (171.3) 相同。例如三角形收缩任一边后，剩下两条平行边，不再能同时独立。

## 习题

<div data-mb-exercise="ch171-ex01">

求均匀拟阵 $U_{r,n}$（独立集为大小不超过 $r$ 的集合）的对偶。分别从基和秩来看。

</div>

<div data-mb-exercise="ch171-ex02">

分别求一棵非空树和一个简单圈的图拟阵的对偶。用基的形状说明为什么两者的对偶秩差异很大。

</div>

<div data-mb-exercise="ch171-ex03">

若地面集分为各组 $E_i$，组内独立配额为 $0\le q_i\le |E_i|$，求这一分组拟阵的对偶配额。

</div>

<div data-mb-exercise="ch171-ex04">

对三角形选一条边 $e$，求图拟阵删除 $e$ 与收缩 $e$ 后各自的全部独立集。用秩公式说明为什么收缩后的两条剩余边不能同时选。

</div>

<div data-mb-exercise="ch171-ex05">

称不属于任何基的元素为环，属于每个基的元素为余环。证明取对偶交换这两个概念；再证明原拟阵中若 $e$ 是环，则删除和收缩 $e$ 给同一拟阵。

</div>
