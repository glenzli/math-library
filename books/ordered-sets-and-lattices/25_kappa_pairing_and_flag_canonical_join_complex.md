# 第二十五章　κ 配对：为什么两两相容就能合成规范并

一个规范并表示可以有许多项。若每两项能同时出现，整组是否就能同时出现？一般的单纯复形不能只由边决定，但在同时满足并、交半分配律的有限格中可以。关键是把一个并不可约元同一个交不可约元配对：它们恰画出一道界线，解释该项何时能和其他项一起成为规范成分。

## 25.1　将并不可约元配给它能避开的最大元素

设 $L$ 是有限格，同时满足[上一章](24_join_semidistributivity_and_canonical_lower_cover_labels.md)的并半分配律和其对偶
$$
u\wedge v=u\wedge w
\quad\Longrightarrow\quad
u\wedge(v\vee w)=u\wedge v .
$$
这样的格称为**半分配格**。**交不可约元** $m$ 是在对偶格中并不可约的元素，等价于 $m\ne1$ 且恰有一个上覆盖 $m^\ast$；所有严格大于 $m$ 的元素都在 $m^\ast$ 以上。对并不可约元 $j$，用 $j_\ast$ 表示唯一的下覆盖。

**定理 25.1（κ 配对）。** 两个公式
$$
\kappa(j)=\max\{v:j\wedge v=j_\ast\},\qquad
\lambda(m)=\min\{u:m\vee u=m^\ast\}
\tag{25.1}
$$
分别定义并不可约元到交不可约元、交不可约元到并不可约元的互逆双射。若 $m=\kappa(j)$，则 $j\wedge m=j_\ast$、$j\vee m=m^\ast$。

**证明。** 对固定的 $j$，第一集合非空（含 $j_\ast$），由交半分配律，它对并封闭，有限性使其有最大元 $m$。$j\not\le m$。若 $v>m$，有 $j\wedge v\ge j_\ast$；它不可能仍等于 $j_\ast$，否则 $v$ 也在原集合中，比最大元还大。所以 $j\wedge v=j$，因为 $j_\ast$ 紧接在 $j$ 下方。于是每个 $v>m$ 都有 $v\ge m\vee j>m$，这说明 $m\vee j$ 是唯一上覆盖，$m$ 交不可约。对偶地，第二集合对交封闭有最小元 $j'$，且 $j'$ 并不可约、$(j')_\ast=m\wedge j'$。

对第一含义得到的 $m$，原 $j$ 满足 $m\vee j=m^\ast$，所以 $\lambda(m)\le j$。若严格小于，则 $\lambda(m)\le j_\ast\le m$，这会使 $m\vee\lambda(m)=m$，矛盾。故 $\lambda(\kappa(j))=j$。对从第二式得到的 $j'=\lambda(m)$，有 $j'\wedge m=(j')_\ast$，故 $\kappa(j')\ge m$。若严格大于，则 $\kappa(j')\ge m^\ast=m\vee j'\ge j'$，与 $j'\wedge\kappa(j')=(j')_\ast$ 矛盾。于是确为互逆。

## 25.2　通过 κ 恢复相应的下覆盖

**命题 25.2。** 若 $q\lessdot x$ 的规范并标签为 $j=\gamma(q,x)$，则
$$
q=x\wedge\kappa(j).
\tag{25.2}
$$
$x$ 的所有其他规范并项都在 $\kappa(j)$ 之下。

**证明。** 上一章的标签证明给 $j_\ast\le q$ 且 $j\not\le q$；由于 $j_\ast\lessdot j$，这意味着 $j\wedge q=j_\ast$。按最大性 $q\le\kappa(j)$，所以 $q\le x\wedge\kappa(j)$。但 $j\le x$ 且 $j\not\le\kappa(j)$，使右侧严格小于 $x$，下覆盖条件迫使等号。其他标签按上一章的计算全在 $q$ 下，故确实在 $\kappa(j)$ 下。

## 25.3　规范并复形只需要检查成对的边

**定理 25.3（兼容准则）。** 对一个由并不可约元组成的有限集合 $A$，它是 $\bigvee A$ 的规范并表示，当且仅当
$$
j\le\kappa(k)
\quad\text{对所有有序的一对不同元素 }j,k\in A .
\tag{25.3}
$$
因此规范并复形是旗复形：一组顶点构成面，当且仅当每个二元子集是边。

**证明。** 必要性由命题 25.2：给定 $k$，其他每个规范并项都在 $\kappa(k)$ 之下。证明充分性，记 $x=\bigvee A$。若 $A$ 为空结论显然。否则固定 $j\in A$，设 $m=\kappa(j)$、$q=x\wedge m$。其他成员都在 $m$ 下且在 $x$ 下，所以它们的并在 $q$ 下，因而 $q\vee j=x$。又因 $j\not\le m$，$q<x$；而 $j_\ast\le x,m$，所以 $j_\ast\le q$。

若 $q<y\le x$，则 $y\not\le m$，否则 $y\le x\wedge m=q$。此时 $j\wedge y\ge j_\ast$；若等于 $j_\ast$，则由 $\kappa(j)$ 的最大性又会推出 $y\le m$。故 $j\wedge y=j$，这使 $y$ 含 $q$ 和 $j$，因而 $y=x$。所以 $q$ 是下覆盖。它的标签 $\gamma(q,x)\le j$；若严格小于，则位于 $j_\ast\le q$ 下，不可能与 $q$ 并成 $x$。于是它恰是 $j$。对每个 $j$ 如此，$A$ 已包含在 $x$ 的全体规范标签中；而 $A$ 自身并成 $x$，由规范标签不可删性，二者必须相等。对二元集合，这个准则正是边的判据，故所有边相容便足以判整组是面。

式 (25.3) 一般不是单向关系：在五边形格中，$b$ 可以在 $\kappa(c)$ 下面，$c$ 却不必在 $\kappa(b)$ 下面。没有检查反方向，可能误把一个普通的不可删分解判成规范的。

## 25.4　把规范并逐项换成规范交

将上一章的规范并表示定义对偶化得到**规范交表示**，记 $\mathrm{Can}_\vee(x),\mathrm{Can}_\wedge(x)$ 为两个集合，空交取顶元。对偶的 (25.3) 表明，不同交不可约元 $m,n$ 能同属规范交表示的条件为 $m\ge\lambda(n)$，且对所有有序不同成员两两成立。因为 $\lambda=\kappa^{-1}$，所以把规范并表示 $A$ 的每个 $j$ 替换成 $\kappa(j)$ 会给一个规范交表示；反过来也成立。

**推论 25.4（逐项匹配得到置换）。** 定义
$$
\operatorname{Row}(x)=\bigwedge_{j\in\mathrm{Can}_\vee(x)}\kappa(j).
\tag{25.4}
$$
这是有限格元素上的一个双射。它的逆为 $y\mapsto\bigvee_{m\in\mathrm{Can}_\wedge(y)}\lambda(m)$。

**证明。** 由刚才的对偶准则，$\{\kappa(j):j\in\mathrm{Can}_\vee(x)\}$ 不只是 $\operatorname{Row}(x)$ 的交表示，也是它的规范交表示。应用候选逆映射时，逐项用 $\lambda$ 恰恢复所有原来的 $j$，取并就是 $x$。反方向从规范交出发同理。这里约定先并后交，把这一方向叫行旋转；也有资料用其逆作同名映射。

## 习题

<div data-mb-exercise="ch25-ex01">

在布尔格 $\mathcal P([n])$ 中求 $\kappa$，并计算每个元素的 $\operatorname{Row}$。用 (25.2) 核对一个由集合删点得到的下覆盖。

</div>

<div data-mb-exercise="ch25-ex02">

对上一章的五边形格 $N_5$，写出三个并不可约元的 $\kappa$ 值及规范并复形的边。说明 $(b,c)$ 为什么只满足一个方向的 (25.3)。

</div>

<div data-mb-exercise="ch25-ex03">

在有限偏序 $P$ 的下集格 $\mathcal J(P)$ 中，证明 $\kappa(\downarrow p)=P\setminus\uparrow p$，从而由相容准则重新识别规范并复形。再把 (25.4) 写成直接作用在下集上的公式。

</div>

<div data-mb-exercise="ch25-ex04">

设 $L_1,L_2$ 都是有限半分配格。对并不可约元 $(j,0_2)$，求它在积格中的 $\kappa$，并判断来自第一坐标的一个并不可约元与来自第二坐标的一个是否总相容。

</div>

<div data-mb-exercise="ch25-ex05">

求 $N_5$ 的 $\operatorname{Row}$ 置换的全部循环。说明为何既不能只看格的链长得出这些周期，也不能将普通的不可删表示 $\{b,c\}$ 代替规范并表示来算顶元的像。

</div>

[查看本章题解](SOLUTIONS.md#第二十五章)

## 延伸阅读

[Barnard 的规范并复形论文](https://arxiv.org/abs/1610.05137) 在有限并半分配格中进一步刻画何时该复形为旗复形。本章只需两条半分配律以及由此构造的 κ 配对，没有调用这个反方向的刻画。
