# 第十八章　有限分配格的商，究竟删去了哪些判断

四级流程只允许从低向高推进。若把中间两个相邻级别合并，还可以问“是否达到某个级别”，只是其中一条门槛已经失效。一般的有限分配格不是一条链，但第六章把每个状态写成一组已达到的条件。现在要反过来证明：只要合并不破坏并、交，所做的事就一定等于忘记某些条件，没有其他暗中发生的合并。

## 18.1　什么叫合并以后还能算并和交

格 $L$ 上的一个**同余** $\theta$ 是等价关系，且从 $a\equiv_\theta a'$ 和 $b\equiv_\theta b'$ 可推出
$$
a\vee b\equiv_\theta a'\vee b',\qquad
a\wedge b\equiv_\theta a'\wedge b'.
$$
于是可以直接在等价类上做并和交，给出商格 $L/\theta$；它的序由 $[a]\le[b]$ 当且仅当 $[a]\wedge[b]=[a]$ 确定。若 $L$ 有界且分配，那些性质由相应的运算恒等式传给商。一个格同态的核（像相同的配对）是同余；反过来，取类映射 $a\mapsto[a]$ 的核正是原同余。用包含排序同余：$\theta\subseteq\eta$ 表示 $\eta$ 合并了至少同样多的配对。

[第六章](06_distributive_lattices_and_finite_downsets.md)说明任何有限分配格都同构于有限偏序 $P$ 的下闭集格 $\mathcal D(P)$；并是集合并、交是集合交。对任意子集 $D\subseteq P$，将其视为删去的判断，令 $S=P\setminus D$ 带诱导序。限制映射
$$
\rho_D:\mathcal D(P)\longrightarrow\mathcal D(S),\quad I\longmapsto I\cap S
\tag{18.1}
$$
保持并、交和两界，且满射：若 $J$ 在 $S$ 中下闭，则它在 $P$ 中的下闭包满足 $\downarrow_P J\cap S=J$。其核记为 $\theta_D$；两状态等价恰在仍保留的每一项判断上给出相同结果。不需要 $S$ 本身在 $P$ 中下闭。

## 18.2　检查每个只加一项的转变

若下闭集 $I$ 被 $J$ 覆盖，记 $I\lessdot J$，则 $J\setminus I$ 恰有一个点：从差集取一个极小点 $p$，$I\cup\{p\}$ 已下闭，故覆盖迫使它等于 $J$。反过来，只差一项也就显然没有中间元素。

**定理 18.1（有限分配格同余的删点刻画）。** 每个 $\mathcal D(P)$ 的同余恰为某个 $\theta_D$。子集 $D$ 唯一，且
$$
D=\{p\in P:\downarrow p\setminus\{p\}\equiv_\theta\downarrow p\}.
\tag{18.2}
$$
同余格 $\operatorname{Con}(\mathcal D(P))$ 按包含关系与幂集 $\mathcal P(P)$ 同构；因此同余的交、并分别对应删点集的交、并，商格是 $\mathcal D(P\setminus D)$。

**证明。** 先给定 $\theta$，按 (18.2) 定义 $D$。对任一覆盖 $I\lessdot I\cup\{p\}$，有 $\downarrow p\setminus\{p\}\subseteq I$。若规范覆盖 $\downarrow p\setminus\{p\}\lessdot\downarrow p$ 被合并，将两边同时并上 $I$，便合并了眼前的覆盖。若眼前覆盖被合并，同时交上 $\downarrow p$，正好得到规范覆盖。这说明能否合并只取决于本次新增的点 $p$，不取决于背景里还有哪些点。

若 $I\equiv_\theta J$，由并交兼容，$I\cap J\equiv_\theta I\cup J$。同余类是序凸的：若 $a\le b\le c$ 且 $a\equiv_\theta c$，两者同交 $b$ 得 $a\equiv_\theta b$。所以从 $I\cap J$ 逐点加到 $I\cup J$ 的每一个覆盖都被合并，差集 $I\triangle J$ 中的点都在 $D$。反过来，若 $I\triangle J\subseteq D$，同一条逐点增加的链上每一步都被合并，由传递性 $I\cap J\equiv_\theta I\cup J$，再由类的序凸性得 $I\equiv_\theta J$。这与 $\rho_D(I)=\rho_D(J)$ 等价，故 $\theta=\theta_D$。

对 $\theta_D$ 的规范覆盖做检查，恰好识别 $D$ 中的点，故 $D$ 唯一，而且 $\theta_D\subseteq\theta_{D'}$ 当且仅当 $D\subseteq D'$。这给出幂集的格同构。最后，同余类映到共同的限制下闭集，因 (18.1) 满射且同类条件恰是限制相同，给出商格同构。

## 18.3　一对状态能不能生成想要的全部合并

记 $\operatorname{con}(I,J)$ 为包含配对 $(I,J)$ 的最小同余，称为**主同余**；它存在，因为同余关系的任意交仍是同余。由定理 18.1，任何包含这对状态的同余必须且只须删掉 $I\triangle J$ 中的所有点，所以
$$
\operatorname{con}(I,J)=\theta_{I\triangle J}.
\tag{18.3}
$$

**命题 18.2（主同余的判据）。** $\theta_D$ 是主同余，当且仅当 $D$ 在 $P$ 中序凸：若 $p,q\in D$ 且 $p\le r\le q$，则 $r\in D$。此时可用一对可比较的下闭集生成它。

**证明。** 若 $D=I\triangle J$，来自 $I\setminus J$ 和 $J\setminus I$ 的两点不能可比：若其中较大点在某个下闭集，较小点也必在同一个下闭集，矛盾。故可比较的两个端点都属于同一侧。不妨取 $p,q\in I\setminus J$；若 $p\le r\le q$，由 $q\in I$ 可知 $r\in I$，而 $r\in J$ 会推出 $p\in J$。故 $r\in D$。另一侧同理。反过来，若 $D$ 序凸，令 $V=\downarrow_P D$、$U=V\setminus D$。$U$ 下闭：若 $y\le x\in U$，取 $d\in D$ 使 $x\le d$；若 $y\in D$，序凸性将迫使 $x\in D$。因此 $y\in U$。所以 $U\subseteq V$ 都是下闭集，$V\setminus U=D$，用 (18.3) 即得 $\theta_D=\operatorname{con}(U,V)$。

例如在 $p_1<p_2<p_3$ 的链上，删掉 $p_1,p_3$ 而保留 $p_2$ 确实定义一个商；但这两个删点间隔着一个留下的点，所以不存在一对状态可以单独生成它。每一个单点删除都是主同余，得到两个主同余的并不是主同余的最小例子。对无限分配格，简单的“删任意子集”会多算：[下一章](19_priestley_closed_subspaces_and_principal_congruences.md)说明何时被保留的判断必须带上极限点。

## 习题

<div data-mb-exercise="ch18-ex01">

**习题 18.1。** 在五元链 $c_0<c_1<c_2<c_3<c_4$ 中，找同时认同 $c_0,c_1$ 和 $c_2,c_3$ 的最小同余，并给出商。再求 $n$ 元链上共有多少个同余，其商恰有 $k$ 个元素（$1\le k\le n$）。

</div>

<div data-mb-exercise="ch18-ex02">

**习题 18.2。** 取偏序 $P=\{p,q,r\}$，其中 $p<r,\ q<r,\ p,q$ 不可比。列出 $\mathcal D(P)$ 的全部元素，删去 $q$ 后写出每个同余类及商格。

</div>

<div data-mb-exercise="ch18-ex03">

**习题 18.3。** 令 $P$ 由一条链 $a<b<d$ 和独立点 $c$ 组成，$I=\{a,b\}$、$J=\{c\}$。求 $\operatorname{con}(I,J)$ 的删点集和商，另找一对可比较的下闭集生成同一同余。

</div>

<div data-mb-exercise="ch18-ex04">

**习题 18.4。** 在链 $p_1<p_2<p_3<p_4<p_5$ 上，取 $D_1=\{p_1,p_2\}$、$D_2=\{p_4,p_5\}$。说明 $\theta_{D_1},\theta_{D_2}$ 都是主同余；求它们在同余格中的交和并，判断两个结果是否为主同余。

</div>

<div data-mb-exercise="ch18-ex05">

**习题 18.5。** $P$ 是不相交的两条链，一条有 $m$ 点，另一条有 $n$ 点。问有多少个同余在第一条链恰保留 $r$ 个点、第二条恰保留 $s$ 个点；证明每个此类商同构于一个怎样的链积。也考虑 $r=0$ 或 $s=0$ 的情形。

</div>

[本章习题解答](SOLUTIONS.md#第十八章)
