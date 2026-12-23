# 第十四章　两条开路各有证据，为什么不能当成普通的同时发生

从原点到远处要穿过一条边。如果这条边一关，两端立刻失去联系，那么它打开时做的事可以拆成两段：原点先走到边的一端，另一端再走到远处。关键是这两段各有一套开边证据，不能共用一条已经走过的边。把这种「各自找得到证据」与普通的共同发生分开，就能把一条连通概率的导数化成两个连通项的乘积。最后把目标位置全部加起来，我们会得到簇大小期望在临界点附近至少增长多快，以及教材前面的盒子衰减判据为何还能证明它在临界本身发散。

## 14.1　同在一个配置里，不等于见证不相交

固定有限边集 $E$。配置是 $\omega\in\{0,1\}^E$，独立边的开概率可以各不相同。对递增事件 $A$，若把 $W\subset E$ 的边都强制打开就保证 $A$，称 $W$ 为 $A$ 的开边见证。发生时总能取整个开边集作为一个见证。记 $A\circ B$ 为存在两个分别见证 $A,B$ 的开边集合，且彼此不相交。比如 $u\leftrightarrow v$ 的见证是一条全开路径；这里的「不相交」指边不重叠，允许共享顶点。

**定理 14.1（递增事件的 BK 不等式）。** 在有限独立 Bernoulli 边模型中，若 $A,B$ 递增，则
$$
\mathbb P(A\circ B)\le \mathbb P(A)\mathbb P(B).
\tag{14.1}
$$

**证明。** 先证所有开概率均不超过 $1/2$ 的情形。边集为空时显然；对边数归纳，抽出最后一条边，其开概率为 $p\le1/2$。固定最后一条边为 $j\in\{0,1\}$，将 $A,B$ 限制到剩余边，得到递增事件 $A_j,B_j$，且 $A_0\subseteq A_1,B_0\subseteq B_1$。令 $C=A\circ B$。在最后一条边关闭的切片里，任何开边见证都不使用它，所以 $C_0=A_0\circ B_0$。在它打开的切片里，这条边最多给其中一份见证使用；反过来，任何 $A_1\circ B_0$ 的见证都可以把最后一条边加给 $A$ 的那一份。因此
$$
C_1=(A_1\circ B_0)\cup(A_0\circ B_1),\qquad
C_0\subseteq (A_1\circ B_0)\cap(A_0\circ B_1).
$$
用剩余边的乘积测度，被并去的交集至少有 $C_0$ 的概率。写 $a_j=\mathbb P(A_j)$、$b_j=\mathbb P(B_j)$，由 $1-2p\ge0$ 和归纳假设，
$$
\begin{aligned}
\mathbb P(C)
&\le (1-2p)\mathbb P(C_0)
       +p\mathbb P(A_1\circ B_0)+p\mathbb P(A_0\circ B_1)\\
&\le (1-2p)a_0b_0+pa_1b_0+pa_0b_1\\
&\le [(1-p)a_0+pa_1][(1-p)b_0+pb_1].
\end{aligned}
$$
最后一行与前一行相差 $p^2(a_1-a_0)(b_1-b_0)\ge0$，完成归纳。

若某边开概率 $r\in(1/2,1)$，把它换成 $k$ 个独立子开关的「至少一个开」，取 $q=1-(1-r)^{1/k}\le1/2$ 作为每个子开关的概率。各原边分别用不重叠的开关组，映回后的边仍独立且保持原率。原配置中两份互不重叠的开边见证，在子开关空间里仍有两份互不重叠的见证：为每条被用到的原边任选一个已经打开的子开关即可。将低概率版本用于两个事件的原像即得 (14.1)。开率等于 $1$ 时，由有限概率关于各开率的连续性得到。

若有多份递增事件同时拥有两两无共同边的见证，可以逐次用 (14.1)：前几份见证的并集见证它们的不交发生，且该事件仍递增。对格点上的有限条连接要求，可以先在越来越大的有限盒内找开路径；每组见证总是有限的，再取盒的单调极限即可用同一乘积界。原始结果见 [van den Berg 与 Kesten（1985）](https://doi.org/10.2307/3213860)。

[第四章](04_pivotal_edges_and_positive_association.md)的 Harris 正关联是对 $A\cap B$ 给下界；BK 对更小的事件 $A\circ B$ 给上界。两份路径即使本来能在同一配置里分别找到，也可能只能共用某条通道，因而不属于后一个事件。

## 14.2　把关键边两端分开计算

在 $\mathbb Z^d$ 最近邻独立边渗流中，记 $\Delta=2d$，$\tau_p(x,y)=\mathbb P_p(x\leftrightarrow y)$，以及
$$
\chi(p)=\mathbb E_p|C(0)|=\sum_y\tau_p(0,y).
$$
最后的等式由对簇大小的非负和取期望得到。对有限盒 $\Lambda$，记 $\tau_{p,\Lambda}$ 为把路径限制在盒内的连接率，$\chi_\Lambda(p)=\sum_{y\in\Lambda}\tau_{p,\Lambda}(0,y)$；假设 $0\in\Lambda$。

**命题 14.2（易感性的微分上界）。** 在 $0<p<p_c$，$\chi$ 局部 Lipschitz，且几乎处处满足
$$
0\le\chi'(p)\le \Delta\,\chi(p)^2.
\tag{14.2}
$$

**证明。** 用 Russo 公式，对每个目标 $y\in\Lambda$，连接率的导数是各边成为关键边的概率之和。事件「边 $e=\{u,v\}$ 关键」只由剩余边决定。将该边置为闭，若它关键，打开后某条从 $0$ 到 $y$ 的简单路径会使用它，去掉该边余下的两段路径分别连 $0$ 到 $u$ 与 $v$ 到 $y$，或是相反方向。两个路径在删去 $e$ 的图上有不相交开边见证。由 (14.1) 和在盒与全图之间的单调性，
$$
\mathbb P_p(e\text{ 对 }0\leftrightarrow_\Lambda y\text{ 关键})
\le\tau_p(0,u)\tau_p(v,y)+\tau_p(0,v)\tau_p(u,y).
$$
对边、点求和；每一项可以视为有向边 $u\to v$ 的一项。在全格点，$\sum_y\tau_p(v,y)=\chi(p)$ 由平移不变性成立，且从各 $u$ 至多有 $\Delta$ 个邻点，故 $0\le\chi_\Lambda'(p)\le\Delta\,\chi(p)^2$。由[第七章](07_russo_boundary_clusters_and_sharp_threshold.md)的亚临界盒子衰减，$\chi(q)<\infty$ 对每个 $q<p_c$ 成立。先在任意 $[p,q]\subset[0,p_c)$ 积分再令盒增大，得到
$$
0\le\chi(q)-\chi(p)\le \Delta\int_p^q\chi(s)^2\,ds.
$$
以 $\chi(q)$ 上界被积函数，说明 $\chi$ 在任一这样的紧区间 Lipschitz，从而连续且几乎处处可微；在导数存在处让区间缩小，得到 (14.2)。

## 14.3　从临界端把积分倒回来

**定理 14.3（临界发散与逆线性下界）。** 对 $\mathbb Z^d$ 最近邻边渗流，$\chi(p_c)=\infty$，且
$$
\chi(p)\ \ge\ \frac{1}{\Delta(p_c-p)}\qquad (0\le p<p_c).
\tag{14.3}
$$

**证明。** 当 $p_c=1$ 时，临界配置全开，故 $\chi(1)=\infty$。若 $p_c<1$ 而 $\chi(p_c)$ 有限，取越来越大的盒 $\Lambda_L$。用[第六章](06_finite_set_exploration_and_exponential_decay.md)的量
$$
\varphi_{p_c}(\Lambda_L)
\le p_c\Delta\sum_{x\in\partial^{\rm in}\Lambda_L}\tau_{p_c}(0,x)\ \longrightarrow0,
$$
其中 $\partial^{\rm in}\Lambda_L$ 是有边出盒的内层顶点。因为这些边界点向无穷退去，右侧是可和级数的一段尾和。于是有固定的有限盒使 $\varphi_{p_c}<1$，连续性给稍大于 $p_c$ 时仍有该见证，按第六章的指数衰减判据不可能出现无穷簇，与临界值定义矛盾。

对连通概率先限制到一个有限盒，所得概率是连续多项式；取 $p\uparrow p_c$，这些有限盒事件都达到其临界概率，再增大盒。由单调收敛，对任意目标点 $\tau_p(0,y)\uparrow\tau_{p_c}(0,y)$，所以 $\chi(p)\uparrow\infty$。由 (14.2)，局部绝对连续的 $1/\chi(p)$ 的导数至少是 $-\Delta$。从 $p$ 积分到 $q<p_c$，然后使 $q\uparrow p_c$，端点 $1/\chi(q)\to0$，得到 $1/\chi(p)\le \Delta(p_c-p)$。$p=0$ 可从右侧取极限或用同一积分式。

(14.3) 只给最慢增长速度的一个下界，既不说明所有维度有同一临界指数，也不判定临界点上是否有无穷簇（二维的判定见[第十三章](13_rsw_annuli_and_critical_nonpercolation.md)）。[下一章](15_tree_diagrams_and_exponential_cluster_volume.md)把两段不重叠开路扩展成多段树图，进而估计整个有限簇的体积尾部。

## 习题

[查看本章题解](SOLUTIONS.md#第十四章)

<div data-mb-exercise="ch14-ex01">

**练习 14.1。** 两条独立边的开率均为 $p\in(0,1)$。先令 $A,B$ 都是第一条边开，再令 $B$ 改为第二条边开。分别求共同发生、不交发生和概率乘积，比较 Harris 与 BK 的适用对象。

</div>

<div data-mb-exercise="ch14-ex02">

**练习 14.2。** 图为三个顶点 $0,1,2$ 的直线路径，边开率均为 $p$。列出连接 $0\leftrightarrow2$ 时每条边的关键边概率，并验证用删去该边的图计算的 BK 乘积在这个例子里取等。

</div>

<div data-mb-exercise="ch14-ex03">

**练习 14.3。** 对一维格点算出 $\chi(p)$，并比较它的发散速度与 (14.3) 的下界。直接检验 $p<1$ 时微分界 (14.2)。

</div>

<div data-mb-exercise="ch14-ex04">

**练习 14.4。** 设在某个 $p_0<1$ 已知 $\sum_y\tau_{p_0}(0,y)<\infty$。不用先判定临界簇是否存在，证明存在 $\varepsilon>0$ 使 $p_0+\varepsilon<p_c$。

</div>

<div data-mb-exercise="ch14-ex05">

**练习 14.5。** 把 (14.2) 从 $0$ 积到 $p$（取 $p<p_c$ 且 $p<1/\Delta$）。写出 $\chi(p)$ 的上界，并说明为何这个计算没有给临界附近的上界。

</div>
