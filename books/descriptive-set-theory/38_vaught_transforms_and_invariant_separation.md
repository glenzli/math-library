# 第三十八章　要沿轨道读一个集合，遇见一次还是遇见很多次

如果从点 $x$ 出发，只问有没有一个群元把它送进给定集合，得到的是那个集合的整条轨道饱和。即使原来的集合闭，饱和也可能不是 Borel。可以改问：在指定的群元开集里，把 $x$ 送进去的群元是否不稀少，或是否余稀少？这两种范畴量词和变换参数的方式配合得更好，甚至能把普通的 Borel 分隔集变成不变分隔集。

## 38.1 固定点，在群元那一侧量大小

设 Polish 群 $G$ 连续左作用在 Polish 空间 $X$。给定 Borel 集 $A\subseteq X$ 与非空开集 $U\subseteq G$，定义 Vaught 变换
$$
 \begin{aligned}
 A^{\Delta U}&=\{x\in X:\{g\in U:gx\in A\}\text{ 在 }U\text{ 中不稀少}\},\\
 A^{*U}&=\{x\in X:\{g\in U:gx\in A\}\text{ 在 }U\text{ 中余稀少}\}.
 \end{aligned}
 \tag{38.1}
$$
这里每次都先固定 $x$，只让 $g$ 在 $U$ 内变化，稀少性和余稀少性也在 $U$ 自身的拓扑中判断。群中开集是 Baire 空间，所以余稀少比不稀少强。两个条件一般都比「至少有一个 $g$」强。

**命题 38.1。** 两种变换把 Borel 集送到 Borel 集。令 $\mathcal V$ 是由非空开集组成的固定可数基，则
$$
 \begin{aligned}
 (\textstyle\bigcup_n A_n)^{\Delta U}&=\bigcup_n A_n^{\Delta U},\\
 (X\setminus A)^{\Delta U}&=X\setminus A^{*U},\\
 A^{*U}&=\bigcap_{\substack{V\in\mathcal V\\ V\subseteq U}}A^{\Delta V}.
 \end{aligned}
 \tag{38.2}
$$

**证明。** 第一式逐个固定 $x$，用可数个稀少集的并仍稀少；第二式用在开集 $U$ 中取补。对第三式，若命中截面在 $U$ 中余稀少，则在每个非空开 $V\subseteq U$ 中也余稀少、因而不稀少。若它并不余稀少，由于它是 Borel 截面，有 Baire 性质，其补就会在某个非空基开集 $V\subseteq U$ 中余稀少；原截面在这块便稀少，违反右边对应条件。

若 $A$ 开，则在固定 $x$ 下，$\{g\in U:gx\in A\}$ 相对开。它不稀少就等价于非空，所以 $A^{\Delta U}=\bigcup_{g\in U}g^{-1}A$ 开。于是“对所有非空开 $U$，$A^{\Delta U}$ 均 Borel”这一性质包含开集，并由 (38.2) 保持于补和可数并，故覆盖全部 Borel 集。第三式再给 $A^{*U}$ 的 Borel 性。$\square$

## 38.2 候选群元需要右移，不是左移

用 $h^{-1}D$ 表示集合 $D$ 在自同胚 $x\mapsto hx$ 下的原像。对任一固定 $h\in G$，
$$
 h^{-1}(A^{\Delta U})=A^{\Delta(Uh)},\qquad
 h^{-1}(A^{*U})=A^{*(Uh)} .
 \tag{38.3}
$$
固定 $x$ 比较两个截面时，$g(hx)=(gh)x$。因此从 $U$ 送到 $Uh$ 的是群元变量 $g\mapsto gh$；它为同胚，保持这一侧的稀少性。这也直接说明，在 $U=G$ 的时候两个变换都产出群不变集。若 $A$ 本身不变，每条轨道上命中条件恒为真或恒为假，两种变换都返回 $A$。

**定理 38.2（不变解析分隔）。** 若 $A,B\subseteq X$ 是不交的群不变解析集，则有群不变 Borel 集 $D$ 满足 $A\subseteq D$ 且 $D\cap B=\varnothing$。

**证明。** 先用[第四章](04_analytic_separation_and_souslin.md)的解析分隔定理取普通 Borel 分隔集 $C$，并令 $D=C^{\Delta G}$。由命题 38.1 与 (38.3)，$D$ 是不变 Borel 集。若 $x\in A$，整个轨道在 $A\subseteq C$ 内，所以命中截面是整个非稀少空间 $G$，故 $x\in D$。若 $x\in B$，轨道在 $B$ 内，与 $C$ 不交，故命中截面为空，$x\notin D$。$\square$

## 38.3 普通饱和为什么不能替代范畴变换

取 $G=\mathbb Z^{\mathbb N}$ 的积群，它作为空间与 Baire 空间 $\mathbb N^{\mathbb N}$ 同胚（逐坐标重编号）。取一个闭集 $C\subseteq\mathbb N^{\mathbb N}\times G$，使第一坐标投影 $P$ 不 Borel；[第三章](03_analytic_sets_and_universal_projection.md)给出这样的闭投影。令 $G$ 在 $X=\mathbb N^{\mathbb N}\times G$ 上只平移第二坐标：$g\cdot(x,h)=(x,g+h)$。则 $C$ 的普通轨道饱和恰为 $P\times G$，因为一个非空截面里的任一点经过平移可以到达固定第一坐标的整条轨道。它不 Borel，否则用连续映射 $x\mapsto(x,0)$ 取原像就会使 $P$ Borel。相比之下，$C^{\Delta G}$ 由命题 38.1 一定 Borel。这是两个不同的运算，虽都输出不变集合，但并不是同一份轨道信息。

## 习题

<div data-mb-exercise="ch38-ex01">

**38.1** 若 $G$ 取可数离散拓扑，证明对任一非空 $U\subseteq G$，$\Delta U$ 退化为存在群元命中，$*U$ 退化为所有群元命中。解释这为什么不与 §38.3 的反例冲突。

</div>

<div data-mb-exercise="ch38-ex02">

**38.2** 让 $(\mathbb R,+)$ 以平移作用在实数轴上。取 $U=(-1,1)$、$A=[0,\infty)$，求 $A^{\Delta U}$ 与 $A^{*U}$。写清哪个端点能取到、哪个不能。

</div>

<div data-mb-exercise="ch38-ex03">

**38.3** 仍用实数平移与 $U=(-1,1)$，令 $A=(0,\infty)$、$B=(-\infty,0)$。在 $x=0$ 处分别检验 $\Delta U$ 是否保二元交、$*U$ 是否保二元并。对应的正向保并与保交律为何仍然成立？

</div>

<div data-mb-exercise="ch38-ex04">

**38.4** 用定理 38.2 证明，可数个两两不交的不变解析集，可以被可数个两两不交的不变 Borel 集分别包含。先考虑固定其中一项时，应该把哪些集合放在分隔的另一侧。

</div>

<div data-mb-exercise="ch38-ex05">

**38.5** 在有限非交换群 $S_3$ 左作用于自身的例子中，取 $U=\{(12)\}$、$h=(23)$、$A=\{e\}$。计算 $h^{-1}(A^{\Delta U})$、$A^{\Delta(Uh)}$ 和 $A^{\Delta(hU)}$，以验证 (38.3) 的平移方向。排列按从右向左复合。

</div>

[查看本章题解](SOLUTIONS.md#第三十八章)
