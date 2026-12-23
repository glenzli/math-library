# 第十六章　从每条典型截面读出整个乘积空间

在平面上画出可数条平行线，绝大多数竖线只撞到可数个点。但把一整条竖线加入例外集，也不会让整个平面上出现一个非空的开块。要把这两件事写成定理，量词必须有顺序：允许哪些横坐标例外，以及每个剩下的横坐标上还允许哪些纵坐标例外。本章把这种“对典型参数、对典型点”的判断写成严格的乘积公式，并进一步证明在 Borel 关系中，问某条截面是否余稀少，不会把参数集合推到 Borel 层级之外。

## 16.1　投影开稠密集时先限制纵坐标

设 $X,Y$ 是非空 Polish 空间，$A\subseteq X\times Y$。固定 $x\in X$ 的截面记作 $A_x=\{y:(x,y)\in A\}$。沿用[第六章](06_baire_property_and_generic_continuity.md)的约定：稀少（meagre）指可以被可数个闭无处稠密集覆盖，余稀少指补集稀少。一个集合有 Baire 性质，是指与某个开集的对称差稀少；这比 Borel 更宽，而所有 Borel 集都满足。若谈开子空间里的稀少性，始终用相对拓扑。

**定理 16.1（Kuratowski–Ulam）。** 如果 $A$ 在 $X\times Y$ 中稀少，则 $A_x$ 在 $Y$ 中稀少的那些 $x$ 构成 $X$ 的余稀少集。若 $A$ 有 Baire 性质，逆命题也成立。

**证明。** 先设 $A=F$ 闭且无处稠密。取 $Y$ 的可数非空开基 $\mathcal V$。对每个 $V\in\mathcal V$，设置
$$
U_V=\pi_X\bigl((X\times V)\setminus F\bigr).
$$
积空间的开集投影为开集：若某点有见证 $y$，取一块包含 $(x,y)$ 的积矩形，第一因子即为开邻域。$U_V$ 还稠密，因为若 $U\subseteq X$ 非空开，则 $U\times V$ 必遇到 $F$ 的补集。对于 $x\in\bigcap_{V\in\mathcal V}U_V$，每个基开集都有一个点不在 $F_x$ 中；因 $F_x$ 闭，所以它无处稠密。对任意稀少 $A$，取一列这样的 $F$ 覆盖它，再对覆盖编号和基开集编号作一次可数交，就得到所需的余稀少参数集。

反过来，设 $A$ 有 Baire 性质且不稀少。选开集 $O$ 使 $A\triangle O$ 稀少，则 $O$ 非空。取非空开矩形 $U\times V\subseteq O$，于是 $(U\times V)\setminus A$ 在这个矩形中稀少。前半个证明也适用于开子空间 $U,V$（它们有可数基，且为 Baire 空间），所以对 $U$ 中余稀少多的 $x$，有 $V\setminus A_x$ 在 $V$ 中稀少。若又假设全空间中余稀少多的 $x$ 的 $A_x$ 在 $Y$ 中稀少，则在 $U$ 中两类参数有交集，因为 $U$ 非空且为 Baire 空间。对这样的 $x$，$A_x\cap V$ 在 $V$ 中既稀少又余稀少，与 $V$ 本身不稀少矛盾。

对 $A$ 的补集应用定理，可得余稀少的双向结论：
$$
A\text{ 在 }X\times Y\text{ 中余稀少}
\quad\Longleftrightarrow\quad
\{x:A_x\text{ 在 }Y\text{ 中余稀少}\}
\text{ 在 }X\text{ 中余稀少},
$$
其中反向仍须 $A$ 有 Baire 性质。交换两个坐标同样成立。这不是“每个截面都小”：整条竖线 $\{x_0\}\times Y$ 当 $x_0$ 不是孤立点时就是稀少集，但 $A_{x_0}=Y$。定理的出处和更多截面例子见 [Tserunyan《Introduction to Descriptive Set Theory》§9.E](https://www.math.mcgill.ca/atserunyan/Teaching_notes/dst_lectures.pdf#page=1)，这里直接证明了 Polish 情形。

## 16.2　把“在某个开块余稀少”当成 Borel 操作

对非空开集 $V\subseteq Y$，定义参数集
$$
\begin{aligned}
\operatorname{Nm}_V(A)&=\{x:A_x\cap V\text{ 在 }V\text{ 中不稀少}\},\\
\operatorname{Cm}_V(A)&=\{x:A_x\cap V\text{ 在 }V\text{ 中余稀少}\}.
\end{aligned}
$$
使用同一套可数基 $\mathcal V$，其中所有基开集非空。如果截面 $A_x$ 有 Baire 性质，那么
$$
\operatorname{Cm}_V(A)
=\bigcap_{\substack{W\in\mathcal V\\ W\subseteq V}}
\operatorname{Nm}_W(A)
\tag{16.1}
$$
在该参数 $x$ 上成立。确实，余稀少限制到开子空间仍余稀少，而非空 Baire 开集中的余稀少集不稀少。反过来，若 $A_x\cap V$ 不是余稀少，则补集在 $V$ 中不稀少且有 Baire 性质，于是它在 $V$ 的某个非空开块中余稀少：取一个与它仅有稀少差别的非空开近似即可。缩小到某个基开集 $W$ 后，$A_x\cap W$ 稀少，与右侧要求矛盾。不能把右边简化成仅检查 $V$ 自身不稀少，例如 $V=(0,1)$ 中的 $(0,\tfrac12)$ 就不是余稀少集。

**命题 16.2（Borel 范畴量词）。** 若 $A$ 为积空间中的 Borel 集，则对每个非空开集 $V$，$\operatorname{Nm}_V(A)$ 与 $\operatorname{Cm}_V(A)$ 都是 $X$ 中的 Borel 集。

**证明。** 首先，每条 $A_x$ 都是 Borel 集，因为 $y\mapsto(x,y)$ 连续，所以 (16.1) 可对所有参数使用。考虑使每个 $\operatorname{Nm}_V(A)$ 都为 Borel 的那些 Borel 集 $A$。若 $A$ 开，则 $A_x\cap V$ 自身开，不稀少等价于非空。故 $\operatorname{Nm}_V(A)=\pi_X(A\cap(X\times V))$ 是开集。若 $A=\bigcup_j A_j$，则
$$
\operatorname{Nm}_V(A)=\bigcup_j\operatorname{Nm}_V(A_j).
$$
一方向用稀少性在取子集下封闭，另一方向用它在取可数并下封闭。对补集，有
$$
\operatorname{Nm}_V((X\times Y)\setminus A)=X\setminus \operatorname{Cm}_V(A),
$$
而 $\operatorname{Cm}_V(A)$ 已由 (16.1) 写成可数交。这样一来，考虑的集合类包含开集并且对可数并及补封闭，故包含全体 Borel 集。再用一次 (16.1) 即给出余稀少量词的 Borel 性。

## 16.3　把范畴量词用在关系上

取 $X=Y=\mathbb R$、$A=\{(x,y):y>x\}$。对 $V=(0,1)$，$A_x\cap V$ 是开集，非空恰当 $x<1$；它余稀少恰当 $x\le0$。事实上，若 $0<x<1$，补集包含非空开区间 $(0,x)$，而若 $x\ge1$，该截面是空集。因此
$$
\operatorname{Nm}_{(0,1)}(A)=(-\infty,1),\qquad
\operatorname{Cm}_{(0,1)}(A)=(-\infty,0].
$$
即使 $A$ 开，余稀少量词也未必给开集，开集投影的论证只适用于「非空开截面」。

另一用途是从等价类的大小回到整个关系。若 $X$ 没有孤立点，Borel 等价关系 $E\subseteq X^2$ 的每个等价类若至多可数，则这些截面都稀少：每个单点闭且无内部。定理 16.1 因而给 $E$ 在 $X^2$ 中稀少。这里说的是关系在乘积中的拓扑大小，而不是说等价类有 Borel 编号；[第十四章](14_borel_reducibility_and_tail_nonsmoothness.md)的尾等价正是反例。下一章将用乘积关系的稀少性找到一批彼此不等价的点，且不假装这批点碰到了所有等价类。

## 习题

[查看本章题解](SOLUTIONS.md#第十六章)

<div data-mb-exercise="ch16-ex01">

**练习 16.1。** 取 $X=\mathbb R$，$Y$ 为任意非空 Polish 空间，$A=\{0\}\times Y$。求哪些参数的截面不稀少，并证明 $A$ 本身无处稠密。若改取 $X$ 为只含一个孤立点的空间，结论哪里改变？

</div>

<div data-mb-exercise="ch16-ex02">

**练习 16.2。** 构造一个 Borel 函数 $f:\mathbb R\to\mathbb R$，使其图像在平面中既稠密又稀少。提示：可用两两不交的稠密可数集 $j\sqrt2+\mathbb Q$，分别让它们映到一列稠密的目标值。

</div>

<div data-mb-exercise="ch16-ex03">

**练习 16.3。** 设 $A=\{(x,y)\in\mathbb R^2:y\ne x\}$。对 $V=(0,1)$，分别求 $\operatorname{Nm}_V(A)$、$\operatorname{Cm}_V(A)$，再求参数集 $\{x:A_x\cap V=V\}$。说明「余稀少」与「处处成立」在这个例子中的区别。

</div>

<div data-mb-exercise="ch16-ex04">

**练习 16.4。** 若 $A\subseteq X\times Y$ 有 Baire 性质，$U,V$ 为非空开集，证明「对 $U$ 中余稀少多的 $x$，$A_x\cap V$ 余稀少」等价于「对 $V$ 中余稀少多的 $y$，$\{x\in U:(x,y)\in A\}$ 余稀少」。说明两句话分别在哪里取相对拓扑。

</div>

<div data-mb-exercise="ch16-ex05">

**练习 16.5。** 设 $A$ 在 $X\times Y$ 中余稀少。找出单个 $G_\delta$ 集 $G\subseteq A$，使对 $X$ 中余稀少多的 $x$，$G_x$ 是稠密 $G_\delta$。说明为何不能在一般情形要求这里覆盖所有 $x$。

</div>
