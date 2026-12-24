# 第一百一十章　集合的边界与积空间：从两个方向接近的点如何计算

边界既可能由一条普通曲线组成，也可能占满整个空间。理解边界需要同时考察一个点的每个邻域能否碰到集合与它的补集。本章从这个基础刻画出发，建立有限并、交、子空间与积空间中的边界计算公式，并利用上一章的闭包和内部交换关系推导连续映射原像的边界判据。最后以可数积说明有限维熟悉的“逐坐标内部”公式在哪一步开始失效。

## 110.1 边界等价于双侧接近

固定拓扑空间 $X$，对任意 $A\subseteq X$ 定义边界
$$
\partial_X A=\operatorname{cl}_X A\setminus\operatorname{int}_X A.
$$
由闭包和内部互补关系也有
$$
\partial_X A=\operatorname{cl}_X A\cap\operatorname{cl}_X(X\setminus A).
\tag{110.1}
$$
因此边界总为闭集，且 $\partial_X A=\partial_X(X\setminus A)$。用邻域语言，$x\in\partial_X A$ 当且仅当 $x$ 的每个开邻域都同时与 $A$ 和 $X\setminus A$ 相交。注意边界的点不一定属于 $A$，也不要求 $A$ 或补集开。

**命题 110.1（边界的基础恒等式）。** 对 $A\subseteq X$，

1. $\operatorname{cl}_X A=A\cup\partial_X A$；
2. $\operatorname{int}_X A=A\setminus\partial_X A$；
3. $\partial_X A=\varnothing$ 当且仅当 $A$ 为开闭集。

**证明。** 由 $\operatorname{int}_X A\subseteq A\subseteq\operatorname{cl}_X A$，闭包中不属于 $A$ 的点必不在内部中，于是属于边界；这给第一式。对 $A$ 中的点而言，若不属于边界，则既然它属于闭包，只能属于内部，得第二式。若边界空，以上两个式子给 $A=\operatorname{cl}_XA=\operatorname{int}_X A$，故既开又闭；反向显然。$\square$

若 $A$ 是开集，其边界与 $A$ 不交；若 $A$ 是闭集，其边界包含于 $A$。在这两种情形下，边界实际上无处稠密：对于闭集 $A$，$\partial_X A=A\setminus\operatorname{int}_X A$ 中不可能包含非空开集，因为任何包含在 $A$ 内的开集都在 $\operatorname{int}_X A$ 内，而边界本身闭，因此无处稠密。开集情形可对其闭补集应用同一结论。

一般集合则不一定如此。例如在通常实直线中，$\mathbb Q$ 和 $\mathbb R\setminus\mathbb Q$ 都稠密，故 $\partial_{\mathbb R}\mathbb Q=\mathbb R$，其内部非空，也不是无处稠密集。同时 $\partial_{\mathbb R}(\partial_{\mathbb R}\mathbb Q)=\partial_{\mathbb R}\mathbb R=\varnothing$，所以边界运算不像闭包或内部那样幂等。

## 110.2 有限并交的边界只有包含关系

**命题 110.2（有限并交的边界界）。** 对任意两个子集 $A,B\subseteq X$，有
$$
\partial_X(A\cup B)\subseteq\partial_X A\cup\partial_X B,\qquad
\partial_X(A\cap B)\subseteq\partial_X A\cup\partial_X B.
$$

**证明。** 若 $x\notin\partial_X A$，由 (110.1) 可知 $x$ 有一个开邻域完全包含在 $A$ 内，或完全包含在 $X\setminus A$ 内（至少一个）。若 $x$ 也不在 $\partial_X B$ 中，则同样可以找到一个对 $B$ 的开邻域。取两个邻域的交 $U$。在整个 $U$ 内，是否属于 $A$ 的答案是一致的，是否属于 $B$ 的答案也一致。因此是否属于 $A\cup B$ 和是否属于 $A\cap B$ 的答案都一致，即 $U$ 分别全在这两个集合内或全在其补内。故 $x$ 既不在并的边界中，也不在交的边界中。取补集即得结论。$\square$

归纳得到任意有限族的并和交都有类似包含。它们一般不是等式：在 $\mathbb R$ 中取 $A=(-\infty,0)$、$B=[0,\infty)$。每个边界都是 $\{0\}$，但 $A\cup B=\mathbb R$ 且 $A\cap B=\varnothing$，两者都无边界。这是因为两个块的边界可能在整体运算中完全消失。

无穷并版包含甚至可能失效。例如 $A_n=\{1/n\}$ 在 $\mathbb R$ 中边界恰为自身，且 $A=\bigcup_{n\ge1}A_n$ 的边界包含零（任意零的开邻域遇到某个 $1/n$，也包含不属于 $A$ 的点）。但是零不属于 $\bigcup_n\partial_{\mathbb R}A_n$。所以无穷多块边界新增的极限点不能仅通过普通并来控制。

## 110.3 子空间的相对边界

设 $D\subseteq X$ 是任意子空间，$A\subseteq D$。我们将 $A$ 同时视为 $X$ 的子集。

**命题 110.3（相对边界的公式）。** 有
$$
\partial_D A
=D\cap\operatorname{cl}_X A\cap\operatorname{cl}_X(D\setminus A)
\subseteq D\cap\partial_X A .
$$

**证明。** 第三章的子空间闭包公式是 $\operatorname{cl}_D B=D\cap\operatorname{cl}_X B$，对任意 $B\subseteq D$ 成立。分别应用于 $A$ 和 $D\setminus A$，在空间 $D$ 中使用 (110.1)，即得等式。再由 $D\setminus A\subseteq X\setminus A$ 及闭包保序性，得到最后的包含。$\square$

一般不能把包含写成等式。例如对 $X=\mathbb R$、$D=[0,1]$、$A=D$，在子空间 $D$ 内有 $\partial_D A=\varnothing$（整个空间没有边界），而 $D\cap\partial_X A=\{0,1\}$。在相对拓扑中，端点的邻域只沿着区间内部展开，因此它们不再从两侧接近区间及其相对补集。

若 $D$ 在 $X$ 中开，则对任意 $A\subseteq D$，上述包含是等式。确实，对固定 $x\in D\cap\partial_X A$ 和任意 $D$ 中含 $x$ 的开邻域 $V$，由于 $D$ 自身开，$V$ 在 $X$ 中也开。它既碰到 $A$ 也碰到 $X\setminus A$，而 $V\subseteq D$，所以后一个交点必在 $D\setminus A$。这正是 $x\in\partial_D A$ 的邻域判据，给出反向包含。

## 110.4 有限积的边界公式

令 $A\subseteq X,B\subseteq Y$，积空间取通常积拓扑。

**引理 110.4（有限积闭包与内部）。** 有
$$
\operatorname{cl}_{X\times Y}(A\times B)
=\operatorname{cl}_X A\times\operatorname{cl}_Y B,\qquad
\operatorname{int}_{X\times Y}(A\times B)
=\operatorname{int}_X A\times\operatorname{int}_Y B.
$$

**证明。** 如果 $(x,y)$ 属于左侧闭包，那么对任意包含 $x$ 的开邻域 $U$，矩形 $U\times Y$ 必与 $A\times B$ 相交，故 $U$ 与 $A$ 相交；对 $y$ 同理，所以 $(x,y)$ 在右侧。反过来如果 $x\in\operatorname{cl}_X A,y\in\operatorname{cl}_Y B$，对任意含 $(x,y)$ 的积基矩形 $U\times V$，两个因子各自碰到 $A,B$，取这两个交点便得到矩形内的积点，故 $(x,y)$ 属于左侧。

内部公式的右侧是含于 $A\times B$ 的开集，因此包含于左侧。若点 $(x,y)$ 属于左侧，取积基矩形 $U\times V$ 含该点并含于 $A\times B$。由于矩形含此点，两个因子非空。固定 $y$ 便可从矩形包含推出 $U\subseteq A$；固定 $x$ 同理得 $V\subseteq B$。因此 $x,y$ 分别在两因子的内部，得另一包含。若没有这样的点，两边都空；上述逐点论证自然涵盖空集情形。$\square$

**定理 110.5（积的边界）。** 有
$$
\begin{aligned}
\partial_{X\times Y}(A\times B)
={}&\bigl(\partial_X A\times\operatorname{cl}_Y B\bigr)\\
&{}\cup\bigl(\operatorname{cl}_X A\times\partial_Y B\bigr).
\end{aligned}
$$

**证明。** 由引理 110.4，左侧等于
$$
(\operatorname{cl}_X A\times\operatorname{cl}_Y B)
\setminus(\operatorname{int}_X A\times\operatorname{int}_Y B).
$$
一个点属于此差集，当且仅当两个坐标各自属于相应闭包，且至少一个坐标不属于相应内部。将前者和两种后者情况分别合并，恰得到右侧两个积集之并。$\square$

例如在 $\mathbb R^2$ 中，取 $A=(0,1),B=(2,3]$。积的边界为
$$
\bigl(\{0,1\}\times[2,3]\bigr)
\cup\bigl([0,1]\times\{2,3\}\bigr).
$$
不论原区间的某些端点是否包含在集合中，矩形的整条边（含四个角）仍是边界，因为边界描述的是相邻点的双侧接近，而非是否实际包含端点。

在无限积中，内部公式必须额外小心。以 $X=\mathbb R^{\mathbb N}$ 的积拓扑为例，令 $A=\prod_{n\ge1}(-1,1)$。任何包含 $A$ 中某点的积基开集只限制有限个坐标，可在未限制的坐标取二，得到不属于 $A$ 的点仍在该开集中，故 $\operatorname{int}_X A=\varnothing$。但每个因子的内部为 $(-1,1)$，其积并不为空。另一方面，
$$
\operatorname{cl}_X A=\prod_{n\ge1}[-1,1].
$$
若某坐标超出闭区间，则用对应坐标的开邻域排除积集；若每个坐标均位于闭区间，则给任意有限坐标限制的基邻域，可在被限制的每个坐标从 $(-1,1)$ 中选取一个符合开条件的点，并把所有其他坐标设为零，从而在该邻域内找到 $A$ 中的点。这证明闭包公式，且完全没有依赖无限个独立选择。因此这个无限积集合的整个闭包都是边界，与有限维开矩形仅边缘是边界的常见经验形成对照。

## 110.5 连续开映射下的边界原像

**命题 110.6（边界原像）。** 若 $f:X\to Y$ 连续，则对任意 $B\subseteq Y$，
$$
\partial_X(f^{-1}(B))\subseteq f^{-1}(\partial_Y B).
$$
若 $f$ 同时连续且开，则对所有 $B$ 有等式。

**证明。** 由边界公式 (110.1) 及连续性的闭包原像包含，
$$
\begin{aligned}
\partial_X(f^{-1}(B))
&=\operatorname{cl}_X f^{-1}(B)\cap
\operatorname{cl}_X f^{-1}(Y\setminus B)\\
&\subseteq f^{-1}(\operatorname{cl}_Y B)\cap
 f^{-1}(\operatorname{cl}_Y(Y\setminus B))\\
&=f^{-1}(\partial_Y B).
\end{aligned}
$$
如果 $f$ 还开，则第一百零九章的闭包原像交换公式使上述两个包含都成为等式。$\square$

例如第一投影 $\pi:\mathbb R^2\to\mathbb R$ 连续且开。因此对实直线的任一子集 $B$，有
$$
\partial_{\mathbb R^2}(B\times\mathbb R)
=\pi^{-1}(\partial_{\mathbb R}B)
=\partial_{\mathbb R}B\times\mathbb R.
$$
对常值函数 $f:\mathbb R\to\mathbb R,\ f(t)=0$，取 $B=\{0\}$，函数连续但不开。其原像为整个实直线，边界空，然而 $\partial_{\mathbb R}\{0\}=\{0\}$ 的原像仍是整个实直线。因此仅有连续性时包含可能严格。

## 习题

<div data-mb-exercise="ch110-ex01">

**110.1** 在实直线中令 $A=[0,1)$，求其内部、闭包、边界以及边界本身的边界。再对补集 $A^c$ 求边界并与原边界比较。

</div>

<div data-mb-exercise="ch110-ex02">

**110.2** 在 $\mathbb R$ 中令 $A=\bigcup_{n\ge1}\{1/n\}$，证明 $\operatorname{int}_{\mathbb R}A=\varnothing$、$\operatorname{cl}_{\mathbb R}A=A\cup\{0\}$，并据此求边界，解释为何无穷并的边界不能只取各单点边界的普通并。

</div>

<div data-mb-exercise="ch110-ex03">

**110.3** 令 $D=[0,2]\subseteq\mathbb R$，$A=[0,1)\subseteq D$。求 $\partial_D A$ 和 $D\cap\partial_{\mathbb R}A$，解释两者不同的原因。

</div>

<div data-mb-exercise="ch110-ex04">

**110.4** 在平面中取 $M=[0,2]\times(1,3)$。利用积公式计算内部、闭包及边界，再明确指出点 $(0,2),(1,1),(1,2)$ 各自是否属于 $M$ 及其边界。

</div>

<div data-mb-exercise="ch110-ex05">

**110.5** 设 $f:\mathbb R^2\to\mathbb R$ 为第二坐标投影，$B=(1,2]$。用边界原像等式计算 $\partial_{\mathbb R^2}(f^{-1}(B))$，并用基本矩形邻域的双侧接近性质解释所得两条直线为什么都是边界。

</div>
