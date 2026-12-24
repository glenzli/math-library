# 第四十四章　反交换怎样让一个闭集只剩一副不可替换的骨架

从一团有限点中只保留外缘，可以重建整个凸包。与线性张成不同，凸包的极点并不允许两个基点相互替换：删掉一个真正的极点，就不再能从别处补回来。本章把这种不可替换性从坐标中提取出来，写成一个只谈闭包的条件，再证明它恰好使每个闭集有唯一的最小生成集。

## 44.1 反交换比较的是同一个已闭背景

沿用[第四十章](40_attribute_closure_and_lectic_enumeration.md)的闭包语言。固定有限底集 $M$，$\operatorname{cl}:\mathcal P(M)\to\mathcal P(M)$ 扩张、单调、幂等，且 $\operatorname{cl}(\varnothing)=\varnothing$。称它满足**反交换**，如果对每个闭集 $C$ 和不同的 $x,y\in M\setminus C$，有
$$
 x\in\operatorname{cl}(C\cup\{y\})
 \quad\Longrightarrow\quad
 y\notin\operatorname{cl}(C\cup\{x\}).
 \tag{44.1}
$$
两边使用同一个固定背景 $C$；两个候选 $x,y$ 必须都在背景外。有限的这种闭包也称凸几何。

**命题 44.1（欧氏凸包给出反交换）。** 对有限点集 $M\subseteq\mathbb R^d$，定义 $\operatorname{cl}(A)=M\cap\operatorname{conv}(A)$，空集的凸包约为 $\varnothing$。这是满足反交换的闭包。

**证明。** 扩张与单调性直接成立。由于 $A\subseteq M\cap\operatorname{conv}(A)\subseteq\operatorname{conv}(A)$，对中间集合再取凸包不会改变 $\operatorname{conv}(A)$，故幂等。给闭背景 $C$；若它为空，外加一点不能生成另一个不同点。若 $C$ 非空并且 (44.1) 两边的成员关系同时成立，则存在 $u,v\in\operatorname{conv}(C)$ 和 $0<t,s<1$ 使
$$
 x=(1-t)u+ty,\qquad y=(1-s)v+sx .
$$
端值 $0$ 会把相应点送进 $C$，端值 $1$ 会令 $x=y$，故确实只需考虑内部权重。代入解得
$$
 x=\frac{1-t}{1-ts}u+\frac{t(1-s)}{1-ts}v.
$$
系数非负且和为一，故 $x\in M\cap\operatorname{conv}(C)=C$，与背景外的设定矛盾。$\square$

## 44.2 极点给出唯一的最小生成集

固定闭集 $C$。定义其极点集
$$
 \operatorname{Ex}(C)=
 \{x\in C:x\notin\operatorname{cl}(C\setminus\{x\})\}.
 \tag{44.2}
$$
由于 $C$ 闭，删去 $x$ 后，唯一可能被重新加回的就是 $x$；所以极点恰是那些「删去以后仍闭」的点。任意生成 $C$ 的集合 $A$ 都必须包含每个极点：若漏掉 $x$，则 $A\subseteq C\setminus\{x\}$，由单调性不可能生成 $x$。

**定理 44.2（唯一最小生成刻画）。** 对上述有限闭包，反交换等价于每个闭集 $C$ 都有唯一的包含极小生成集；在反交换情形中，该集合是 $\operatorname{Ex}(C)$，并包含于所有生成集。

**证明。** 设反交换成立。若极点的闭包不是 $C$，在 $C$ 的真闭子集中取一个包含 $\operatorname{cl}(\operatorname{Ex}(C))$ 的极大者 $D$。对每个 $x\in C\setminus D$，极大性给 $\operatorname{cl}(D\cup\{x\})=C$。若差中有两个点 $x,y$，就得到以 $D$ 为背景的相互交换，矛盾。若差中只有 $x$，则 $D=C\setminus\{x\}$ 闭，所以 $x$ 是极点，却不在 $D$ 中，仍矛盾。故 $\operatorname{Ex}(C)$ 生成 $C$，而它已经包含于每个生成集，给出唯一极小者。

反过来，若某闭背景 $D$ 与不同的外部点 $x,y$ 违反反交换，那么
$$
 C=\operatorname{cl}(D\cup\{x\})=\operatorname{cl}(D\cup\{y\}).
$$
两边相等是因为一方包含另一方的生成元。每个生成集都含某个包含极小生成集：在有限集中逐点删除可删的元素即可。若这样得到的极小生成集唯一为 $B$，则 $B$ 同时包含于 $D\cup\{x\}$ 与 $D\cup\{y\}$，因而 $B\subseteq D$。这会使 $C=\operatorname{cl}(B)\subseteq D$，矛盾。$\square$

该条件还控制闭集格的每条覆盖边。若闭集 $D\subsetneq C$ 之间没有别的闭集（记 $D\prec C$），则 $C\setminus D$ 只有一点：否则选其中两个点，分别加入 $D$ 后的闭包都等于 $C$，违反反交换。反过来，若每条覆盖边只增一点，反交换也成立。若 $x,y$ 在背景 $D$ 下相互生成同一闭集 $C$，取一个包含 $D$ 的极大真闭子集 $E\subsetneq C$。$E$ 不能含 $x$ 或 $y$，因为含其中任意一个就须含整个 $C$；于是 $E\prec C$ 却至少差两点。下一章使用这条覆盖刻画，将“逐点删除”换成在补集中“逐点添加”。

## 习题

<div data-mb-exercise="ch44-ex01">

**44.1** 在有限链 $a_1<\cdots<a_n$ 上取 $\operatorname{cl}(A)=\uparrow A$。直接证明反交换，求非空闭集的极点及唯一极小生成集。

</div>

<div data-mb-exercise="ch44-ex02">

**44.2** 取 $M=\{0,1,2,3\}\subseteq\mathbb R$ 的凸包闭包。列出闭集的形状与总数，并给出每个闭集的极点。解释为什么包含四点的闭集不需要保留中间两点。

</div>

<div data-mb-exercise="ch44-ex03">

**44.3** 取 $M=\{e_1,e_2,e_1+e_2\}\subseteq\mathbb R^2$，改用 $\operatorname{cl}(A)=M\cap\operatorname{span}(A)$。找一个违反反交换的闭背景与一对外部点，写出至少两个不同的极小生成集。

</div>

<div data-mb-exercise="ch44-ex04">

**44.4** 在 $M=\{a,b,c\}$ 上定义闭包：只要输入含 $a,b$ 中任一点，就补齐两点；$c$ 从不自动加入。证明这的确是闭包，列出所有闭集，找一条差两点的覆盖边以及反交换失败的见证。

</div>

<div data-mb-exercise="ch44-ex05">

**44.5** 已知 $\operatorname{cl}(A)=C$。每步任选一个 $x$ 从当前集合中删去，只要删后仍生成 $C$。证明若闭包反交换，无论删除次序如何，停下时的集合都等于 $\operatorname{Ex}(C)$。在上一题的闭包中给一个不同次序导致不同结果的初值。

</div>

[查看本章题解](SOLUTIONS.md#第四十四章)
