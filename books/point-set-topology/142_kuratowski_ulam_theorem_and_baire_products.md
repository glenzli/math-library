# 第一百四十二章　Kuratowski–Ulam 定理与 Baire 空间的积

当一个集合位于积空间中，我们既可以从整体判断它是否贫，也可以固定第一坐标逐个观察它在第二坐标空间中的截面。对于测度理论，有 Fubini 型结论将整体与截面联系起来；在拓扑的 Baire 范畴中，也存在相应的定理。本章证明在第二因子具有可数基时，整体贫集几乎处处（按余贫意义）具有贫截面；再借助两个因子的 Baire 性及被测集合的 Baire 性质证明一个反向判据，并推出带第二可数因子的 Baire 积定理。

## 142.1 闭无处稠密集的截面

设 $X,Y$ 为非空拓扑空间，$Y$ 有一组可数的非空开基 $(V_n)_{n\ge1}$。对于 $A\subseteq X\times Y$ 和固定 $x\in X$，定义截面
$$
A_x=\{y\in Y:(x,y)\in A\}.
$$
若 $A$ 在积空间中闭，则 $A_x$ 闭，因为它是连续映射 $y\mapsto(x,y)$ 的闭原像。

**命题142.1。** 若 $F\subseteq X\times Y$ 闭且无处稠密，则除去 $X$ 中一个贫集后，对于剩下的每个 $x$，截面 $F_x$ 在 $Y$ 中闭且无处稠密。

**证明。** 对每个基成员 $V_n$，定义
$$
E_n=\{x:\{x\}\times V_n\subseteq F\}.
$$
对任意固定 $y\in V_n$，集合 $\{x:(x,y)\in F\}$ 闭，因为是连续嵌入 $x\mapsto(x,y)$ 的闭原像。将这些闭集对所有 $y\in V_n$ 取交，恰得 $E_n$，故 $E_n$ 闭。如果 $E_n$ 含某个 $X$ 中非空开集 $U$，则开矩形 $U\times V_n$ 非空且包含于 $F$，与 $F$ 无处稠密矛盾。因此 $E_n$ 闭且无处稠密。

集合 $E=\bigcup_{n\ge1}E_n$ 为贫集。对任何 $x\notin E$，截面 $F_x$ 不包含任何非空基成员 $V_n$，因其若包含某个基成员则 $x\in E_n$。于是它没有非空内部；又它闭，所以无处稠密。$\square$

可数基的作用恰在这里：每个截面中是否含某个非空开区域，可以通过这张可数清单检测。全部坏参数被包含在可数个闭无处稠密集的并中，因此能够推出它们为贫集。

## 142.2 整体贫性推出余贫多参数的截面贫性

**定理142.2（Kuratowski–Ulam 正向）。** 若 $Y$ 第二可数，且 $A\subseteq X\times Y$ 为贫集，则存在 $X$ 中贫集 $M$，使对全部 $x\in X\setminus M$，截面 $A_x$ 在 $Y$ 中是贫集。

**证明。** 由贫集定义，可写 $A=\bigcup_{j\ge1}A_j$，各 $A_j$ 无处稠密。令 $F_j=\overline{A_j}$（闭包取在积空间），则 $F_j$ 闭无处稠密，且 $A\subseteq\bigcup_jF_j$。对每个 $j$ 使用命题142.1，得到贫集 $M_j\subseteq X$，在其补集上 $F_{j,x}$（即 $(F_j)_x$）无处稠密。令 $M=\bigcup_jM_j$，仍为贫集。若 $x\notin M$，则
$$
A_x\subseteq\bigcup_{j\ge1}(F_j)_x,
$$
右边为 $Y$ 中可数个无处稠密集之并，因此贫；其子集也贫。故结论成立。$\square$

对余贫集取补即可得到：若 $A$ 在积空间中余贫，则对于一个余贫参数集合中的每个 $x$，$A_x$ 在 $Y$ 中余贫。因为截面与补集相容，即 $( (X\times Y)\setminus A)_x=Y\setminus A_x$。

这一正向定理本身不需要 $X$ 或 $Y$ 为 Baire 空间，也不要求 $A$ 具有其他可测性质。若底空间不是 Baire，余贫参数集合本身可能为空；要将结论转为实际存在参数的断言，则需要相应的 Baire 或非贫条件。

## 142.3 带第二可数因子的 Baire 积

**推论142.3。** 若 $X,Y$ 为 Baire 空间，且 $Y$ 第二可数，则 $X\times Y$ 是 Baire 空间。

**证明。** 空间为空时结论平凡。设两者均非空，反证积空间不是 Baire，便存在非空开集 $W\subseteq X\times Y$ 为贫集。积拓扑的基性质给一个非空开矩形 $U\times V\subseteq W$，它作为贫集子集也是贫集。由定理142.2，存在 $X$ 中贫集 $M$，对每个 $x\notin M$，矩形的截面 $(U\times V)_x$ 在 $Y$ 中贫。因为 $X$ 为 Baire，非空开集 $U$ 不是贫集，故存在某个 $x\in U\setminus M$。该点处截面恰为 $V$，所以 $V$ 贫；然而 $Y$ Baire 且 $V$ 非空开，产生矛盾。因此积中没有非空开贫集，积是 Baire。$\square$

第二可数性用于定理142.2。这里不宣称任意两个 Baire 空间的积总是 Baire，也不必使用积上的完备度量。对完全度量空间虽常有其他证明，但本推论只依赖两空间的 Baire 性和一个因子的可数基。

## 142.4 反向定理与 Baire 性质

**定理142.4（Kuratowski–Ulam 反向）。** 设 $X,Y$ 是非空 Baire 空间，$Y$ 第二可数，且 $A\subseteq X\times Y$ 具有 Baire 性质。若存在 $X$ 中余贫集 $D$，使每个 $x\in D$ 的截面 $A_x$ 在 $Y$ 中贫，则 $A$ 在积空间中贫。

**证明。** 反设 $A$ 不贫。因 $A$ 具有 Baire 性质，存在积空间中开集 $O$ 使 $A\triangle O$ 为贫集。如果 $O=\varnothing$，则 $A=A\triangle O$ 贫，矛盾，所以 $O$ 非空。选非空开矩形 $U\times V\subseteq O$。此矩形内部的补集合
$$
B=(U\times V)\setminus A\subseteq O\setminus A\subseteq A\triangle O
$$
在整个积空间中贫。由正向定理，存在贫集 $M\subseteq X$，对每个 $x\notin M$，截面 $B_x$ 在 $Y$ 中贫。

由于 $D$ 余贫，$X\setminus D$ 贫，因此 $M\cup(X\setminus D)$ 贫。$X$ Baire，非空开集 $U$ 不可能包含于这个贫集，故可选
$$
x\in U\cap D\setminus M.
$$
这个参数处 $A_x$ 贫（由 $x\in D$），且 $B_x=V\setminus A_x$ 贫（由 $x\in U\setminus M$）。所以 $V=(V\cap A_x)\cup(V\setminus A_x)$ 为两个贫集之并，从而贫。这与 $Y$ 为 Baire 且 $V$ 非空开矛盾。故 $A$ 必贫。$\square$

由两向定理可知，在这些假设下，具有 Baire 性质的积空间子集为贫，恰等价于其截面在余贫多个第一坐标参数上贫；通过取补，同样可得到余贫性版本。反向使用 Baire 性质来找到一个与原集合只相差贫集的真正开集，不能把这一步从证明里删去，也不能仅凭每个截面贫就断言任何不具 Baire 性质假设的集合整体贫。

## 习题

<div data-mb-exercise="ch142-ex01">

**142.1** 对实平面中的对角线 $\Delta=\{(x,x):x\in\mathbb R\}$，证明它闭且无处稠密，并直接求每个水平参数 $x$ 的截面。

</div>

<div data-mb-exercise="ch142-ex02">

**142.2** 在实平面中取 $A=\mathbb Q\times\mathbb R$。证明整体 $A$ 贫，计算各截面并找出不具有贫截面的参数集合，说明它是否符合定理142.2。

</div>

<div data-mb-exercise="ch142-ex03">

**142.3** 令 $A\subseteq\mathbb R^2$ 为闭无处稠密集，固定非空有理端点开区间 $V$。证明 $\{x:\{x\}\times V\subseteq A\}$ 为闭无处稠密集，注明闭性与空内部各自的来源。

</div>

<div data-mb-exercise="ch142-ex04">

**142.4** 证明实数空间与任意非空 Baire 空间 $X$ 的通常积空间 $X\times\mathbb R$ 是 Baire 空间，解释为什么只要求实数因子第二可数就足够。

</div>

<div data-mb-exercise="ch142-ex05">

**142.5** 设 $A\subseteq X\times Y$ 具有 Baire 性质，两个因子均为非空 Baire 空间，$Y$ 第二可数。若存在 $X$ 中余贫集 $D$ 使 $A_x$ 对每个 $x\in D$ 在 $Y$ 中余贫，证明整体 $A$ 余贫。

</div>
