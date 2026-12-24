# 第一百八十七章　完备开覆盖序列与内部的完备性判据

Čech 完备性借助紧化表达一个空间的完备程度，不过实际研究中常常希望只用原空间中的开集和闭集判定这一性质。完备开覆盖序列提供了这样的判据：如果具有有限交性质的闭集族可以在每一层覆盖中逐渐受到限制，它们就必须有公共点。本章证明这与 Čech 完备性等价，并将这个内部判据与紧致性、完备度量中的小直径闭集联系起来。

## 187.1 完备开覆盖序列

设 $X$ 非空。称一族闭集 $\mathcal A$ 具有有限交性质，若其中任意有限多个成员的交非空（空交约定为 $X$）。设 $(\mathcal U_n)_{n\ge1}$ 为 $X$ 的一列开覆盖。

**定义187.1。** 称 $(\mathcal U_n)$ 为完备开覆盖序列，若对任意具有有限交性质的闭集族 $\mathcal A$，只要对每个 $n$ 存在 $F_n\in\mathcal A$ 和 $U_n\in\mathcal U_n$ 使
$$
F_n\subseteq U_n,
\tag{187.1}
$$
就有 $\bigcap_{F\in\mathcal A}F\ne\varnothing$。

这里 $F_n$ 可以随 $n$ 改变，且不要求它们彼此嵌套；相应的 $U_n$ 也只需来自指定层的覆盖。条件 (187.1) 要求整个选出的闭集包含于某一个覆盖成员，而不仅仅是与其相交。这一区别对后面的紧化和度量证明都有实质作用。

若 $X$ 紧，每一族具有有限交性质的闭集都有公共点，所以任意开覆盖序列都是完备的。反向若常值覆盖序列 $\mathcal U_n=\{X\}$ 完备，则任意非空具有有限交性质的闭集族自动满足 (187.1)，故 $X$ 紧。这表示定义可以视为对紧致性的逐层限制推广。

如果一个覆盖序列是完备的，把每层换成它的开细化，所得序列仍完备：满足细覆盖成员包含的闭集也自动被原覆盖的某个成员包含，从而可直接应用原序列的完备性。

## 187.2 从紧化构造完备开覆盖序列

**定理187.2。** 若 $X$ 为非空 Čech 完备空间，则它具有完备开覆盖序列。

**证明。** 取紧 Hausdorff 紧化 $K$，使
$$
X=\bigcap_{n\ge1}G_n,\qquad G_n\text{ 在 }K\text{ 中开}.
$$
固定 $n$。对每个 $x\in X$，利用紧 Hausdorff 空间的正则性，选取含 $x$ 的 $K$ 中开集 $V_{n,x}$，满足
$$
\overline{V_{n,x}}^K\subseteq G_n.
$$
令 $\mathcal U_n=\{X\cap V_{n,x}:x\in X\}$，它是 $X$ 的开覆盖。

现在取具有有限交性质的闭集族 $\mathcal A$，且满足各层限制条件 (187.1)。将每个 $F\in\mathcal A$ 在 $K$ 中取闭包，所得闭集族 $\{\overline F^K:F\in\mathcal A\}$ 仍具有有限交性质，因为每个原有限交中的点也属于对应全体闭包。由 $K$ 紧，有
$$
\bigcap_{F\in\mathcal A}\overline F^K\ne\varnothing.
$$
取其中一点 $z$。对每个 $n$，按假设存在 $F_n\subseteq X\cap V_{n,x_n}$，所以
$$
z\in\overline{F_n}^K\subseteq\overline{V_{n,x_n}}^K\subseteq G_n.
$$
由此 $z\in\bigcap_nG_n=X$。而对每个 $F$，它在 $X$ 中闭，所以 $\overline F^K\cap X=F$，故 $z$ 属于所有 $F$。这就证明所构造的覆盖序列完备。$\square$

覆盖成员的作用是将紧空间中得到的公共点逐层限制在 $G_n$ 内，最终保证它属于原空间，而不是新增的紧化点。这也说明为何构造覆盖时要将环境开集的闭包限制在 $G_n$ 内。

## 187.3 从完备开覆盖序列恢复 Čech 完备性

**定理187.3。** 非空完全正则 Hausdorff 空间 $X$ 若具有完备开覆盖序列，则它 Čech 完备。

**证明。** 取任意紧 Hausdorff 紧化 $K$，由完全正则性知这种紧化存在。对每个 $n$ 定义
$$
G_n=\bigcup\{V\subseteq K:V\text{ 开且存在 }U\in\mathcal U_n
\text{ 使 }V\cap X\subseteq U\}.
\tag{187.2}
$$
每个 $G_n$ 开且含 $X$：任一 $x\in X$ 属于某个 $U\in\mathcal U_n$，由子空间拓扑可取 $K$ 中开集 $V$ 含 $x$ 且 $V\cap X=U$，所以 $x\in G_n$。

取 $z\in\bigcap_nG_n$，目标证明 $z\in X$。定义闭集族
$$
\mathcal A_z=\{\overline{V\cap X}^{X}: V\text{ 是 }K\text{ 中含 }z\text{ 的开集}\}.
\tag{187.3}
$$
任意有限多个这样的 $V$ 的交为含 $z$ 的非空开集，因 $X$ 稠密，它的迹非空，从而相应闭集的有限交非空。因此 $\mathcal A_z$ 有有限交性质。

固定 $n$，由 $z\in G_n$ 可选 $K$ 中开集 $V_n$ 含 $z$，使 $V_n\cap X\subseteq U_n$（某个 $U_n\in\mathcal U_n$）。由正则性取较小开邻域 $W_n$ 含 $z$ 且 $\overline{W_n}^K\subseteq V_n$。于是
$$
\overline{W_n\cap X}^{X}\subseteq X\cap\overline{W_n}^K
\subseteq X\cap V_n\subseteq U_n.
$$
这给出 $\mathcal A_z$ 满足完备覆盖序列所要求的包含条件。故存在 $x\in X$ 落在 $\mathcal A_z$ 的每个成员中。

若 $x\ne z$，由紧 Hausdorff 的正则性可取含 $z$ 的开邻域 $V$ 使 $x\notin\overline V^K$，则 $x\notin\overline{V\cap X}^{X}$，与 $x$ 属于全部成员矛盾。因此 $x=z$，从而 $z\in X$。所以 $\bigcap_nG_n=X$，它为 $K$ 中 $G_\delta$ 集，即 Čech 完备。$\square$

结合定理187.2，这就得到一个只在原空间内部使用开覆盖和闭集的等价刻画。反向证明的最后实质是：若某个紧化点的所有邻域迹在原空间中都具有共同的极限候选，则该候选必须就是紧化点本身，所以它不是额外的余部点。

## 187.4 与完备度量的小直径覆盖的联系

**命题187.4。** 非空完备度量空间 $(X,d)$ 中，以所有半径 $2^{-n-1}$ 的开球组成第 $n$ 层覆盖 $\mathcal U_n$，所得序列完备。

**证明。** 取具有有限交性质的闭集族 $\mathcal A$，且对每个 $n$ 有 $F_n\in\mathcal A$ 包含于某个半径 $2^{-n-1}$ 开球内，故 $\operatorname{diam}F_n\le2^{-n}$。定义 $C_n=\bigcap_{j=1}^nF_j$，这些集合非空闭、递减，且 $\operatorname{diam}C_n\le2^{-n}$。任选 $x_n\in C_n$，则对于 $m,n\ge j$，两点均在 $C_j$，所以 $d(x_n,x_m)\le2^{-j}$。故 $(x_n)$ Cauchy，由完备性收敛至 $x$。

为证明 $x$ 属于 $\mathcal A$ 的所有成员，而非仅选出的 $F_n$，固定任意 $F\in\mathcal A$。由于有限交性质，可取 $y_n\in F\cap C_n$。又 $d(y_n,x_n)\le\operatorname{diam}C_n\le2^{-n}$，所以 $y_n\to x$。因 $F$ 闭，这给出 $x\in F$。任意性推出 $x$ 为整个闭集族的公共点，完备性得证。$\square$

这里由小直径得到的通常完备性证明现在成为一般开覆盖定义的一个直接例子。在没有全局度量的空间里，覆盖仍可以提供越来越细的局部控制，而定理187.2与187.3说明这种控制的完备性正对应 Čech 完备性。

## 习题

<div data-mb-exercise="ch187-ex01">

**187.1** 证明常值开覆盖序列 $\mathcal U_n=\{X\}$ 完备当且仅当非空空间 $X$ 紧，明确检查有限交性质的要求。

</div>

<div data-mb-exercise="ch187-ex02">

**187.2** 若 $(\mathcal U_n)$ 为完备序列、$(\mathcal V_n)$ 每一层分别开细化 $\mathcal U_n$，证明 $(\mathcal V_n)$ 仍然完备。

</div>

<div data-mb-exercise="ch187-ex03">

**187.3** 在实线通常度量下，令 $F_n=[-1/n,1/n]$。利用逐层小直径和有限交性质说明这些闭集的唯一公共点，并解释所用的完备性。

</div>

<div data-mb-exercise="ch187-ex04">

**187.4** 在不完备空间 $(0,1)$ 的通常度量下，选取闭子集族 $\mathcal A=\{(0,1/n]:n\ge2\}$，证明其具有有限交性质但没有公共点，并说明半径 $2^{-j-1}$ 的开球覆盖序列不完备。

</div>

<div data-mb-exercise="ch187-ex05">

**187.5** 设 $(\mathcal U_n)$ 为完备开覆盖序列，将第 $n$ 层换为前 $n$ 层覆盖成员的有限交组成的新覆盖，证明所得覆盖序列完备，且第 $n+1$ 层细于第 $n$ 层。

</div>
