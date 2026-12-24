# 第一百四十七章　紧 Hausdorff 空间的唯一一致结构

通常拓扑只记录各点自己的开邻域，一致结构却要求同一个点对邻近标准能够同时用于整个空间。因此两种一致结构即使产生相同拓扑，也可能具有不同的 Cauchy 滤子和一致连续映射。第15章在实线上展示过这种现象；但增加紧性以后，能够产生给定 Hausdorff 拓扑的一致结构不仅存在，而且唯一。我们将从积空间的对角线开邻域直接构造这份一致结构，并证明紧性如何把原本依赖各点的局部信息转化为统一标准。

## 147.1 对角线邻域的平方缩小

本章一致空间均取非空。令 $X$ 为紧 Hausdorff 空间，$\Delta_X$ 为积空间 $X\times X$ 中的对角线。若 $G$ 是包含 $\Delta_X$ 的开集，由第145章构造与紧性，存在有限开覆盖 $W_1,\ldots,W_m$ 满足
$$
W_i\times W_i\subseteq G\qquad(1\le i\le m).
$$
我们先证明此覆盖有闭集意义的缩小。

**引理147.1。** 若 $W_1,\ldots,W_m$ 为 $X$ 的有限开覆盖，则存在闭集 $F_i\subseteq W_i$（$1\le i\le m$），满足 $\bigcup_iF_i=X$，并存在连续函数 $f_i:X\to[0,1]$ 使 $f_i|_{F_i}=1$ 且 $f_i|_{X\setminus W_i}=0$。

**证明。** 对每一点 $x$，选一个含它的覆盖成员 $W_{i(x)}$。紧 Hausdorff 空间正则，故存在开集 $O_x$，使 $x\in O_x\subseteq\overline{O_x}\subseteq W_{i(x)}$。由紧性选择有限子覆盖 $O_{x_1},\ldots,O_{x_k}$。对每个 $i$，令 $F_i$ 为所选 $\overline{O_{x_j}}$ 中满足 $i(x_j)=i$ 者的并（无此项则取空集）。有限并保证 $F_i$ 闭，它包含于 $W_i$，而所有 $F_i$ 的并覆盖 $X$。紧 Hausdorff 空间正规，由 Urysohn 引理取所需函数 $f_i$，对空的 $F_i$ 可直接取恒零函数。$\square$

**定理147.2。** 对任意包含对角线的积开集 $G$，存在对称的积开集 $V\supseteq\Delta_X$，使
$$
V\circ V\subseteq G.
\tag{147.1}
$$

**证明。** 取前述覆盖 $W_i$ 及引理147.1 的函数 $f_i$，令
$$
V=\bigcap_{i=1}^m\{(x,y):|f_i(x)-f_i(y)|<1/2\}.
$$
这是有限个开集的交，故为开；它对称且包含对角线。任取 $(x,z)\in V\circ V$，则存在 $y$ 使 $(x,y),(y,z)\in V$。由于闭集 $F_i$ 覆盖 $X$，可选 $i$ 使 $y\in F_i$，即 $f_i(y)=1$。由两个点对在 $V$ 中知 $f_i(x)>1/2$、$f_i(z)>1/2$。因为 $f_i$ 在 $X\setminus W_i$ 上为零，必有 $x,z\in W_i$。于是 $(x,z)\in W_i\times W_i\subseteq G$。这就证明 (147.1)。$\square$

关键不是对 $G$ 中的每个点对选择不同关系，而是用有限覆盖上的有限组函数构造同一个 $V$。这个统一的关系能够处理任意中间点 $y$。

## 147.2 由对角线邻域生成一致结构

记
$$
\mathcal U_X=
\{E\subseteq X\times X:\ \exists G\text{ 开},\
\Delta_X\subseteq G\subseteq E\}.
\tag{147.2}
$$

**定理147.3。** 式 (147.2) 定义分离一致结构，其诱导拓扑就是 $X$ 原有拓扑。

**证明。** 由于 $X$ 非空，对角线非空，所以这族集合不含空集，并且包含全积空间。包含关系下的向上封闭性显然；两个对角线开邻域的交仍是这种邻域，故也对有限交封闭，确为滤子。每个成员含对角线。坐标交换是积空间的同胚，所以若 $E$ 属于该族，逆关系 $E^{-1}$ 也属于该族。最后对 $E\in\mathcal U_X$ 取其中的对角线开邻域 $G$，由定理147.2 选 $V$ 满足 $V^2\subseteq G\subseteq E$；它仍属于 $\mathcal U_X$。这验证一致结构的全部公理。

对任意不同点 $x,y$，点对 $(x,y)$ 是 Hausdorff 积空间中的闭单点，故 $(X\times X)\setminus\{(x,y)\}$ 是含对角线的开集，且不含该点对。因此所有邻近关系的交为对角线，即一致结构分离。

对任意 $E\in\mathcal U_X$，选其中的开邻域 $G$，则截面 $G[x]=\{y:(x,y)\in G\}$ 是含 $x$ 的原拓扑开集，且包含于 $E[x]$；所以一致拓扑的每个点邻域基成员都是原拓扑邻域。反过来给原拓扑开集 $O$ 及其中一点 $x$，令
$$
G=(O\times O)\cup
((X\setminus\{x\})\times(X\setminus\{x\})).
$$
因为单点闭，$G$ 开；且每个点要么等于 $x$ 而位于 $O$，要么不等于 $x$，所以 $G$ 包含对角线。又 $G[x]=O$。因此每个原拓扑开邻域本身是一个一致关系的截面。一致拓扑与原拓扑便相同。$\square$

## 147.3 相容结构的唯一性

**定理147.4。** 设 $\mathcal V$ 是 $X$ 上任意诱导原有拓扑的一致结构，则 $\mathcal V=\mathcal U_X$。

**证明。** 先取 $E\in\mathcal V$。选对称 $D\in\mathcal V$ 使 $D^2\subseteq E$。因为 $D[x]$ 是 $x$ 在原拓扑中的邻域，可选开集 $O_x$ 使 $x\in O_x\subseteq D[x]$。若 $a,b\in O_x$，则 $(a,x),(x,b)\in D$（用到对称性），所以 $(a,b)\in E$。因此
$$
G=\bigcup_{x\in X}O_x\times O_x
$$
是包含对角线且包含于 $E$ 的开集，故 $E\in\mathcal U_X$。

反过来取 $G$ 为任意对角线开邻域。对各点 $x$，选开邻域 $W_x$ 使 $W_x\times W_x\subseteq G$。由相容性，先取 $E_x\in\mathcal V$ 使 $E_x[x]\subseteq W_x$，再取对称 $D_x\in\mathcal V$ 使 $D_x^2\subseteq E_x$。选开邻域 $O_x\subseteq D_x[x]$，则这些 $O_x$ 覆盖空间。紧性给有限子覆盖 $O_{x_1},\ldots,O_{x_k}$。令
$$
D=\bigcap_{j=1}^k D_{x_j}\in\mathcal V.
$$
对任意 $(a,b)\in D$，由有限覆盖选 $j$ 使 $a\in O_{x_j}$，故 $(x_j,a)\in D_{x_j}$。同时 $(a,b)\in D_{x_j}$，所以 $(x_j,b)\in D_{x_j}^2\subseteq E_{x_j}$。含对角线也使 $D_{x_j}\subseteq D_{x_j}^2$，所以 $a,b\in E_{x_j}[x_j]\subseteq W_{x_j}$。由此 $(a,b)\in G$，即 $D\subseteq G$，故 $G\in\mathcal V$。滤子向上封闭，给出 $\mathcal U_X\subseteq\mathcal V$。合并两方向即得唯一性。$\square$

例如，紧区间上任何两个与通常拓扑相容的度量都诱导同一一致结构；其恒等映射两方向均一致连续。这并不表示两个度量必须存在固定常数的双 Lipschitz 比较。因此唯一的是所有邻近标准所组成的滤子，而不是某个具体距离值。

## 147.4 紧域上的一致连续性

**推论147.5。** 若 $X$ 紧 Hausdorff，带唯一相容一致结构，$Y$ 带任意一致结构且使用其诱导拓扑，则每个连续映射 $f:X\to Y$ 都一致连续。

**证明。** 对 $Y$ 任一邻近关系 $E$，定理147.4 第一段的证明（该段不需要紧性或 Hausdorff 性）说明 $E$ 含 $Y\times Y$ 中一个包含对角线的开集 $G$。因为 $f$ 连续，$H=(f\times f)^{-1}(G)$ 是 $X\times X$ 中的开集，且含 $\Delta_X$。所以 $H$ 是 $X$ 的邻近关系，而
$$
(x,x')\in H\Longrightarrow(f(x),f(x'))\in E.
$$
这正是一致连续性。$\square$

特别地，当源和目标都是紧 Hausdorff 空间，连续映射自动保持一致结构；若再为同胚，则逆映射同样一致连续。紧空间可以因此自然地看成一致空间，而无需为每个空间额外指定度量。

## 习题

<div data-mb-exercise="ch147-ex01">

**147.1** 设 $X$ 为含有限多个点的离散空间，直接计算它的对角线邻域一致结构，并说明这份结构由什么度量产生。

</div>

<div data-mb-exercise="ch147-ex02">

**147.2** 对 $X=[0,1]$ 及 $G=\{(x,y):|x-y|<1/3\}$，显式给一个对称对角线开邻域 $V$ 使 $V^2\subseteq G$，并验证严格不等号。

</div>

<div data-mb-exercise="ch147-ex03">

**147.3** 设 $X$ 紧 Hausdorff，$A\subseteq X$ 非空闭集。证明 $A$ 自身的对角线一致结构等于从 $X$ 限制得到的子空间一致结构。

</div>

<div data-mb-exercise="ch147-ex04">

**147.4** 在 $[0,1]$ 上考虑 $d(x,y)=|x-y|$ 和 $\rho(x,y)=|x^2-y^2|$。证明它们产生同一一致结构，并给两个方向的显式连续模估计。

</div>

<div data-mb-exercise="ch147-ex05">

**147.5** 设 $(X_\lambda)_{\lambda\in I}$ 为一族非空紧 Hausdorff 空间，证明它们的积一致结构恰是积拓扑对应的唯一相容一致结构，并解释为何只需限制有限坐标。

</div>
