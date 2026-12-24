# 第一百八十一章　集合的 Kuratowski 极限与截断距离函数

一列点的极限可以直接通过邻域中的最终包含描述，但一列集合可能有些部分始终靠近某个点，另一些部分仅在某些指标处出现。Kuratowski 集合上下极限分别记录这两种现象。它们允许无界闭集逃离到无穷远，也允许整个极限为空集。本章将两个集合极限与逐点靠近的序列联系起来，并在真度量空间中用截断距离函数给出等价的局部一致收敛判据。

## 181.1 集合上极限与下极限

设 $(X,d)$ 为度量空间，$(F_n)_{n\ge1}$ 为一列子集（暂不要求闭或非空）。定义其 Kuratowski 上极限、下极限为
$$
\begin{aligned}
\operatorname{Ls}F_n
&=\{x:\text{每个 }x\text{ 的开邻域与无穷多个 }F_n\text{ 相交}\},\\
\operatorname{Li}F_n
&=\{x:\text{每个 }x\text{ 的开邻域与所有充分靠后的 }F_n\text{ 相交}\}.
\end{aligned}
\tag{181.1}
$$
“无穷多个”指对每个整数 $N$ 都存在 $n\ge N$ 发生相交；“所有充分靠后”则指存在 $N$，对所有 $n\ge N$ 都发生相交，且 $N$ 可依赖邻域。由定义 $\operatorname{Li}F_n\subseteq\operatorname{Ls}F_n$。二者相等为某集合 $F$ 时，称 $F_n$ Kuratowski 收敛到 $F$。

两极限均为闭集。若 $x$ 不在上极限，则有开邻域 $U$ 仅与有限多个 $F_n$ 相交；$U$ 中每个点都可用同一个 $U$ 作为邻域，故不在上极限。下极限的补类似：若 $x$ 不在下极限，则某开邻域 $U$ 与无穷多个 $F_n$ 不交；$U$ 的每一点均不在下极限。所以两补集均开。

进一步，上极限可写成
$$
\operatorname{Ls}F_n=\bigcap_{N\ge1}\overline{\bigcup_{n\ge N}F_n}.
\tag{181.2}
$$
因为每个闭包条件正是每个邻域与某个 $n\ge N$ 的 $F_n$ 相交。注意对应的下极限一般不是简单的逐点集合下极限：例如 $F_n=\{1/n\}$ 时每个 $n$ 的集合都不包含0，但其 Kuratowski 极限为 $\{0\}$。

## 181.2 用点列描述上下极限

**命题181.1。** 对任意 $x\in X$：

1. $x\in\operatorname{Ls}F_n$ 当且仅当存在严格递增指标 $n_j$ 与 $x_j\in F_{n_j}$ 使 $x_j\to x$。
2. $x\in\operatorname{Li}F_n$ 当且仅当存在 $N$ 及点列 $y_n\in F_n$（$n\ge N$）使 $y_n\to x$。

**证明。** 若 $x$ 在上极限中，逐步选 $n_j>n_{j-1}$ 使 $F_{n_j}$ 与 $B(x,1/j)$ 相交，取一点 $x_j$ 于交中，就得到收敛子列。反向若这样的序列存在，任一个 $x$ 的开邻域最终包含全部充分靠后的 $x_j$，因此与无穷多个不同指标的集合相交。

对下极限，给每个 $j\ge1$ 选择阈值 $N_j$ 使 $n\ge N_j$ 时 $F_n$ 与 $B(x,1/j)$ 相交；可逐次增大这些阈值，使 $N_{j+1}>N_j$。对每个 $n\ge N_1$，令 $j(n)=\max\{j:N_j\le n\}$，则 $j(n)$ 有定义并趋于无穷，取 $y_n\in F_n\cap B(x,1/j(n))$，于是 $y_n\to x$。反向若 $y_n\in F_n$ 对所有充分大的 $n$ 存在且收敛到 $x$，则任一邻域最终包含它们，从而与所有充分靠后的集合相交。$\square$

例如在实线取 $F_n=\{(-1)^n\}$，则上极限为 $\{-1,1\}$，而下极限为空，因为任何包含其中一个端点但不包含另一个的足够小邻域都会与无穷多个 $F_n$ 不交。所以这列集合并不 Kuratowski 收敛。

另一方面取 $F_n=\{n\}$，则上、下极限同为空。这列集合虽然每项非空，但其所有点最终逃离每一个固定位置的邻域。允许空极限正是集合局部收敛的一个特点。

## 181.3 与紧集错开条件的关系

**命题181.2。** 设 $X$ 为真度量空间，$F_n,F$ 为闭集（允许为空）。$F_n$ Kuratowski 收敛到 $F$，当且仅当同时满足：

- 对任意开集 $U$ 若 $U\cap F\ne\varnothing$，则 $U\cap F_n\ne\varnothing$ 对所有充分大的 $n$ 成立。
- 对任意紧集 $K$ 若 $K\cap F=\varnothing$，则 $K\cap F_n=\varnothing$ 对所有充分大的 $n$ 成立。

**证明。** 若 $F_n$ Kuratowski 收敛到 $F$，第一条由下极限定义，选一点 $x\in U\cap F$ 即可。若第二条不成立，则可取递增指标 $n_j$ 和 $x_j\in K\cap F_{n_j}$。紧度量空间 $K$ 序列紧，故有收敛子列，其极限 $x$ 属于 $K$。由命题181.1，这个极限也属于上极限 $F$，与 $K\cap F=\varnothing$ 矛盾。

反向第一条保证 $F\subseteq\operatorname{Li}F_n$。若 $x\notin F$，由于 $F$ 闭，可以取 $\varepsilon>0$ 使闭球 $\overline B(x,\varepsilon)$ 与 $F$ 不交（若 $F=\varnothing$ 任取）。由真度量，此闭球紧，故由第二条它与所有充分大的 $F_n$ 不交。尤其 $x$ 的开球 $B(x,\varepsilon)$ 不与这些集合相交，因而 $x\notin\operatorname{Ls}F_n$。所以 $\operatorname{Ls}F_n\subseteq F$，结合上下极限的包含关系即得二者均等于 $F$。$\square$

这两个条件分别表示：极限集合中出现的位置，任何其邻近区域终究会被集合命中；极限集合外的固定紧集，终究会被集合避开。“固定紧集”不能直接换成任意无界闭集，因为集合中有些点可能一直逃得更远，而不产生任何有限位置的极限点。

## 181.4 截断距离函数的判据

对闭集 $F$ 定义截断距离
$$
\rho_F(x)=\min(1,d(x,F)),
$$
其中若 $F=\varnothing$，约定 $d(x,F)=+\infty$，因此 $\rho_\varnothing=1$。当 $F$ 非空时，到集合的距离函数为1-Lipschitz（第178章）；截断保持这一性质，所以无论 $F$ 是否为空，$\rho_F$ 均为取值于 $[0,1]$ 的1-Lipschitz 函数。并且由闭性有 $F=\{x:\rho_F(x)=0\}$。

**定理181.3。** 在真度量空间中，对闭集列 $F_n$ 与闭集 $F$，下列条件等价：

1. $F_n$ Kuratowski 收敛到 $F$。
2. $\rho_{F_n}(x)\to\rho_F(x)$ 对每个 $x\in X$ 成立。
3. $\rho_{F_n}\to\rho_F$ 在每个紧子集上一致收敛。

**证明。** 先设1成立。固定 $x\in X$。若 $\rho_F(x)<1$，则 $F$ 非空，对于任意 $\varepsilon>0$，可选 $y\in F$ 使 $d(x,y)\le d(x,F)+\varepsilon$。因 $y$ 属于下极限，存在 $y_n\in F_n$ 对所有充分大的 $n$ 成立，且 $y_n\to y$。于是 $\limsup_n\rho_{F_n}(x)\le d(x,y)\le\rho_F(x)+\varepsilon$，令 $\varepsilon\downarrow0$ 即得所需上界。若 $\rho_F(x)=1$，上界自动成立。

为证下界，反设 $\liminf_n\rho_{F_n}(x)<\rho_F(x)$。可选实数 $0\le c<c'<\rho_F(x)\le1$ 与递增子列 $n_j$ 使 $\rho_{F_{n_j}}(x)\le c$。由于 $c<1$，这些集合非空且实际距离至多 $c$；取 $z_j\in F_{n_j}$ 满足 $d(x,z_j)<c'$。真度量保证包含所有 $z_j$ 的闭球 $\overline B(x,c')$ 紧，所以再取收敛子列 $z_j\to z$。由上极限刻画，$z\in F$，且 $d(x,z)\le c'<\rho_F(x)\le d(x,F)$，矛盾。故下界成立，推出2。

若2成立，则所有函数 $\rho_{F_n}$ 与 $\rho_F$ 同为1-Lipschitz。取紧集 $K$ 与任意 $\varepsilon>0$，选 $K$ 的有限 $\varepsilon/3$ 网 $x_1,\ldots,x_s$。点态收敛给出一个共同阈值，使所有网点上的函数值差小于 $\varepsilon/3$。对任意 $x\in K$，取距离小于 $\varepsilon/3$ 的网点，再用两次 Lipschitz 估计，得到 $|\rho_{F_n}(x)-\rho_F(x)|<\varepsilon$。因此在每个紧集上一致收敛，得3。3推出2显然。

最后由2证明1。对任意 $x\in F$，$\rho_{F_n}(x)\to0$，故每个 $x$ 的邻域最终与 $F_n$ 相交，从而 $x\in\operatorname{Li}F_n$。反向若 $x\in\operatorname{Ls}F_n$，取 $z_j\in F_{n_j}$ 收敛到 $x$，则 $\rho_{F_{n_j}}(x)\le d(x,z_j)\to0$。由2，$\rho_F(x)=0$，所以 $x\in F$。上下极限夹在 $F$ 的两侧且本来有包含关系，故等于 $F$。$\square$

这里真度量的作用正出现在从集合极限推出距离函数收敛的下界处：它使所有试图造成距离矛盾的候选点留在共同紧球中，从而能取得真正的极限点。

## 习题

<div data-mb-exercise="ch181-ex01">

**181.1** 在实直线上取 $F_n=[1/n,1]$，计算其 Kuratowski 上、下极限，并解释0为何也属于极限。

</div>

<div data-mb-exercise="ch181-ex02">

**181.2** 取 $F_n=\{0,n\}$，求集合极限，直接说明它满足命题181.2的命中和避开紧集条件。

</div>

<div data-mb-exercise="ch181-ex03">

**181.3** 对 $F_{2n}=\{0,1\}$、$F_{2n-1}=\{0,2\}$，分别求 Kuratowski 上极限与下极限，并判断是否收敛。

</div>

<div data-mb-exercise="ch181-ex04">

**181.4** 在实线上取 $F_n=\{n\}$，证明其截断距离函数在每个紧集上一致趋于常值1，而全实线上的一致收敛不成立。

</div>

<div data-mb-exercise="ch181-ex05">

**181.5** 在无限离散空间 $\mathbb N$ 上使用不同点距离为 $1/2$ 的度量，令 $F_n=\{n\}$。证明集合 Kuratowski 收敛到空集，但截断距离不点态收敛到空集的截断距离，说明真度量假设的作用。

</div>
