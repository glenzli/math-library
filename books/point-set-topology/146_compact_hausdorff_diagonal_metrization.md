# 第一百四十六章　紧 Hausdorff 空间的对角线度量化

上一章说明了可数开覆盖虽然能够逐个区分不同点，但在一般拓扑空间中不一定足以恢复完整的邻域基。若空间紧且 Hausdorff，紧致性可以把对不同点的逐个排除变成有限次排除，再从可数覆盖中提取可数基。本章证明紧 Hausdorff 空间可度量恰等价于具有 $G_\delta$ 对角线，并给出另一条利用可数多个连续实值函数分离全部点的证明。两种证明分别揭示开覆盖细化和连续求值嵌入在这一结论中的作用。

## 146.1 将对角线开邻域缩进闭包

**引理146.1。** 设 $X$ 紧 Hausdorff 且具有 $G_\delta$ 对角线。则存在递减开集列 $(W_n)$ 在 $X\times X$ 中满足
$$
\Delta_X\subseteq W_n,\qquad
\overline{W_{n+1}}\subseteq W_n,\qquad
\bigcap_n\overline{W_n}=\Delta_X.
\tag{146.1}
$$

**证明。** 写 $\Delta_X=\bigcap_nG_n$，其中 $G_n$ 开。有限积 $X\times X$ 仍紧 Hausdorff，且对角线闭。因而该积空间正规，可对闭集与包含它的开集使用缩邻域性质。先令 $W_0=X\times X$。第 $n$ 步取开集
$$
\Delta_X\subseteq W_n\subseteq\overline{W_n}
\subseteq W_{n-1}\cap G_n,
$$
这是合法的，因为右端是包含对角线的开集。于是闭包内部嵌套，且所有 $\overline{W_n}$ 包含对角线，而它们的交包含于 $\bigcap_nG_n=\Delta_X$。两边包含给第三个等式。$\square$

这样的闭包嵌套比仅有对角线为开集之交更强。它将用于对某个点以外的紧集统一取有限覆盖，使较深一层邻域能同时排除所有不希望的点。

## 146.2 由对角线构造可数基

**定理146.2。** 若 $X$ 紧 Hausdorff 且有 $G_\delta$ 对角线，则 $X$ 第二可数。

**证明。** 对空空间结论显然。对非空空间取引理146.1 的 $W_n$。对于每个 $n$，由第145章的构造，对各点 $x$ 取开邻域 $V_{n,x}$ 使 $V_{n,x}\times V_{n,x}\subseteq W_n$。由于 $X$ 紧，每层可取有限子覆盖 $\mathcal V_n$。定义 $\mathcal B=\bigcup_n\mathcal V_n$，它至多可数。下面证明它是基。

固定任意开集 $O\subseteq X$ 和点 $x\in O$。考虑积空间中的紧集 $K=\{x\}\times(X\setminus O)$，由于 $X\setminus O$ 闭而紧，故 $K$ 紧；它与对角线不交。由 (146.1)，对每个点对 $(x,y)\in K$，至少存在某个 $n$ 使 $(x,y)\notin\overline{W_n}$。因此开集族 $((X\times X)\setminus\overline{W_n})_n$ 覆盖 $K$，由紧致性取有限子覆盖。由于 $\overline{W_n}$ 递减，补集递增，所以其中最大编号 $N$ 的一项已经覆盖 $K$，得到
$$
(\{x\}\times(X\setminus O))\cap \overline{W_N}=\varnothing.
$$
若 $K=\varnothing$，任取 $N$ 即可。特别地，对于任何 $y$，若 $(x,y)\in W_N$，则 $y\in O$。选择有限覆盖 $\mathcal V_N$ 中某个包含 $x$ 的成员 $V$。其平方 $V\times V$ 包含于 $W_N$，因此所有 $y\in V$ 满足 $(x,y)\in W_N$，从而 $V\subseteq O$。这证明了任意点的任意开邻域中都有一个 $\mathcal B$ 成员含该点，即 $\mathcal B$ 为可数基。$\square$

因此通过第10章 Urysohn 度量化定理可知，这类空间可度量。反过来任意度量空间均有 $G_\delta$ 对角线，由此在紧 Hausdorff 空间中得到等价。这一证明使紧性发挥作用的位置清晰可见：先将每层开覆盖缩成有限子覆盖，再一次性排除给定点以外的紧补集。

## 146.3 可数多个连续实函数的等价刻画

**定理146.3。** 对紧 Hausdorff 空间 $X$，以下三者等价：

1. $X$ 可度量。
2. $X$ 具有 $G_\delta$ 对角线。
3. 存在可数族连续函数 $f_j:X\to[0,1]$，能够分离不同点。

**证明。** $1\Rightarrow2$ 已由命题145.1给出。以下直接证 $2\Rightarrow3$。写 $\Delta_X=\bigcap_nG_n$，令
$$
C_n=(X\times X)\setminus G_n.
$$
每个 $C_n$ 是积紧空间中的闭集，故紧，并有 $\bigcup_n C_n=(X\times X)\setminus\Delta_X$。对于任意不同点 $x,y$，$X$ 为紧 Hausdorff 因而正规；取单点闭集 $\{x\},\{y\}$ 用 Urysohn 函数区分，得到连续 $f:X\to[0,1]$ 使 $f(x)\ne f(y)$。对任一这样的连续函数定义开集
$$
D_f=\{(u,v):f(u)\ne f(v)\}.
$$
它在积拓扑中开，并且所有这类开集覆盖积空间中的全部非对角点。将其限制到每个紧集 $C_n$，选择有限多个对应函数，使这些 $D_f$ 覆盖 $C_n$。对所有 $n$ 合并，所选函数族至多可数；任意不同点对都属于某一个 $C_n$，故必有其中某个函数将它们区分。于是得第三条。

最后证 $3\Rightarrow1$。将所给函数列记作 $(f_j)_{j\ge1}$（若有限则可增加任意常值函数）。定义
$$
d(x,y)=\sum_{j\ge1}2^{-j}|f_j(x)-f_j(y)|.
$$
各项值域有界，级数一致收敛，所以 $d$ 连续，且由绝对值差的三角不等式以及点分离性知 $d$ 是真正的度量。度量球在原拓扑中开，故恒等映射从原紧空间到新度量空间连续。它是集合双射；连续的紧空间到 Hausdorff 空间的双射是同胚，即两个拓扑相同。因此 $d$ 与原拓扑相容。若空间至多一个点，可直接使用唯一的零距离度量，结论也成立。$\square$

此处点分离函数族能保证相容性，额外依赖紧空间到 Hausdorff 空间的连续双射是同胚。一般空间的可数个连续点分离函数只给一个可能更粗的度量拓扑，如第144章习题中所示。

## 146.4 连续函数描述的对角线

上述条件还能表述为存在一个连续非负函数 $D:X\times X\to\mathbb R$，它的零集恰为 $\Delta_X$。若 $X$ 紧 Hausdorff 且 $\Delta_X$ 是 $G_\delta$，因为对角线闭，且 $X\times X$ 正规，由定理133.2 存在这样的函数。反过来任意连续实函数的零集为 $G_\delta$，故这一描述立即推出 $G_\delta$ 对角线。

这个函数 $D$ 不必满足三角不等式，也未必要对称；它本身可能不是度量。但它证明了对角线上的点与所有非对角点之间存在连续值的区分，并由紧性的度量化定理保证最终存在与原拓扑相容的真正度量。在定理146.3中构造出的 $d$ 给出的正是一个兼具三角不等式、对称性和相容性的这种函数。

## 习题

<div data-mb-exercise="ch146-ex01">

**146.1** 若 $X$ 紧 Hausdorff 且积空间的开集 $G$ 含对角线，证明存在有限开覆盖 $\mathcal V$ 使每个 $V\in\mathcal V$ 满足 $V\times V\subseteq G$。

</div>

<div data-mb-exercise="ch146-ex02">

**146.2** 对紧 Hausdorff 空间有递减对角线邻域闭包列 $\overline{W_n}$（交为对角线），固定 $x$ 及其开邻域 $O$，直接证明存在 $N$ 使 $\{y:(x,y)\in W_N\}\subseteq O$。

</div>

<div data-mb-exercise="ch146-ex03">

**146.3** 若紧 Hausdorff 空间存在一列连续函数 $f_j:X\to[0,1]$ 分离点，证明其对角线可写成 $\bigcap_{j,k\ge1}\{(x,y):|f_j(x)-f_j(y)|<1/k\}$，核对所有开集与计数条件。

</div>

<div data-mb-exercise="ch146-ex04">

**146.4** 在紧区间 $[0,1]$ 上取 $f_j(x)=x^j$（$j\ge1$）。证明它们分离点，并说明加权和度量 $d(x,y)=\sum_j2^{-j}|x^j-y^j|$ 给出原拓扑。

</div>

<div data-mb-exercise="ch146-ex05">

**146.5** 第35章的双箭头紧空间是紧 Hausdorff、第一可数但非度量化的空间。使用定理146.3判断其对角线是否为 $G_\delta$，并解释为何第一可数性不足以推出该条件。

</div>
