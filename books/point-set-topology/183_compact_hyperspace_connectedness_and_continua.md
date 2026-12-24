# 第一百八十三章　紧超空间的连通性与连续体子空间

在紧度量空间中，可以把每个非空紧子集视为一个点，用 Hausdorff 距离描述这些集合之间的接近。本章比较原空间与整个紧子集超空间的连通性，并研究只保留非空紧连通子集所形成的子空间。有限点集的参数化和稠密性给出一般连通性结论，而 Hausdorff 极限保持紧连通性使连续体子空间本身成为紧空间。

## 183.1 有限点集的连续参数化

设 $(X,d)$ 为非空紧度量空间。记 $\mathcal K(X)$ 为其所有非空紧子集，以 Hausdorff 距离 $d_H$ 作为度量（第21章），即
$$
d_H(A,B)=\max\left(\sup_{x\in A}d(x,B),\ \sup_{y\in B}d(y,A)\right).
$$
对每个整数 $k\ge1$，定义
$$
\mathcal F_k(X)=\{A\subseteq X:1\le |A|\le k\}.
$$
因为有限子集紧，$\mathcal F_k(X)$ 是 $\mathcal K(X)$ 的子空间。可用坐标映射
$$
s_k:X^k\to\mathcal F_k(X),\qquad
s_k(x_1,\ldots,x_k)=\{x_1,\ldots,x_k\}
\tag{183.1}
$$
产生所有这些有限集合，其中允许坐标重复，所以包含点数小于 $k$ 的情形。

**命题183.1。** 映射 (183.1) 在 $X^k$ 的最大度量与 Hausdorff 度量之间为1-Lipschitz，且满射。因此 $\mathcal F_k(X)$ 紧；若 $X$ 连通（或道路连通），则 $\mathcal F_k(X)$ 连通（或道路连通）。

**证明。** 对两组输入 $x=(x_i),y=(y_i)$，令 $r=\max_i d(x_i,y_i)$。每个 $x_i$ 与 $s_k(y)$ 中至少一个点 $y_i$ 的距离不超过 $r$，故 $\sup_{a\in s_k(x)}d(a,s_k(y))\le r$。交换两组输入，另一方向也不超过 $r$，所以
$$
d_H(s_k(x),s_k(y))\le \max_{1\le i\le k}d(x_i,y_i).
$$
满射性来自用全部有限点填充坐标，并在其不足 $k$ 时重复其中一点。紧空间的有限积紧，故连续满射的像 $\mathcal F_k(X)$ 紧。连通性或道路连通性分别来自有限积保持相应性质及连续像定理。$\square$

注意这里并未宣称 $\mathcal F_k(X)$ 与有序的积 $X^k$ 同胚。不同顺序的坐标以及不同的重复方式会给出同一个集合，映射通常是多对一的。

## 183.2 紧子集超空间的连通性

**定理183.2。** 非空紧度量空间 $X$ 连通，当且仅当 $\mathcal K(X)$ 连通。

**证明。** 若 $X$ 连通，由命题183.1，所有 $\mathcal F_k(X)$ 连通，且
$$
\mathcal F_1(X)\subseteq\mathcal F_2(X)\subseteq\cdots.
$$
任取 $x_0\in X$，每一个这样的子空间都含 $\{x_0\}$，所以它们的并 $\mathcal F_{\mathrm{fin}}(X)$ 连通。这是因为若并被分成两个不交的相对开且非空部分，则每个包含公共点的连通子空间都只能完全落在包含该点的部分，矛盾。

又 $\mathcal F_{\mathrm{fin}}(X)$ 在 $\mathcal K(X)$ 中稠密：任意 $A\in\mathcal K(X)$ 和 $\varepsilon>0$，由 $A$ 紧可在 $A$ 内选有限的 $\varepsilon$ 网 $A_0\subseteq A$，使每个 $a\in A$ 距 $A_0$ 小于 $\varepsilon$。因 $A_0\subseteq A$，另一方向距离为零，故 $d_H(A_0,A)\le\varepsilon$。于是 $\mathcal K(X)$ 是一个连通集合的闭包，而连通集合的闭包连通，得到充分性。

反向若 $X$ 不连通，则可写成两个不交的非空开闭子集 $U,V$ 的并。于是令
$$
\mathcal U=\{A\in\mathcal K(X):A\subseteq U\}.
$$
按 Vietoris 拓扑中包含开集的子基条件，$\mathcal U$ 开；其补恰为 $\{A:A\cap V\ne\varnothing\}$，也开。由于 $U,V$ 均非空，$\mathcal U$ 与其补均非空（分别取 $U,V$ 中的单点集）。所以 $\mathcal K(X)$ 不连通。$\square$

这一定理中从有限集合稠密性得来的闭包结论只涉及连通性，不能将最后一步直接换成“道路连通集合的闭包道路连通”，因为后者一般错误。因此若原空间道路连通，我们能立即断言每个有限子集空间 $\mathcal F_k(X)$ 道路连通，但对于整个 $\mathcal K(X)$ 的道路连通，需要另外的论证而非本证明。

## 183.3 Hausdorff 极限保持紧连通性

在连续体理论中，非空紧且连通的度量空间称为连续体（单点也包括在内）。定义
$$
\mathcal C(X)=\{A\in\mathcal K(X):A\text{ 连通}\}.
$$

**定理183.3。** 若 $A_j\in\mathcal C(X)$ 且 $A_j\to A$ 在 Hausdorff 度量下成立，其中 $A\in\mathcal K(X)$，则 $A$ 连通。所以 $\mathcal C(X)$ 是 $\mathcal K(X)$ 的闭子空间，并且当 $X$ 紧度量时它紧。

**证明。** 若 $A$ 不连通，则存在两个不交非空的相对开闭子集 $C,D$ 使 $A=C\sqcup D$。由于 $A$ 紧，$C,D$ 紧。考虑两者间距离
$$
\delta=\min_{x\in C,y\in D}d(x,y)>0.
$$
最小值存在是因为 $C\times D$ 紧、距离连续；若等于0，则两集有公共点，矛盾。取 $\varepsilon=\delta/3$，令 $U=\{x:d(x,C)<\varepsilon\}$、$V=\{x:d(x,D)<\varepsilon\}$，它们为不交开集，且 $A\subset U\cup V$。当 $d_H(A_j,A)<\varepsilon$ 时，每个 $A_j$ 中点距 $A$ 小于 $\varepsilon$，故在 $U\cup V$ 内。并且任选 $x\in C$ 与 $y\in D$，由另一方向的 Hausdorff 距离控制，$A_j$ 分别有距 $x,y$ 小于 $\varepsilon$ 的点，所以同时命中 $U,V$。于是 $A_j$ 被两个不交、非空的相对开集 $A_j\cap U$、$A_j\cap V$ 分开，矛盾。

所以极限连通。因为 $\mathcal K(X)$ 为度量空间，序列闭性等价于闭性，故 $\mathcal C(X)$ 闭。第21章保证 $\mathcal K(X)$ 紧，闭子空间 $\mathcal C(X)$ 因此也紧。$\square$

该命题并不意味着 Hausdorff 极限保持道路连通、光滑性或其他额外结构；这里所证明的只是紧子集的普通连通性。紧性与两组闭子集之间正距离是证明的关键。

## 183.4 实区间的连续体空间

设 $X=[a,b]$（$a<b$）采用通常度量。其任何非空紧连通子集必为闭区间 $[u,v]$，其中 $a\le u\le v\le b$（可以为单点）。实际上它的最小值 $u$ 与最大值 $v$ 存在，连通子集不能遗漏二者之间的点，否则被一个中间点分开。

对两个区间 $[u,v]$ 与 $[u',v']$，可直接计算
$$
d_H([u,v],[u',v'])=\max(|u-u'|,|v-v'|).
\tag{183.2}
$$
先证上界：令 $r$ 为右端，所有 $[u,v]$ 的点落在 $[u'-r,v'+r]$ 中，因此距另一闭区间不超过 $r$；反向相同。下界来自左端点差和右端点差：若 $u\le u'$，则 $u$ 到另一集合距离为 $u'-u$，若反向则交换两集；右端点同理。于是 Hausdorff 距离至少是两差的最大值。

所以 $\mathcal C([a,b])$ 等距于平面闭三角形
$$
\{(u,v)\in\mathbb R^2:a\le u\le v\le b\}
$$
配以最大度量。特别它道路连通，因为三角形为凸集。这个具体模型说明，即便原空间是一维区间，其连续体超空间也可具有二维的参数结构。

## 习题

<div data-mb-exercise="ch183-ex01">

**183.1** 取 $X=[0,1]$，检查 $\mathcal F_2(X)$ 的满射参数化 (183.1)，并说明点对交换后所得集合为何不变。

</div>

<div data-mb-exercise="ch183-ex02">

**183.2** 对有限离散空间 $X=\{a,b,c\}$，计算非空紧子集数，并利用连通性定理说明 $\mathcal K(X)$ 不连通。

</div>

<div data-mb-exercise="ch183-ex03">

**183.3** 在实区间 $[0,1]$ 内，取 $A_n=\{k/n:0\le k\le n\}$。证明 $A_n$ 在 Hausdorff 距离下趋于整个区间，并说明这不违背定理183.3。

</div>

<div data-mb-exercise="ch183-ex04">

**183.4** 在 $X=[0,3]$ 内计算闭区间 $[0,2]$ 与 $[1,3]$ 的 Hausdorff 距离，并利用端点三角形模型给出它们之间一条连续路径。

</div>

<div data-mb-exercise="ch183-ex05">

**183.5** 证明若紧度量空间 $X$ 全不连通（每个连通子集至多一个点），其连续体空间 $\mathcal C(X)$ 与 $X$ 等距，并写出正反映射。

</div>
