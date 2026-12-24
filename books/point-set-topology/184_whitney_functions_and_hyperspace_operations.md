# 第一百八十四章　超空间中的并运算与 Whitney 尺度函数

将紧子集视为超空间中的点后，可以研究并集、交集、直径等集合运算的连续性。然而这些操作的稳定性不同：并集对 Hausdorff 距离连续，交集则可能突然消失。仅用直径衡量集合大小也无法严格区分包含关系。本章建立这些基本算子的性质，再构造一个连续且严格随真包含增加的 Whitney 函数，为紧子集超空间提供更加细致的尺度。

## 184.1 并运算的 Lipschitz 控制

设 $(X,d)$ 为非空紧度量空间，$\mathcal K(X)$ 仍表示其非空紧子集的 Hausdorff 超空间。两个非空紧集的并仍为非空紧集，因此可定义
$$
J:\mathcal K(X)\times\mathcal K(X)\to\mathcal K(X),\quad J(A,B)=A\cup B.
$$

**命题184.1。** 对任意 $A,B,C,D\in\mathcal K(X)$，
$$
d_H(A\cup B,C\cup D)
\le\max(d_H(A,C),d_H(B,D)).
\tag{184.1}
$$
所以并运算连续（对积空间采用最大度量时为1-Lipschitz）。

**证明。** 记右端为 $r$。若 $x\in A$，则 $d(x,C\cup D)\le d(x,C)\le r$；若 $x\in B$，同理由 $D$ 估计。因此所有 $A\cup B$ 的点距 $C\cup D$ 至多 $r$。反过来，若 $y\in C$ 则距 $A\cup B$ 不超过距 $A$ 的距离，若 $y\in D$ 则用 $B$，也均至多 $r$。按 Hausdorff 距离定义取两个方向的上确界并取最大值得 (184.1)。$\square$

对有限个集合的并可重复应用该命题，得到共同的最大距离上界。然而将无限多个紧子集直接作并，未必仍紧，因此不能仅凭这个有限恒等式就将并运算推广到任意无限族。

## 184.2 交集运算为何不连续

两个非空紧集的交可能为空，所以交运算一般不能作为 $\mathcal K(X)^2$ 到 $\mathcal K(X)$ 的全域函数。即使限制在交非空的输入上，也无法保证交运算连续。

例如在 $X=[0,2]$ 中取
$$
A_n=[0,1]\cup\{2-1/n\},\qquad B_n=\{0,2\}
\quad(n\ge2).
$$
有 $A_n$ Hausdorff 趋向 $A=[0,1]\cup\{2\}$，$B_n=B=\{0,2\}$ 恒定。但每个 $A_n\cap B_n=\{0\}$，而 $A\cap B=\{0,2\}$，Hausdorff 距离始终为2。交集虽始终非空，其极限仍新增了一个原来没有共同命中的点。

不过交集满足一项单向的极限控制。

**命题184.2。** 若 $A_n\to A,B_n\to B$ 在 Hausdorff 距离下成立，且递增指标 $n_j$ 对应点列 $x_j\in A_{n_j}\cap B_{n_j}$ 收敛至 $x$，则 $x\in A\cap B$。特别若 $A\cap B=\varnothing$，则 $A_n\cap B_n$ 对所有充分大的 $n$ 为空。

**证明。** 因 $x_j\in A_{n_j}$，
$$
d(x,A)\le d(x,x_j)+d(x_j,A)
\le d(x,x_j)+d_H(A_{n_j},A)\to0.
$$
由 $A$ 闭知 $x\in A$。对 $B$ 同理得 $x\in B$。若 $A\cap B=\varnothing$ 而无穷多个 $A_n\cap B_n$ 非空，可从其中各选一点，得到递增指标对应的点列；由 $X$ 紧度量，可再取一列收敛子列。前半结论使其极限属于 $A\cap B$，矛盾。$\square$

第一项结论说明交集不能在极限中跑到两个极限集合之外；但交集中的点可以只在极限才出现，前面的例子正展示这一差异。因此只有单向上极限包含，不应把它误认为双向 Hausdorff 收敛结论。

## 184.3 直径函数及其不足

对非空紧集 $A$，定义
$$
\operatorname{diam}A=\max_{x,y\in A}d(x,y).
$$
最大值由 $A\times A$ 紧保证存在。记 $r=d_H(A,B)$。对任意 $x,y\in A$，因 $B$ 紧可取 $x',y'\in B$ 分别与 $x,y$ 的距离不超过 $r$，则
$$
d(x,y)\le d(x,x')+d(x',y')+d(y',y)
\le 2r+\operatorname{diam}B.
$$
在 $A$ 上取最大值，交换两集合就得
$$
|\operatorname{diam}A-\operatorname{diam}B|\le2d_H(A,B).
\tag{184.2}
$$
直径因此在紧超空间上连续，且包含关系 $A\subseteq B$ 保证 $\operatorname{diam}A\le\operatorname{diam}B$。但真包含不一定导致严格增加，例如 $A=\{0,2\}\subsetneq B=[0,2]$，二者直径都为2。为了更严格地刻画包含，需要使用不止一个距离观测方向。

## 184.4 构造 Whitney 函数

称一个函数 $\mu:\mathcal K(X)\to[0,\infty)$ 为 Whitney 函数，若它连续、对每个单点集 $\{x\}$ 有 $\mu(\{x\})=0$，且
$$
A\subsetneq B\quad\Longrightarrow\quad\mu(A)<\mu(B).
\tag{184.3}
$$
一般不要求所有不同的不可比较集合具有不同函数值。

**定理184.3。** 每个非空紧度量空间的紧超空间存在 Whitney 函数，而且可选成关于 Hausdorff 距离的 Lipschitz 函数。

**证明。** 因 $X$ 紧度量，可取一个可数稠密点列 $(p_j)_{j\ge1}$（有限空间也可允许重复）。对 $A\in\mathcal K(X)$ 定义各距离方向的振幅
$$
\omega_j(A)=\max_{x\in A}d(p_j,x)-\min_{x\in A}d(p_j,x).
$$
最大、最小值存在，且 $0\le\omega_j(A)\le\operatorname{diam}X$。若 $r=d_H(A,B)$，由距离函数1-Lipschitz 以及紧集上的最近点存在可知
$$
\left|\max_{x\in A}d(p_j,x)-\max_{y\in B}d(p_j,y)\right|\le r
$$
（先对 $A$ 上任一点取 $B$ 上一个距离不超过 $r$ 的最近点，再交换）。最小值的差也至多 $r$，证明同理。因此 $|\omega_j(A)-\omega_j(B)|\le2r$。定义
$$
\mu(A)=\sum_{j=1}^\infty2^{-j}\omega_j(A).
\tag{184.4}
$$
各项由 $2^{-j}\operatorname{diam}X$ 控制，所以级数一致收敛，并给
$$
|\mu(A)-\mu(B)|\le2d_H(A,B).
$$
若 $A$ 为单点，则所有振幅均为0，故 $\mu(A)=0$。

为证严格包含关系，若 $A\subsetneq B$，取 $b\in B\setminus A$，由于 $A$ 闭，$\delta=d(b,A)>0$。选 $p_j$ 使 $d(p_j,b)<\delta/3$。这给
$$
\min_{x\in A}d(p_j,x)\ge\delta-d(p_j,b)>2\delta/3,\qquad
\min_{x\in B}d(p_j,x)\le d(p_j,b)<\delta/3.
$$
同时 $\max_B d(p_j,\cdot)\ge\max_A d(p_j,\cdot)$，故 $\omega_j(B)>\omega_j(A)$。对所有其他指标，包含关系也保证 $\omega_i(B)\ge\omega_i(A)$。因为第 $j$ 项权重严格正，所以 $\mu(B)>\mu(A)$。这完成证明。$\square$

$\mu$ 的数值依赖选择的稠密列和度量，并不是唯一规范的“体积”。它的主要性质是对包含关系始终严格增加。特别将它限制到连续体空间 $\mathcal C(X)$ 后仍连续，且保留这一包含性质；但是不同的不可比较连续体可能具有相同的 $\mu$ 值。

## 习题

<div data-mb-exercise="ch184-ex01">

**184.1** 在实线上取 $A=\{0,2\},B=\{1\},C=\{1/2,2\},D=\{2\}$，计算并运算不等式 (184.1) 的两边，判断是否取等。

</div>

<div data-mb-exercise="ch184-ex02">

**184.2** 在 $X=[0,1]$ 内取 $A_n=\{0\}$、$B_n=\{1/n\}$。证明各交集为空但两极限的交集非空，并说明这不违反命题184.2。

</div>

<div data-mb-exercise="ch184-ex03">

**184.3** 取 $A=[0,1]$ 与 $B=[-t,1+t]$（$t>0$），在包含二者的紧大区间中计算 Hausdorff 距离及直径差，验证式 (184.2) 的系数2可以取等。

</div>

<div data-mb-exercise="ch184-ex04">

**184.4** 设 $X$ 为三个点 $a,b,c$ 的离散空间，不同点距离均为1。用周期稠密列 $p_1=a,p_2=b,p_3=c,p_4=a,\ldots$ 构造 (184.4)，计算 $\mu(\{a,b\})$ 和 $\mu(X)$。

</div>

<div data-mb-exercise="ch184-ex05">

**184.5** 证明对定理184.3构造的 $\mu$，有 $\mu(A)=0$ 当且仅当 $A$ 为单点；若 $X$ 含至少两个点，则 $\mu(X)>0$，且 $X$ 是唯一使 $\mu$ 达到最大值的紧子集。

</div>
