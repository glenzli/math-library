# 第一章　从点对的邻近关系得到拓扑

在实直线上，给定一个正数作为误差，可以在每个点问同一个问题。它与另一个点的距离是否小于这个误差？若把坐标压进有限区间，每一点附近的开集可以保持原样，而两处很远的坐标可能开始满足原先不满足的误差比较。要看清变化，需要把每条误差规则写成同时作用于所有点对的关系。

## 1.1　把误差规则写成集合关系

设 $X$ 是非空集合。记 $\Delta_X=\{(x,x):x\in X\}$。对 $U,V\subseteq X\times X$，用 $U^{-1}=\{(y,x):(x,y)\in U\}$ 表示反向关系，并用

$$
U\circ V=\{(x,z):\text{存在 }y\in X\text{ 使 }(x,y)\in V\text{ 且 }(y,z)\in U\}
$$

表示先作 $V$ 再作 $U$。

**定义 1.1（一致结构）。** $X$ 上的一致结构 $\mathcal U$ 是一个非空的关系族，满足下列条件。

1. 每个 $U\in\mathcal U$ 包含 $\Delta_X$。
2. 若 $U\in\mathcal U$ 且 $U\subseteq V\subseteq X\times X$，则 $V\in\mathcal U$。两个成员的交仍在 $\mathcal U$ 中。
3. 若 $U\in\mathcal U$，则 $U^{-1}\in\mathcal U$。
4. 对每个 $U\in\mathcal U$，存在 $V\in\mathcal U$ 使 $V\circ V\subseteq U$。

称 $U\in\mathcal U$ 为一个**邻近关系**（entourage）。若 $\mathcal B\subseteq\mathcal U$ 中总能找到包含于指定 $U\in\mathcal U$ 的成员，称 $\mathcal B$ 为一组基本邻近关系。可把条件 4 中的 $V$ 缩为 $V\cap V^{-1}$，从而随时选取对称关系。这些条件也可用 $X\times X$ 上的滤子来表述。 [Wodzicki，*Notes on Uniform Structures*，定义 2.1](https://math.berkeley.edu/~wodzicki/H104.F13/UniformStructure-alt.pdf#page=11)

若 $d$ 是 $X$ 上的度量，取 $U_\varepsilon=\{(x,y):d(x,y)<\varepsilon\}$（$\varepsilon>0$），定义 $\mathcal U_d$ 为所有包含某个 $U_\varepsilon$ 的关系。两条规则合用时可取较小的半径，反向关系仍满足同一个阈值。三角不等式给出 $U_{\varepsilon/2}\circ U_{\varepsilon/2}\subseteq U_\varepsilon$，所以这构成一致结构。若 $d$ 允许不同点的距离为零，同一构造对伪度量也成立。

## 1.2　每个点的邻域从同一族关系中读出

写 $U[x]=\{y:(x,y)\in U\}$。称 $O\subseteq X$ 为开集，若对每个 $x\in O$，有 $U\in\mathcal U$ 使 $U[x]\subseteq O$。空集和全体都满足这一条件。任意并保持它，有限交可用邻近关系的交来核对。因此这给出一个拓扑。

**命题 1.2（邻域与分离）。** 每一点 $x$ 处的 $U[x]$（$U\in\mathcal U$）构成邻域基。这个拓扑为 Hausdorff，当且仅当 $\bigcap_{U\in\mathcal U} U=\Delta_X$。

**证明。** 先证明固定的 $U[x]$ 确实是 $x$ 的邻域。令

$$
O=\{y:\text{存在 }V\in\mathcal U\text{ 使 }V[y]\subseteq U[x]\}.
$$

$O$ 包含 $x$（取 $V=U$），且 $O\subseteq U[x]$，因为所有邻近关系含对角线。若 $y\in O$，用 $V[y]\subseteq U[x]$ 并取 $W\in\mathcal U$ 使 $W\circ W\subseteq V$。对每个 $z\in W[y]$，有 $W[z]\subseteq V[y]$，因此 $z\in O$。这说明 $O$ 是开集，故 $U[x]$ 是 $x$ 的邻域。任一含 $x$ 的开集都含某个 $U[x]$，于是得到邻域基。

若交集是对角线，给 $x\ne y$ 选一条 $U$ 使 $(x,y)\notin U$。再取对称 $V$ 满足 $V\circ V\subseteq U$。若 $z\in V[x]\cap V[y]$，对称性给 $(z,y)\in V$，从而 $(x,y)\in U$，矛盾。因此这两个点有互不相交的邻域。若 $(x,y)$ 对某对不同点属于所有邻近关系，任一 $x$ 的开邻域都含 $y$，因而不能把两点分离。$\square$

交集恰为对角线时，也称一致结构**分离**。对度量产生的结构，$U_\varepsilon[x]$ 就是通常的开球，诱导拓扑一致。

## 1.3　同一拓扑允许不同的误差比较

对一致空间 $(X,\mathcal U)$、$(Y,\mathcal V)$，映射 $f:X\to Y$ **一致连续**，若对每个 $V\in\mathcal V$ 都有 $U\in\mathcal U$ 使

$$
(x,x')\in U\quad\Longrightarrow\quad (f(x),f(x'))\in V.
$$

在度量情形这正是通常的一致连续定义。它也蕴含诱导拓扑上的连续性，因为 $f$ 把 $U[x]$ 送入 $V[f(x)]$。对普通连续，允许在不同的 $x$ 处用不同的 $U$。

**例 1.3（把实轴压到有限区间）。** 在 $\mathbb R$ 上比较 $d(x,y)=|x-y|$ 和 $d_*(x,y)=|\arctan x-\arctan y|$。后者把 $\mathbb R$ 等距搬到开区间 $(-\pi/2,\pi/2)$。由于 $\arctan$ 是到这个区间的同胚，这两种度量诱导同一拓扑。然而 $d_*(x,y)\le d(x,y)$，故恒等映射从 $d$ 到 $d_*$ 一致连续。反向的恒等映射不一致连续。取 $x_j=j,y_j=j+1$，则 $d_*(x_j,y_j)\to0$，而 $d(x_j,y_j)=1$。同样，正整数列在 $d_*$ 下是 Cauchy 列，因为反正切值趋于 $\pi/2$，在 $d$ 下却不是。

第二章会把每条误差规则写成有限组坐标的相等关系。对坐标没有可数枚举的情形，一致结构仍可以直接定义。

## 1.4　习题

<div data-mb-exercise="usc-clipped-metric">

**习题 1.1。** 对度量 $d$，证明 $d_1(x,y)=\min\{1,d(x,y)\}$ 也是度量，且二者产生相同的一致结构。

</div>

<div data-mb-exercise="usc-pseudometric-fibers">

**习题 1.2。** 在 $\mathbb R^2$ 上取伪度量 $d((s,t),(u,v))=|s-u|$。求全部邻近关系的交。为何在诱导拓扑中，每个到 Hausdorff 空间的连续映射都在每条竖直纤维上取常值？

</div>

<div data-mb-exercise="usc-square-function">

**习题 1.3。** 在通常度量下，$x\mapsto x^2$ 连续。给出一列点对证明它在整条实轴上不一致连续。再证明它限制到任一 $[-M,M]$（$M>0$）后一致连续。

</div>

<div data-mb-exercise="usc-subspace">

**习题 1.4。** 若 $A$ 是一致空间 $X$ 的非空子集，证明由 $U\cap(A\times A)$ 构成基本邻近关系，产生一个 $A$ 上的一致结构。证明它诱导的拓扑是子空间拓扑。

</div>

<div data-mb-exercise="usc-equivalence-relation">

**习题 1.5。** 在 $\mathbb Z$ 上，以“同奇偶”作为唯一的基本邻近关系。验证它生成一致结构，列出所有开集，并说明诱导拓扑为何不是 Hausdorff。

</div>
