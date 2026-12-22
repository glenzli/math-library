# 第八章　闭凸神经、alpha 滤过与偏移的持久性

上一章从圆盘是否有共同点得到一张 Čech 复形。现在要问：如果真正关心的是圆盘并集中的孔，这张只记交集的表有没有丢掉东西？而且随着半径变化，不能只要求每个时刻的孔数相同，还要能认出哪个孔一直延续。我们先为闭凸覆盖构造一对同伦逆，并检查它们在扩大覆盖时怎样相容。随后把每个圆盘削到只保留离自身圆心最近的一部分：并集仍然一样，所需的单形却可能少许多。这是 alpha 滤过能替代 Čech 滤过的原因。

## 8.1 用共同交点构造神经到并集的映射

设 $\mathcal A=(A_i)_{i\in I}$ 是 $\mathbb R^d$ 中的有限族紧凸半代数集，允许一些空集，记 $U_{\mathcal A}=\bigcup_i A_i$。这里半代数只要求能以有限多个多项式等式、不等式和布尔运算描述；闭球和线性半空间的交属于这一类。**神经** $N(\mathcal A)$ 的非空单形是满足
$$
A_J=\bigcap_{i\in J} A_i\ne\varnothing
$$
的非空有限指标集 $J\subset I$，并附上空单形。用 $|N(\mathcal A)|$ 表示几何实现，不将它与原空间里的圆心凸包混同。

**定理 8.1（闭凸神经及其自然性）。** 给每个非空单形 $J$ 任选 $p_J\in A_J$，把神经重心细分中的顶点 $J$ 送到 $p_J$，在链单形上作仿射延拓。所得映射
$$
h_{\mathcal A}:|\operatorname{sd}N(\mathcal A)|\longrightarrow U_{\mathcal A}
\tag{8.1}
$$
是同伦等价。对应的同调同构不依赖这些点的选择。若在同一指标集上 $A_i\subseteq B_i$ 对每个 $i$ 成立，则两个神经的包含和两个并集的包含给出的同调方块可交换。

**证明。** $\operatorname{sd}$ 表示重心细分，其单形是一条非空单形的严格包含链。对链 $J_0\subsetneq\cdots\subsetneq J_q$，所有 $p_{J_j}$ 都在 $A_{J_0}$，凸性保证它们的仿射单形留在同一集合中；各面上的仿射公式相合，故 (8.1) 有定义且连续。为求同伦逆，使用半代数三角剖分定理的如下情形：紧半代数集和其内部有限族闭半代数子集，可同时由一个有限单纯复形及若干子复形实现。见 [Bochnak、Coste、Roy, Real Algebraic Geometry，定理 9.2.1](https://doi.org/10.1007/978-3-662-03718-8)；这一输入也写在 [Bauer 等，Lemma 4.9](https://arxiv.org/pdf/2203.03571#page=29)。剖分的几何实现同胚到原集合，不要求子集真的由直边围成。

取这样的三角剖分 $\theta:|K|\to U_{\mathcal A}$，使每个 $A_i$ 对应于子复形 $K_i$。对 $K$ 中每个非空单形 $\tau$ 置
$$
I(\tau)=\{i:\tau\in K_i\}.
$$
它非空，因为取 $\tau$ 相对内部的点，至少落在一个 $K_i$ 的实现里；子复形只要包含这个点就必含整个 $\tau$。且 $\tau\subseteq\tau'$ 蕴含 $I(\tau')\subseteq I(\tau)$。所以重心顶点 $\tau\mapsto I(\tau)$ 反向读包含链，得到一个到 $\operatorname{sd}N(\mathcal A)$ 的单纯映射；允许链中若干项的像重合。经 $\theta$ 的逆及细分的标准识别，记所得映射为 $g:U_{\mathcal A}\to|\operatorname{sd}N(\mathcal A)|$。

在 $K$ 的一条细分链 $\tau_0\subsetneq\cdots\subsetneq\tau_q$ 中，任取 $i\in I(\tau_q)$。原点 $\theta(x)$ 和 $h_{\mathcal A}g(\theta(x))$ 都落在 $A_i$：前者因为 $\tau_q$ 在 $K_i$ 中，后者因为每个 $I(\tau_j)$ 都含 $i$。于是两者的直线同伦沿每条链都留在并集中。这条直线公式全域一致，故 $h_{\mathcal A}g\simeq\mathrm{id}$。

反向复合不能随便用直线画在神经里。对神经细分的一条链 $J_0\subsetneq\cdots\subsetneq J_q$，考虑所有包含 $J_0$ 的神经单形所成的偏序集。其链复形 $C_{J_0}\subseteq\operatorname{sd}N(\mathcal A)$ 是以顶点 $J_0$ 为锥顶的锥：在任一链前均可添上最小元 $J_0$。原链本身在此锥内。又 $h_{\mathcal A}$ 把原链送入 $A_{J_0}$，而 $\theta^{-1}(A_{J_0})$ 是 $\bigcap_{i\in J_0}K_i$ 的实现；在其中的细分链上，每个 $I(\tau)$ 都包含 $J_0$。所以 $g h_{\mathcal A}$ 也把原链送进同一个锥。如果换成原链的一个面，新最小元更大或相等，其锥是旧锥的子复形。于是可按原单形的维数逐层构造同伦：在每个 $\sigma\times[0,1]$ 的边界，两个端面已有原映射，侧面由低维步骤给定，整个边界的像都在同一个锥内。用锥收缩延拓到这个柱体，有限多个柱体在公共面上相合。得到 $g h_{\mathcal A}\simeq\mathrm{id}$。

最后，若仅在同一覆盖中更换所有 $p_J$，两套映射在每条链的像都落在 $A_{J_0}$，可用直线相连。若 $A_i\subseteq B_i$，则对来自 $N(\mathcal A)$ 的链，$h_{\mathcal A}$ 后接并集包含、以及神经包含后接 $h_{\mathcal B}$，两个像都落在 $B_{J_0}$；同一条直线公式给出同伦。诱导到同调就得到所说的方块。若并集为空，神经实现也为空，结论按空同调理解。更一般的闭凸覆盖和不同标签的自然性可参照 [Bauer、Kerber、Roll 与 Rolle，定理 3.9](https://arxiv.org/pdf/2203.03571#page=23)。

## 8.2 削去多余的球帽

给定非空有限 $X\subset\mathbb R^d$，对每个 $x\in X$ 定义闭 Voronoi 区
$$
V_x=\{z:|z-x|\le|z-y|\text{ 对所有 }y\in X\},\qquad
A_x(r)=V_x\cap\overline B(x,r).
\tag{8.2}
$$
平方距离的比较相减后只剩仿射不等式，所以 $V_x$ 是有限个闭半空间的交；$A_x(r)$ 紧、凸且半代数。令 $\operatorname{Alpha}_r(X)=N((A_x(r))_{x\in X})$，这里采用**抽象神经**的定义，即使共球退化也不改规则。本书的参数是普通半径 $r$；若使用平方半径作过滤值，条形码端点也要随之换标尺。

**命题 8.2（alpha 与 Čech 的持久同调相同）。** 对所有 $r\ge0$，有
$$
\bigcup_{x\in X} A_x(r)=U_r(X),
\qquad
\operatorname{Alpha}_r(X)\subseteq\operatorname{Cech}_r(X).
\tag{8.3}
$$
第二个包含在每层诱导各阶同调的同构，并与所有半径包含相容。因此两个滤过在各阶有相同的条形码，也就是偏移空间的持久条形码。

**证明。** 若 $z\in U_r(X)$，它至少离一个输入点不超过 $r$。在有限集合 $X$ 中取离 $z$ 最近的 $x$，那么 $z\in V_x$ 且 $|z-x|\le r$，故 $z\in A_x(r)$。反向显然。标签相同而 $A_x(r)\subseteq\overline B(x,r)$，所以有神经包含。用定理 8.1 比较这两份覆盖，同调方块的下方是同一并集的恒等映射，两个竖箭头是同构，所以神经包含也诱导同构。两种神经的半径包含本来就保持顶点，方块因而同时适用于整条滤过。对 Čech，只在有限个 (7.2) 的半径发生变化；对 alpha，任意 $\sigma\ne\varnothing$ 若 $\bigcap_{x\in\sigma} V_x$ 非空，就在其中取一点距某个 $x_0\in\sigma$ 的最小可能值作为出生半径。最小值存在，因为交集闭且距离在无穷远发散；在交集里各 $x\in\sigma$ 到该点的距离相同，所以这个半径正好是 (8.2) 的首次共同交点。若交集为空则单形不会进入。故 alpha 也只在有限个半径变化，第六章的区间分解适用。

不取半径限制的 $N((V_x)_{x\in X})$ 叫作这里的 Delaunay 神经；alpha 是它的逐层子复形。一般位置下可把这种结构与 Delaunay 三角剖分对应，参见 [Edelsbrunner 的 alpha shapes 综述](https://research-explorer.ista.ac.at/download/3311/11408/2010_AlphaShapes.pdf#page=6)。若在平面上有四个 Voronoi 区共点，抽象神经可以含三维单形，不能宣称它已经按圆心嵌在平面里。不改变定义便可覆盖该退化情形，也不应为消除维数异常而直接扔掉这个单形。

## 8.3 让半径吸收点云扰动

对同一欧氏空间内的两个非空有限点云 $X,Y$，定义 Hausdorff 距离
$$
\delta=d_{\rm H}(X,Y)
=\max\bigl\{\max_{x\in X}\min_{y\in Y}|x-y|,\
              \max_{y\in Y}\min_{x\in X}|y-x|\bigr\}.
$$
若 $z\in U_r(X)$，先取 $x\in X$ 使 $|z-x|\le r$，再取 $y\in Y$ 使 $|x-y|\le\delta$。得 $|z-y|\le r+\delta$，故
$$
U_r(X)\subseteq U_{r+\delta}(Y),\qquad
U_r(Y)\subseteq U_{r+\delta}(X).
\tag{8.4}
$$
这些是空间中的实际包含，所以往返正是扩大 $2\delta$ 的原包含。负半径给空偏移，从空集出发的箭头也满足同样的往返条件。取普通同调得到 $\delta$-交错。由定理 8.1 及命题 8.2，可把它搬回到两份 Čech 或两份 alpha 滤过。再用定理 6.5，可知其各阶条形码的瓶颈距离不超过 $\delta$。这里比较的是同一环境内的偏移和球半径，不是第五章只知道抽象距离时的 Rips 直径阈值。

还要区分两种包含。固定点云只增大半径，alpha 复形确有顶点恒等的单纯包含。若改变点云，即使 $X\subset Y$，$Y$ 的新点也可能截掉某些旧 Voronoi 区的交集，旧 alpha 单形未必是新 alpha 单形。此时 (8.4) 仍存在，不是靠错误的顶点包含，而是先在偏移上作映射，再用自然同构在同调上读回。

## 习题

[查看本章题解](SOLUTIONS.md#第八章)

<div data-mb-exercise="ch08-ex01">

**练习 8.1。** 把 $[-1,1]$ 用闭凸集 $A_1=[-1,0]$ 和 $A_2=[0,1]$ 覆盖。写出它的神经与 (8.1) 的显式映射，取 $p_{\{1\}}=-1,p_{\{2\}}=1$。再证明不存在一组连续非负函数 $w_1,w_2$ 满足 $w_1+w_2=1$ 且 $w_i$ 在 $A_i$ 外为零。两项结论为何并不矛盾？

</div>

<div data-mb-exercise="ch08-ex02">

**练习 8.2。** 把 $0,2,5$ 看作平面横轴上的三个点，写出它们的三个 Voronoi 区；确定哪些边会进入 alpha 滤过、何时进入。比较两端点间的边在 Čech 里的出生，并分别列出两种滤过的零维条形码。

</div>

<div data-mb-exercise="ch08-ex03">

**练习 8.3。** 对单位正方形四顶点，求两对对角点的 Voronoi 区交集。判定 alpha 滤过中整个四点单形出现的半径。若在这一刻只删掉这个三维单形而保留它的全部面，会添出哪一维的伪同调类？取 $\mathbb F_2$ 系数解释，不能仅凭「画在平面上」判断。

</div>

<div data-mb-exercise="ch08-ex04">

**练习 8.4。** 在平面上取 $X=\{(-1,0),(1,0)\}$ 及 $Y=X\cup\{(0,0)\}$。证明 $X\subset Y$ 并不诱导 alpha 复形的顶点包含。仍可由 $U_r(X)\subseteq U_r(Y)$ 得到零维持久模的映射；分 $0\le r<1/2$、$1/2\le r<1$、$r\ge1$，以连通分支作基写出这张图的逐层映射。

</div>

<div data-mb-exercise="ch08-ex05">

**练习 8.5。** 令 $X=\{(-a,0),(a,0)\}$，$Y=\{(-a-\delta,0),(a+\delta,0)\}$，其中 $a>\delta>0$。求两点云的 Hausdorff 距离和球半径标尺下的 Čech 零维条形码，直接检查瓶颈匹配，说明 §8.3 中的常数 $1$ 不能减小。

</div>
