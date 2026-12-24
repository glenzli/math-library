# 第五十二章　只记一列距离，怎样确定这真来自某个非空闭集

一个闭集可能无法用有限几个端点、区间或方程描述，但给出空间中的一个点，就可以询问它离闭集有多远。当我们将这类读数排成可数序列时，两列不同的闭集能够被区分；更重要的是，我们可以判断一份距离表是否确实来自某个闭集。仅仅让数值满足 Lipschitz 不等式还不够：所有读数恒为一也满足它，却未必有任何零点。本章补上一条要求可以逐渐靠近真正零点的条件，并用完备性从近似读数恢复闭集。由此能把非空闭集本身组织成一个 Polish 空间。

前置：[闭值的开集命中与可测选择](13_closed_valued_measurable_selection.md)、[Polish 空间中的标准 Borel 结构](11_standard_borel_spaces_and_cardinality_classification.md)。

## 52.1 固定稠密坐标与距离数据

设 $(X,d)$ 为非空完备可分度量空间，固定一列稠密点 $(q_n)_{n\ge1}$，允许重复。令 $\operatorname{CL}(X)$ 表示非空闭子集的集合。对 $F\in\operatorname{CL}(X)$，记
$$
d(x,F)=\inf_{y\in F}d(x,y),\qquad
J(F)=(d(q_n,F))_{n\ge1}\in[0,\infty)^{\mathbb N}.
$$
不假设距离一定由某个最近点取得。由三角不等式，
$$
|d(x,F)-d(y,F)|\le d(x,y).
$$
因此稠密坐标决定全部距离值。又因为 $F$ 闭，$F=\{x:d(x,F)=0\}$，所以 $J$ 单射。

**定理 52.1（距离码的准确刻画）。** 给定一列有限非负实数 $a=(a_n)_{n\ge1}$，它等于某个非空闭集的 $J(F)$ 当且仅当满足下列两类条件：
$$
|a_n-a_m|\le d(q_n,q_m)\qquad(n,m\ge1),
\tag{52.1}
$$
以及对每个固定的 $n\ge1$ 和正有理数 $\varepsilon$，存在 $m\ge1$ 使
$$
a_m<\varepsilon,\qquad
d(q_n,q_m)<a_n+\varepsilon .
\tag{52.2}
$$
第二式中 $n$ 是当前要核对的读数槽；可更换的 $m$ 是附近低读数点的见证，两者不是同一个量词。

**证明。** 真正的距离表满足 (52.1)。对于 (52.2)，从闭集中选一点 $z$ 使 $d(q_n,z)<a_n+\varepsilon/2$，再选稠密点 $q_m$ 距 $z$ 小于 $\varepsilon/2$。则 $a_m\le d(q_m,z)<\varepsilon$，并且 $d(q_n,q_m)<a_n+\varepsilon$。

反过来，(52.1) 让 $q_n\mapsto a_n$ 成为一个非负的 $1$-Lipschitz 函数；若稠密列重复了一点，其各读数也由 (52.1) 相等。它唯一连续延拓为 $a:X\to[0,\infty)$：对趋近 $x$ 的稠密点列，读数是实 Cauchy 列，两列逼近可交错比较，从而极限不依赖列的选择，Lipschitz 性也传到极限。

现在固定一个要恢复的坐标 $q_n$，以及正有理数 $\delta$。令 $\varepsilon_j=2^{-j}\delta$（$j\ge0$）。先用 (52.2) 选稠密点 $y_0$，使 $a(y_0)<\delta$ 且 $d(q_n,y_0)<a_n+\delta$。已选到 $y_j$ 后，再将 (52.2) 用在它的坐标上，取 $y_{j+1}$ 使
$$
a(y_{j+1})<\varepsilon_{j+1},\qquad
d(y_j,y_{j+1})<a(y_j)+\varepsilon_{j+1}
                            <\varepsilon_j+\varepsilon_{j+1}.
$$
后一个界可求和，总和是 $3\delta$，且尾和趋零。故 $y_j$ Cauchy，由原空间完备性有极限 $z\in X$。连续性给 $a(z)=0$；由三角不等式又得到 $d(q_n,z)\le a_n+4\delta$。

令 $F=a^{-1}(\{0\})$。它是闭集，刚才为任意一个固定坐标的构造已经给出非空性。对每个 $x\in X$ 与 $z\in F$，由 Lipschitz 性有 $a(x)\le d(x,z)$，故 $a(x)\le d(x,F)$；而刚才的近似对每个坐标与任意小的 $\delta$ 都成立，给出 $d(q_n,F)\le a_n$。于是两函数在稠密点上相等，连续后处处相等。$\square$

所以关键的不只是读数有没有接近零，还要使低读数点跟当前待解释的数值真的相容。不满足完备性时，这份逐段缩短的路径可能在原空间之外才收敛。

## 52.2 为什么这些闭集形成 Polish 空间

Wijsman 拓扑定义为使所有映射 $F\mapsto d(x,F)$（$x\in X$）连续的最弱拓扑。由于统一的 Lipschitz 控制，单凭所有 $F\mapsto d(q_n,F)$ 就能产生同样的拓扑：固定任意 $x$，以 $q_n$ 逼近时，距离函数在所有 $F$ 上的误差统一不超过 $d(x,q_n)$，故连续函数的一致极限仍连续。

**定理 52.2（Polish 性与 Effros Borel）。** 上述 Wijsman 拓扑使 $\operatorname{CL}(X)$ 成为 Polish 空间，且它的 Borel $\sigma$-代数恰是由所有开集命中测试
$$
\{F:F\cap O\ne\varnothing\}\qquad(O\subseteq X\text{ 开})
$$
生成的 Effros Borel 结构。

**证明。** 依定义，$J$ 是从该拓扑到距离表像空间的同胚。环境空间 $[0,\infty)^{\mathbb N}$ 是 Polish 空间，具体可用完备乘积度量
$$
D(a,b)=\sum_{n\ge1}2^{-n}\min\{1,|a_n-b_n|\}.
$$
(52.1) 给闭条件；对固定 $n,\varepsilon$，(52.2) 给关于各个 $m$ 的开条件之并。于是全部条件的交是 $G_\delta$ 集（度量空间的闭集本身也是 $G_\delta$）。

为明确为什么这里称 Polish，可以给一个新的完备相容度量。如果像空间为 $\bigcap_j O_j$、各 $O_j$ 为环境中的开集且补集非空，就在 $D$ 上加上
$$
\sum_{j\ge1}2^{-j}\min\left\{1,
\left|\frac1{D(a,Z\setminus O_j)}-\frac1{D(b,Z\setminus O_j)}\right|\right\},
\qquad Z=[0,\infty)^{\mathbb N}.
$$
在该交集内各分母严格为正；项的连续性及统一尾界保证新度量相容。一个新度量的 Cauchy 列在原环境也 Cauchy，而它在任一固定 $j$ 的倒数距离读数是实 Cauchy 列，不可能趋于无穷。故环境中的极限仍在每个 $O_j$ 内，再用有限初项与统一尾界可知它在新度量下收敛。若某个 $O_j=Z$ 直接略去该项即可；可分性来自可数基的子空间。由此得 Polish 性。

最后对基球 $B(q_n,r)$（$r>0$ 有理），命中测试等价于 $d(q_n,F)<r$。因此所有开集命中测试都是 Wijsman Borel，因为任意开集是这些基球的可数并。反向，每个距离坐标的实开射线逆像正是命中测试；所有这些射线生成实数的 Borel 集，因而生成距离表的 Borel 结构。两种结构相同。$\square$

经典原论文参见 [Beer](https://doi.org/10.2307/2048792)。从这里可看出，以不同的完备相容度量来记录同一 Polish 空间时，所得 Wijsman 拓扑不一定相同，但只要它们诱导相同的底空间开集，其 Effros Borel 结构便相同。若还要允许空闭集，可以在 Borel 层加入一个额外的单点类别；空集由“不命中整个空间”单独识别，而本章没有用有限实数距离码表示空集。

## 习题

<div data-mb-exercise="ch52-ex01">

**52.1** 若 $X$ 是有限非空离散空间，且度量为异点距离一，说明每份合法距离表的读数应当是什么、至少有哪些读数，并用 (52.1)–(52.2) 证明这一结论。

</div>

<div data-mb-exercise="ch52-ex02">

**52.2** 在无限可数的同一离散度量上令 $F_n=\{n\}$。求它的距离表在环境乘积空间中的极限，指出为何不来自非空闭集。这说明原环境度量直接限制到像上未必完备。

</div>

<div data-mb-exercise="ch52-ex03">

**52.3** 改用不完备的 $(0,1)$ 及通常距离，取 $F_n=\{1/(n+1)\}$。验证其极限距离表满足两类条件，但无法在这个空间中恢复非空闭集。坏在哪一步？

</div>

<div data-mb-exercise="ch52-ex04">

**52.4** 若 $F_n$ 在 Wijsman 拓扑下趋于 $F$，且 $x_n\to x$，证明当 $x_n\in F_n$ 对每个 $n$ 成立时，必有 $x\in F$。

</div>

<div data-mb-exercise="ch52-ex05">

**52.5** 给定同一个非空 Polish 空间上的两个完备相容度量。证明用它们各自构造的非空闭集距离表即便数值不同，恒等映射仍是两对应 Borel 空间间的 Borel 同构。

</div>
