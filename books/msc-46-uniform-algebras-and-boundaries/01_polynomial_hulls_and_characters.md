# 第一章　边界上的函数为什么还能在孔里取值

把多项式只记录在单位圆周上，可以用圆周上的最大值衡量两份记录的差距。这样的测量只使用圆周数据，却也控制多项式在圆盘内部的全部取值。因此对记录作一致极限时，圆盘内的每一点仍能给出一个稳定而且保乘法的读数。本章先在任意平面紧集上找出所有这类读数，再把圆周的近似代数同圆盘内的解析函数对应起来，解释边界处处非零的函数为什么仍可能无法在代数中求逆。

## 1.1 一致函数代数与字符

设 $X$ 是非空紧 Hausdorff 空间。$C(X;\mathbb C)$ 使用上确界范数 $\|f\|_X=\sup_{x\in X}|f(x)|$ 与逐点乘法。一个**一致函数代数** $A\subseteq C(X;\mathbb C)$ 是包含常数、分离 $X$ 中各点且在上确界范数下闭的复子代数。闭性使 $A$ 成为含单位的交换 Banach 代数。

**字符**是 $A$ 上非零的复线性乘法泛函 $\chi:A\to\mathbb C$。乘法性与非零性给 $\chi(1)=1$。它自动满足 $|\chi(f)|\leq\|f\|_X$。事实上，若 $|\chi(f)|>\|f\|_X$，因 $\|f/\chi(f)\|_X<1$，Banach 代数中的几何级数给出 $1-f/\chi(f)$ 在 $A$ 中的逆。然而这个元素被 $\chi$ 送到零，与单位的字符值为一矛盾。因此字符均连续且范数为一。

沿用《泛函分析》第六十章定理 60.4 的外部输入，含幺交换复 Banach 代数的极大真理想恰为字符的核，且字符由核唯一确定。下面用字符描述极大理想空间，并取字符逐个作用于 $A$ 中元素所得的点态收敛拓扑。

## 1.2 平面紧集的多项式凸包

设 $K\subseteq\mathbb C$ 非空且紧。用 $P(K)$ 表示复多项式在 $K$ 上的限制在上确界范数中的闭包。因为常数和坐标函数 $z$ 都在其中，$P(K)$ 是一个一致函数代数。定义其**多项式凸包**

$$
\widehat K=\{w\in\mathbb C: |p(w)|\leq\|p\|_K\text{ 对每个复多项式 }p\text{ 成立}\}.
$$

它包含 $K$，是闭集，且由 $p(z)=z$ 测试可知有界，所以也是紧集。

**定理 1.1（$P(K)$ 的极大理想空间）。** $P(K)$ 的字符与 $\widehat K$ 中的点一一对应。对应于 $w$ 的字符把多项式限制 $p|_K$ 送到 $p(w)$。这给出 $\widehat K$ 与 $P(K)$ 极大理想空间的同胚。

**证明。** 对字符 $\chi$，令 $w=\chi(z|_K)$。复线性与乘法性给 $\chi(p|_K)=p(w)$，其连续范数界意味着 $w\in\widehat K$。反过来，若 $w\in\widehat K$，则 $p\mapsto p(w)$ 的值由 $p|_K$ 决定，因为对在 $K$ 上为零的多项式，定义不等式强迫 $p(w)=0$。同一不等式给出在多项式限制空间上的连续性，所以该泛函向 $P(K)$ 唯一延拓。逐点乘法对一致极限连续，故延拓保持乘法，且在 $1$ 上仍取一。坐标函数恢复 $w$，这就给出了双射与连续的反向映射。

对任意 $f\in P(K)$，取在 $K$ 上一致逼近它的多项式 $p_j$。在整个 $\widehat K$ 上，$|\chi_w(f)-p_j(w)|\leq\|f-p_j\|_K$，所以 $w\mapsto\chi_w(f)$ 是连续函数的一致极限。按字符的点态收敛拓扑，这证明从 $\widehat K$ 到极大理想空间的映射也连续。

多项式凸包可以包含 $K$ 围出的孔。设 $U$ 是 $\mathbb C\setminus K$ 的一个有界连通分支。其边界包含在 $K$ 中，因为若某个边界点在补集中，则它有一个完全落在补集中的小圆盘。该圆盘与 $U$ 相交，并且连通，因而全部包含在同一分支中，这与该点是边界点矛盾。对多项式 $p$，最大模原理给 $|p(w)|\leq\max_{\partial U}|p|\leq\|p\|_K$ 当 $w\in U$。所以整个 $U$ 都在 $\widehat K$ 中。

## 1.3 圆周记录与圆盘代数

令 $\mathbb D=\{|z|<1\}$，$\mathbb T=\{|z|=1\}$。由最大模原理，$\overline{\mathbb D}\subseteq\widehat{\mathbb T}$，再用 $p(z)=z$ 排除模大于一的点，故 $\widehat{\mathbb T}=\overline{\mathbb D}$。令

$$
A(\overline{\mathbb D})
=\{f\in C(\overline{\mathbb D};\mathbb C): f\text{ 在 }\mathbb D\text{ 内解析}\}.
$$

**命题 1.2（圆盘代数的边界记录）。** 限制到 $\mathbb T$ 给出 $A(\overline{\mathbb D})$ 到 $P(\mathbb T)$ 的保范数代数同构。在此对应下，极大理想空间为闭圆盘，点 $w$ 的理想由延拓后在 $w$ 取零的函数组成。

**证明。** 对 $f\in A(\overline{\mathbb D})$，最大模原理给 $\|f\|_{\overline{\mathbb D}}=\|f|_{\mathbb T}\|_{\mathbb T}$，尤其限制映射是单射。若多项式列在 $\mathbb T$ 上一致 Cauchy，把最大模原理用到两个多项式的差，便知它在闭圆盘上也一致 Cauchy。其极限在闭盘连续，由解析函数局部一致极限定理，它在开盘解析。故任意 $P(\mathbb T)$ 的元素均有这种延拓。

反过来，若 $f\in A(\overline{\mathbb D})$，取 $0<r<1$。$z\mapsto f(rz)$ 在半径 $1/r$ 内解析，故 Taylor 多项式在闭单位圆盘上一致逼近它。$f$ 在闭盘一致连续，所以 $f(rz)\to f(z)$ 在闭盘一致成立。两级逼近说明 $f|_{\mathbb T}\in P(\mathbb T)$。极大理想的描述由定理 1.1 得到。

例如坐标函数 $z$ 在 $\mathbb T$ 上处处非零，却在闭盘内部的字符 $\chi_0$ 下取零。因此它没有属于 $P(\mathbb T)$ 的逆。对一般 $f\in A(\overline{\mathbb D})$，若它在整个闭盘上无零点，倒数 $1/f$ 连续且在内盘解析，因而确实属于代数。一个元素 $f$ 的谱由使 $f-a1$ 在给定代数中不可逆的复数 $a$ 组成。

## 习题

<div data-mb-exercise="uniform-algebra-01-01">

**1.1** 若 $K=\{z_1,\ldots,z_m\}$ 是非空有限集合，证明 $P(K)=C(K;\mathbb C)$、$\widehat K=K$，并给出所有字符。

</div>

<div data-mb-exercise="uniform-algebra-01-02">

**1.2** 若 $K=\{|z-c|=R\}$，其中 $R>0$，计算 $\widehat K$。说明 $P(K)$ 中函数如何延拓到闭圆盘 $\{|z-c|\leq R\}$，并计算延拓的最大模与原上确界范数的关系。

</div>

<div data-mb-exercise="uniform-algebra-01-03">

**1.3** 证明 $\widehat{[-1,1]}=[-1,1]$。可用多项式 $T_0=1,T_1=z,T_{n+1}=2zT_n-T_{n-1}$。先把它在 $z=(\zeta+\zeta^{-1})/2$ 处的值写成 $\zeta$ 的函数，再分 $|\zeta|=1$ 与 $|\zeta|>1$ 讨论。

</div>

<div data-mb-exercise="uniform-algebra-01-04">

**1.4** 给定 $0<r<1$，令 $K_r=\{r\leq|z|\leq1\}$。计算 $P(K_r)$ 的极大理想空间，并证明限制到外圈将 $P(K_r)$ 与 $P(\mathbb T)$ 等距同构。

</div>

<div data-mb-exercise="uniform-algebra-01-05">

**1.5** 对 $a\in\mathbb C$，判断 $z-a$ 在 $P(\mathbb T)$ 中何时可逆。再求函数 $\zeta\mapsto\bar\zeta$ 到 $P(\mathbb T)$ 的上确界距离。

</div>
