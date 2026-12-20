# 第九章　乘积空间零集与几乎处处截面

在单位正方形里画出对角线 $y=x$。固定横坐标，沿竖直方向看，对角线只留下一个点，长度是零。再看正方形的左边界：大多数竖直截面是空集，唯独在 $x=0$ 处，截面是整个单位区间。对角线和左边界的面积都是零，可见零面积并不要求每一条竖直截面都没有长度。

现在从左边界上任取一些点。如果把零面积集合的所有子集都纳入可测范围，这些点仍然构成一个零面积集合。但是，在 $x=0$ 处留下的那批点，作为直线上的集合，未必有 Lebesgue 长度。这里有两个不同的问题：截面能不能测，以及能测的截面有多大。要把两者分清，必须说明在哪个 $\sigma$ 代数里取截面，也必须说明哪些坐标可以例外。

## 9.1 从截面长度读出乘积测度

**约定 9.1（截面）。** 沿用定义 7.3 的记号：$E_x=\{y\in Y:(x,y)\in E\}$，$E^y=\{x\in X:(x,y)\in E\}$。它们分别是 $Y$、$X$ 的子集，可以为空。

**命题 9.2（积可测集的截面）。** 设 $(X,\mathcal A)$ 和 $(Y,\mathcal B)$ 是可测空间，记 $\mathcal P=\mathcal A\otimes\mathcal B$。若 $E\in\mathcal P$，则对所有 $x\in X$ 有 $E_x\in\mathcal B$，对所有 $y\in Y$ 有 $E^y\in\mathcal A$。

**证明。** 命题 7.6 同时给出了可测性与切片公式；其中可测性不需要测度。收集同时满足这两个截面条件的集合 $E$。全集 $X\times Y$ 满足条件。取截面与可数并相容，也与取补相容：在积空间取补后，两个方向的截面分别是在 $Y$ 和 $X$ 中取补。因此收集到的集合构成一个 $\sigma$ 代数。对矩形 $A\times B$，其中 $A\in\mathcal A$、$B\in\mathcal B$，固定 $x$ 得到 $B$ 或空集，固定 $y$ 得到 $A$ 或空集。这个 $\sigma$ 代数包含所有生成矩形，因而包含 $\mathcal P$。

**定理 9.3（零测的截面判据）。** 设 $(X,\mathcal A,\mu)$ 和 $(Y,\mathcal B,\nu)$ 都是 $\sigma$ 有限测度空间，$\rho=\mu\otimes\nu$ 是第七章的积测度。若 $E\in\mathcal P=\mathcal A\otimes\mathcal B$，则 $x\mapsto\nu(E_x)$ 和 $y\mapsto\mu(E^y)$ 分别是 $\mathcal A$ 可测和 $\mathcal B$ 可测的非负扩展实值函数，并且
$$
\rho(E)=\int_X \nu(E_x)\,d\mu(x)=\int_Y\mu(E^y)\,d\nu(y).
$$
因此，$\rho(E)=0$、$\nu(E_x)=0$ 对 $\mu$ 几乎所有 $x$ 成立、$\mu(E^y)=0$ 对 $\nu$ 几乎所有 $y$ 成立，这三个条件等价。这里的“几乎所有”指在相应因子的某个可测零集之外。

**证明。** 可测性与积分等式直接来自命题 7.6，也可对 $\mathbf 1_E$ 使用定理 7.7 的 $\sigma$ 有限 Tonelli 公式。练习 7.3 已说明非负可测函数 $u$ 的积分为零等价于 $u=0$ 几乎处处：一方向考察 $\{u\ge 1/k\}$，另一方向用引理 6.3.2 在例外零集上置零。把这个判据分别用于两个截面测度函数，即得所述等价。

若已知 $\rho(E)=0$，也可以用定理 8.4 的 Fubini 公式：两个因子 $\sigma$ 有限，$\mathbf 1_E$ 积可测且绝对可积。但反过来从截面判断 $\rho(E)$ 时，还不知道 $\mathbf 1_E$ 是否可积，不能先用这个版本。

## 9.2 对角线和左边界

记 $I=[0,1]$，$\mathcal L$ 为 $I$ 上的 Lebesgue $\sigma$ 代数，$\lambda$ 为长度测度。这里把通常的 Lebesgue 长度构造作为先修：实线上的外测度 $\lambda^*(A)$ 由覆盖 $A$ 的可数族开区间的总长度取下确界得到，其 Carathéodory 可测集包含 Borel 集，区间测度等于长度。在 $I$ 上取这一测度的限制，单点测度为零，由定理 2.9 知 $\lambda$ 完备。

**例题 9.4（对角线的零测性）。** 证明 $\Delta=\{(t,t):t\in I\}$ 属于 $\mathcal L\otimes\mathcal L$，并求 $(\lambda\otimes\lambda)(\Delta)$。

**解。** 对正整数 $n$ 和 $0\le k<2^n$，令 $J_{n,k}=[k2^{-n},(k+1)2^{-n}]$。则
$$
\Delta=\bigcap_{n\ge1}\ \bigcup_{k=0}^{2^n-1}(J_{n,k}\times J_{n,k}).
$$
每一层的小区间都覆盖 $I$，所以对角线上的点属于每一层的并。反过来，若 $(x,y)$ 属于右端，则在每一层，$x,y$ 都落在同一个长为 $2^{-n}$ 的区间，故 $|x-y|\le 2^{-n}$ 对所有 $n$ 成立，只能有 $x=y$。右端由可测矩形作可数运算得到，因而 $\Delta$ 积可测。

现在可以用定理 9.3：每个 $\Delta_x=\{x\}$ 的长度都是零，所以对角线的乘积测度为零。方块覆盖也给出直接的面积估计：第 $n$ 层的 $2^n$ 个方块各有面积 $2^{-2n}$，故对角线的测度不超过 $2^{-n}$。方块的边界有重叠不影响这个上界。

**例题 9.5（零面积但有一条长截面）。** 求 $L=\{0\}\times I$ 的乘积测度及其两种截面。

**解。** 回看练习 7.3 的左边界例：这里把两个因子都换成完备的 Lebesgue 测度，矩形计算仍相同。由定理 7.2，$(\lambda\otimes\lambda)(L)=\lambda(\{0\})\lambda(I)=0$。竖直截面 $L_0=I$ 的长度为 $1$，其余竖直截面为空；对每个 $y\in I$，水平截面 $L^y=\{0\}$ 的长度为零。定理 9.3 中的“几乎所有”不能换成“所有”。

## 9.3 先完成因子，还是先取乘积

**定义 9.6（测度的完成）。** 对测度空间 $(Z,\mathcal F,m)$，把所有能用 $F_-,F_+\in\mathcal F$ 夹住、且满足
$$
F_-\subseteq E\subseteq F_+,\qquad m(F_+\setminus F_-)=0
$$
的 $E\subseteq Z$ 收入 $\overline{\mathcal F}$，并令 $\bar m(E)=m(F_-)$。所得 $(Z,\overline{\mathcal F},\bar m)$ 称为原测度空间的完成。

夹逼的两端测度相等。若有两组夹逼，每组的下端都包含于另一组的上端，所以赋给 $E$ 的值与选取无关。取补时交换两端再取补；取可数并时分别并起两端，新差集包含于原差集的并，仍然零测。故 $\overline{\mathcal F}$ 是 $\sigma$ 代数。若被夹的集合两两不交，其下端也两两不交，对下端取并便得到 $\bar m$ 的可数可加性。由定义，完成后的零集恰是原可测零集的子集：一方面可取夹逼的上端作零测覆盖，另一方面可用空集和零测覆盖作夹逼。因此 $\bar m$ 已是完备测度。

**命题 9.7（两种次序的比较）。** 设 $(X,\mathcal A,\mu)$、$(Y,\mathcal B,\nu)$ 都是 $\sigma$ 有限测度空间。记 $\mathcal P=\mathcal A\otimes\mathcal B$、$\rho=\mu\otimes\nu$，以及 $\mathcal Q=\overline{\mathcal A}\otimes\overline{\mathcal B}$、$q=\bar\mu\otimes\bar\nu$。则
$$
\mathcal P\subseteq\mathcal Q\subseteq\overline{\mathcal P},
\qquad q=\bar\rho|_{\mathcal Q}.
$$
若再完成 $(X\times Y,\mathcal Q,q)$，则 $\overline{\mathcal Q}=\overline{\mathcal P}$，且 $\bar q=\bar\rho$。

**证明。** 原来的生成矩形仍是 $\mathcal Q$ 的生成矩形，所以有第一处包含。对 $A\in\overline{\mathcal A}$、$B\in\overline{\mathcal B}$，按定义 9.6 取夹逼 $A_-\subseteq A\subseteq A_+$、$B_-\subseteq B\subseteq B_+$。矩形 $A\times B$ 夹在 $A_-\times B_-$ 和 $A_+\times B_+$ 之间。这两个原可测矩形的差包含于
$$
((A_+\setminus A_-)\times Y)\ \cup\ (X\times(B_+\setminus B_-)).
$$
第一条带在 $A_+\setminus A_-$ 之外的竖直截面都是空集，第二条带在 $B_+\setminus B_-$ 之外的水平截面都是空集。由定理 9.3，两条带都是 $\rho$ 零集。因此 $A\times B\in\overline{\mathcal P}$，再取生成的 $\sigma$ 代数就得到第二处包含。

在原来的有限测度集 $X_n,Y_n$ 内，若 $A\subseteq X_n$、$B\subseteq Y_n$，上述夹逼和有限矩形公式给出
$$
\bar\rho(A\times B)=\rho(A_-\times B_-)=\bar\mu(A)\bar\nu(B).
$$
完成后的因子仍由这些有限测度集穷尽。在每个 $X_n\times Y_n$ 上，$q$ 和 $\bar\rho|_{\mathcal Q}$ 的限制都是有限测度，并在生成矩形上相等。由定理 7.2 的有限情形，两者在每个这样的矩形上相等；由测度的从下连续性，它们在整个 $\mathcal Q$ 上相等。

最后，$\overline{\mathcal P}$ 中集合的原夹逼也是 $\mathcal Q$ 中的夹逼，且差仍为零测，故 $\overline{\mathcal P}\subseteq\overline{\mathcal Q}$。反过来，$\overline{\mathcal Q}$ 中集合的夹逼两端属于 $\overline{\mathcal P}$，差是 $\bar\rho$ 零集。被夹集合是下端与这个零集的某个子集之并，由 $\bar\rho$ 的完备性属于 $\overline{\mathcal P}$。两个完成测度都取夹逼下端的值，故相等。

**例题 9.8（完备因子的积仍可能不完备）。** 在例题 9.4 的单位正方形上，找出属于 $\overline{\mathcal L\otimes\mathcal L}$、却不属于 $\mathcal L\otimes\mathcal L$ 的零集。这里的完成相对于 $\lambda\otimes\lambda$。

**解。** 先取一个不属于 $\mathcal L$ 的集合 $V\subseteq I$。具体地，把差为有理数的两个点归入同一类，用选择公理从每类取一个代表，组成 $V$。当 $r$ 遍历 $\mathbb Q\cap[-1,1]$ 时，平移集 $V+r$ 两两不交：若 $v+r=w+s$，则 $v,w$ 属于同一类，只能有 $v=w$，继而 $r=s$。这些平移集的并覆盖 $I$，因为任一点与其代表的差都在 $\mathbb Q\cap[-1,1]$；这个并也包含在 $[-1,2]$ 内。

若 $V\in\mathcal L$，它在实线上也 Lebesgue 可测，所有平移集都可测且有相同测度。这里的平移不变性来自本章采用的区间覆盖外测度：平移保持覆盖长度，把 Carathéodory 判据的测试集一同平移也不改变判据。若共同测度为零，并集不能覆盖 $I$；若共同测度为正，可数可加性使并集的测度无穷大，又与并集包含在 $[-1,2]$ 内矛盾。因此 $V\notin\mathcal L$。

取 $E=\{0\}\times V$。它是例题 9.5 中零集 $L$ 的子集，故在完成的积空间中可测且零测。但 $E_0=V\notin\mathcal L$，由命题 9.2，$E\notin\mathcal L\otimes\mathcal L$。两个因子本来就完备，先完成因子并不能把这个集合纳入积 $\sigma$ 代数。

## 9.4 完成以后，哪些截面仍可测

**命题 9.9（完成积测度下的几乎处处截面）。** 设 $(X,\mathcal A,\mu)$、$(Y,\mathcal B,\nu)$ 都是 $\sigma$ 有限测度空间，$\mathcal P=\mathcal A\otimes\mathcal B$，$\rho=\mu\otimes\nu$。对每个 $E\in\overline{\mathcal P}$，存在 $S\in\mathcal A$、$T\in\mathcal B$，满足 $\mu(S)=\nu(T)=0$，使得
- 对每个 $x\notin S$，$E_x\in\overline{\mathcal B}$；
- 对每个 $y\notin T$，$E^y\in\overline{\mathcal A}$。

在例外集外分别取截面测度 $\bar\nu(E_x)$、$\bar\mu(E^y)$，在 $S,T$ 上分别填零，所得函数 $g,h$ 分别为 $\mathcal A$ 可测和 $\mathcal B$ 可测，且
$$
\bar\rho(E)=\int_X g\,d\mu=\int_Y h\,d\nu.
$$
特别地，若 $\bar\rho(E)=0$，则两个方向的截面分别在几乎所有坐标处可测且零测，截面测度取在完成后的因子中。反之，只要其中一个方向有这个性质，就有 $\bar\rho(E)=0$。

**证明。** 按定义 9.6 取 $E_-,E_+\in\mathcal P$，使 $E_-\subseteq E\subseteq E_+$ 且 $\rho(E_+\setminus E_-)=0$。把定理 9.3 用于差集 $E_+\setminus E_-$，得到两方向的可测零例外集 $S,T$。对 $x\notin S$，有
$$
(E_-)_x\subseteq E_x\subseteq (E_+)_x,\qquad
\nu((E_+)_x\setminus(E_-)_x)=0.
$$
两端由命题 9.2 属于 $\mathcal B$。因此 $E_x$ 在完成后可测，且 $\bar\nu(E_x)=\nu((E_-)_x)$。对 $y\notin T$，夹住 $E^y$ 的两端 $(E_-)^y,(E_+)^y$ 属于 $\mathcal A$，差为 $\mu$ 零集，故 $\bar\mu(E^y)=\mu((E_-)^y)$。

所以 $g,h$ 分别由定理 9.3 给出的可测函数 $x\mapsto\nu((E_-)_x)$、$y\mapsto\mu((E_-)^y)$ 在可测例外集上填零而得。由引理 6.3.2，这样的改动保持可测性，也不改变非负积分。定理 9.3 给出两个积分都等于 $\rho(E_-)=\bar\rho(E)$。再用该定理证明中的非负积分零测判据，就得到最后的结论；判断截面是否零测时，要把填零的例外集也排除。

## 习题

[查看本章题解](SOLUTIONS.md#第九章)

<div data-mb-exercise="ch09-ex01">

**练习 9.1**　在单位正方形中，令
$$
E=\{(x,y)\in I^2:x-y\in\mathbb Q\}\cup(\{0\}\times I).
$$
证明 $E\in\mathcal L\otimes\mathcal L$，求两个方向的全部截面及 $(\lambda\otimes\lambda)(E)$。在哪些坐标处，截面长度不为零？

</div>

<div data-mb-exercise="ch09-ex02">

**练习 9.2**　设 $\Delta$ 是单位正方形的对角线。能否找到 $A,B\in\mathcal L$，使 $\lambda(I\setminus A)=\lambda(I\setminus B)=0$，同时 $\Delta\cap(A\times B)=\varnothing$？把你的结论与定理 9.3 中“几乎所有”的量词作比较。

</div>

<div data-mb-exercise="ch09-ex03">

**练习 9.3**　对任意 $W\subseteq I$，令 $D_W=\{(t,t):t\in W\}$。证明
$$
D_W\in\mathcal L\otimes\mathcal L\quad\Longleftrightarrow\quad W\in\mathcal L.
$$
再找一个 $W$，使 $D_W$ 的每个截面都是 Lebesgue 可测零集，但 $D_W$ 不属于 $\mathcal L\otimes\mathcal L$。它是否属于完成后的积 $\sigma$ 代数？

</div>

<div data-mb-exercise="ch09-ex04">

**练习 9.4**　设 $X$ 至多可数，$\mathcal A$ 是 $X$ 的幂集，$\mu$ 是其上的测度且每个单点的测度都有限。设 $(Y,\mathcal B,\nu)$ 是 $\sigma$ 有限测度空间。沿用命题 9.7 的 $\mathcal P,\mathcal Q$，记 $X_0=\{x\in X:\mu(\{x\})=0\}$。证明 $E\subseteq X\times Y$ 属于 $\overline{\mathcal P}$，当且仅当 $E_x\in\overline{\mathcal B}$ 对每个 $x\in X\setminus X_0$ 成立。由此说明，$\mathcal Q=\overline{\mathcal P}$ 当且仅当 $X_0=\varnothing$ 或 $\overline{\mathcal B}$ 是 $Y$ 的幂集。

</div>

<div data-mb-exercise="ch09-ex05">

**练习 9.5**　在第一个 $I$ 上用 Lebesgue 测度 $\lambda$，在第二个 $I$ 上用定义在幂集上的计数测度 $\kappa$。取例题 9.8 的不可 Lebesgue 可测集 $V\subseteq I$，令 $E=\Delta\cap(I\times V)$。说明 $\kappa$ 不 $\sigma$ 有限，验证 $E$ 积可测，并分别求出 $x\mapsto\kappa(E_x)$、$y\mapsto\lambda(E^y)$，判断这两个函数各自是否可测。它与练习 7.5 中两个逐次积分值不同的现象有什么区别？

</div>
