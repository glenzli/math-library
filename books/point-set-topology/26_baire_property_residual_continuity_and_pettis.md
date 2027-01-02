# 第二十六章　删掉一批拓扑上很薄的点，哪里还能读出连续性

有理数集的示性函数在实直线上处处不连续，但其在无理数子空间上的限制为常值连续函数。为刻画这种现象，本章用 Baire 范畴定义贫集及具有 Baire 性质的集合，证明函数在稠密子空间上的相对连续性判据，并讨论拓扑群同态的自动连续性。

## 26.1 薄集之外，一个 Borel 集只是开集

称 $A$ **无处稠密**，若 $\operatorname{int}(\overline A)=\emptyset$；称 $A$ **贫集**（meager），若可写成可数个无处稠密集的并。贫集的子集和可数并仍是贫集。称 $A$ **余贫**，若其补集为贫集。由第十一章的 Baire 定理，Polish 空间是 Baire 空间，即可数个稠密开集的交稠密；等价地，没有非空开集在整个空间中为贫集。贫性是由拓扑定义的范畴概念，与测度零集的概念不同。

**定义 26.1（Baire 性质）。** 若存在开集 $U$，使对称差 $A\triangle U$ 是贫集，称 $A$ 有 Baire 性质。

**命题 26.2（Borel 集具有 Baire 性质）。** 具有 Baire 性质的集合构成 $\sigma$-代数，包含所有开集以及所有贫集；因此也包含所有 Borel 集。

**证明。** 为每个 $A_j$ 选取与其相差贫集的开集 $U_j$，则 $(\bigcup_j A_j)\triangle(\bigcup_j U_j)$ 包含于 $\bigcup_j(A_j\triangle U_j)$，是贫集。取补集时，$X\setminus A$ 与 $X\setminus U$ 的对称差仍为原贫集。再以 $\operatorname{int}(X\setminus U)$ 代替闭集 $X\setminus U$，二者的差集为开集 $U$ 的边界。开集的边界是闭且无处稠密的集合：任一开集若包含于 $\overline U$，若非空则必与 $U$ 相交。因此补集也有 Baire 性质。任意贫集与空集相差贫集，开集与自身的对称差为空，结论成立。

**命题 26.3（唯一的正则开代表）。** 若 $X$ 是 Baire 空间，每个具有 Baire 性质的集都恰有一个正则开集 $U^*$ 与它相差贫集。正则开指 $U^*=\operatorname{int}(\overline{U^*})$。

**证明。** 由与给定集合相差贫集的开集 $U$ 出发，取 $U^*=\operatorname{int}(\overline U)$。有 $U\subseteq U^*\subseteq\overline U$，故 $\overline{U^*}=\overline U$，所以所得集合为正则开集；且 $U^*\setminus U$ 在 $U$ 的边界内，所以仍与原集合相差贫集。若两个开集 $U,V$ 的对称差为贫集，而 $U\not\subseteq\overline V$，则 $U\setminus\overline V$ 是非空开集，且包含在贫集 $U\triangle V$ 内，矛盾。交换两集合得到 $\overline U=\overline V$。当二者都正则开时，取闭包的内部即得二者相等。

## 26.2 一次删点就照顾目标空间的全部开集

**定理 26.4（稠密子空间上的连续代表）。** 设 $X$ 是 Baire 空间、$Y$ 第二可数，$f:X\to Y$。则以下两项等价：
1. 对 $Y$ 的每个开集 $V$，$f^{-1}(V)$ 有 Baire 性质。
2. $X$ 有稠密的 $G_\delta$ 子集 $G$，使 $f|_G:G\to Y$ 在相对拓扑下连续。

**证明。** 设 $Y$ 的可数拓扑基为 $(V_j)$。由第一项及可数选择，对每个 $f^{-1}(V_j)$ 选取与其相差贫集的开集 $U_j$。全部这些对称差的并仍为贫集，并可包含在可数个闭无处稠密集的并中（将各无处稠密集取闭包）。取这些闭无处稠密集的并集的补集，得 $G$ 为可数个稠密开集的交，由 Baire 性知它稠密，故为稠密 $G_\delta$。在 $G$ 上有
$$
(f|_G)^{-1}(V_j)=G\cap U_j .
$$
这些原像均为相对开集，而目标空间任一开集是基开集的并，故其原像也是相对开集，所以 $f|_G$ 连续。若 $X$ 还是 Polish，上一章又说明这个 $G$ 赋予相对拓扑后仍是 Polish。

反过来，设第二项成立。写 $G$ 为可数开集的交；由于 $G$ 稠密，每个这样的开集都稠密，故 $X\setminus G$ 贫。对任意目标开集 $V$，由 $f|_G$ 连续，有环境开集 $U$ 使 $(f|_G)^{-1}(V)=U\cap G$。因此 $f^{-1}(V)\triangle U$ 包含在 $X\setminus G$ 中，因此该原像具有 Baire 性质。

在这一定理中，$f$ 在 $G$ 上的连续性是指相对拓扑下的连续性。取 $f=\mathbf1_{\mathbb Q}$，可令 $G=\mathbb R\setminus\mathbb Q$，但 $f$ 作为定义在整个实直线上的函数仍处处不连续。任何 Borel 可测的 $f$ 都符合第一项，因为命题 26.2 已证明每个 Borel 集都有 Baire 性质。

## 26.3 群运算有时把“近似开”变成真连续

**引理 26.5（Pettis 的范畴引理）。** 设 $G$ 是 Baire 拓扑群。若 $A\subseteq G$ 有 Baire 性质且不是贫集，则乘积集 $AA^{-1}$ 包含单位元的某个开邻域。

**证明。** 取开集 $U$，使 $A\triangle U$ 为贫集；$A$ 不贫，故 $U$ 非空。取 $x\in U$，由群平移的连续性，可取单位元的开邻域 $V$，满足 $Vx\subset U$。对任意 $g\in V$，点 $gx$ 同时属于 $U$ 与 $gU$，故 $W=U\cap gU$ 是非空开集。$W\setminus A$ 与 $W\setminus gA$ 分别包含在 $A\triangle U$ 及其左平移中，都是贫集。若 $W$ 中不存在同时属于 $A$ 与 $gA$ 的点，则该非空开集被上述两个贫集之并覆盖，矛盾。因此有 $a=gb$，其中 $a,b\in A$，即 $g=ab^{-1}\in AA^{-1}$。此论证适用于每个 $g\in V$。

**推论 26.6（同态的自动连续性）。** 设 $G$ 是 Baire 拓扑群，$H$ 是第二可数拓扑群。若同态 $f:G\to H$ 对每个开集的原像有 Baire 性质（例如 $f$ 为 Borel 可测），则 $f$ 连续。

**证明。** 给定 $H$ 中单位元的开邻域 $U$，由乘法与求逆的连续性，选开邻域 $W$ 使 $WW^{-1}\subset U$。$f(G)$ 作为第二可数空间的子空间仍第二可数，故是 Lindelöf 空间（任意开覆盖有可数子覆盖）。将开集族 $\{hW:h\in f(G)\}$ 限制到 $f(G)$，可取可数个平移所得开集覆盖 $f(G)$。为每个平移元选取一个原像 $g_j\in G$，令 $A=f^{-1}(W)$，得到 $G=\bigcup_j g_jA$。若 $A$ 贫，整个非空 Baire 群将被可数个贫集覆盖，矛盾。故由引理有单位元的开邻域 $V\subseteq AA^{-1}$，进而 $f(V)\subseteq WW^{-1}\subset U$。这证明同态在单位元处连续；由群平移的连续性即得处处连续。

范畴引理与同态连续性的原始背景可参见 [Pettis，On Continuity and Openness of Homomorphisms in Topological Groups](https://doi.org/10.2307/1969471)。证明中使用的是余贫集合在非空开集内确有公共点，与概率独立性无关。

## 26.4 习题

<div data-mb-exercise="ch26-ex01">

令 $A=((0,1)\cup(1,2))\setminus\mathbb Q$，作为实线子集。求它唯一的正则开代表，说明为什么原来的两个开区间之并不是正则开的。

</div>

<div data-mb-exercise="ch26-ex02">

对 $f=\mathbf1_{\mathbb Q}$，证明它是 Borel 可测，在一个稠密 $G_\delta$ 子空间上连续，但作为实线上的函数处处不连续。

</div>

<div data-mb-exercise="ch26-ex03">

设 $X$ 为 Polish 空间，$(f_j:X\to Y_j)_{j\ge1}$ 是可数个 Borel 可测函数，各 $Y_j$ 第二可数。证明存在同一个稠密 Polish 子空间 $G\subseteq X$，使所有 $f_j|_G$ 同时连续；再说明到积 $\prod_jY_j$ 的联合映射在 $G$ 上连续。

</div>

<div data-mb-exercise="ch26-ex04">

设 $A$ 是 Borel 的实数加法子群。证明它或者是贫集，或者等于整条实线。为什么稠密的 $\mathbb Q$ 不与这个结论矛盾？

</div>

<div data-mb-exercise="ch26-ex05">

设 $f:\mathbb R\to\mathbb R$ 满足 $f(x+y)=f(x)+f(y)$，且每个开集的原像有 Baire 性质。证明存在 $c\in\mathbb R$ 使 $f(x)=cx$ 对所有 $x$ 成立。

</div>

[本章习题解答](SOLUTIONS.md#第二十六章)
