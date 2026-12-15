# 习题解答

## 第一章

<div data-mb-solution="metric-product-answer" data-mb-for="metric-product">

**解答 1.1.** 最大值为 $0$ 当且仅当两个坐标的距离同时为 $0$。对称性来自两坐标。对任意 $a,b,c,e\ge0$，$\max(a+c,b+e)\le\max(a,b)+\max(c,e)$，因为左端的两个候选值都不超过右端。把坐标三角不等式分别代入，就得到 $d$ 的三角不等式。开球是 $B_{d_X}(x,r)\times B_{d_Y}(y,r)$。积中收敛意味着两坐标最终分别进入各自的半径 $\varepsilon$ 球。若两坐标各自在指标 $N_X,N_Y$ 后进入该球，则从 $\max(N_X,N_Y)$ 起点就在积的半径 $\varepsilon$ 球中。

</div>

<div data-mb-solution="metric-convergent-subspace-answer" data-mb-for="metric-convergent-subspace">

**解答 1.2.** 每个 $1/k$ 在 $S$ 中是孤立点。当 $k>1$ 时，取小于它与左右两个相邻项距离的半径。当 $k=1$ 时，取小于 $1-1/2$ 的半径。由此，$A$ 是孤立点的并，所以开。序列 $1/(2n)$ 收敛到 $0$，故 $0\in\overline A$。其余不在 $A$ 的点是孤立的奇数指标项，它们的单点开球避开 $A$。所以 $\overline A=A\cup\{0\}$。

</div>

<div data-mb-solution="metric-uniform-square-answer" data-mb-for="metric-uniform-square">

**解答 1.3.** 当 $M=0$ 时定义域只有一点，一致连续。若 $M>0$，则在 $[-M,M]$ 上有 $|x^2-y^2|=|x-y||x+y|\le 2M|x-y|$，取 $\delta=\varepsilon/(2M)$ 即可。对整个 $\mathbb R$，取 $x_n=n$、$y_n=n+1/n$。输入距离为 $1/n\to0$，而 $y_n^2-x_n^2=2+1/n^2$，所以对 $\varepsilon=1$ 任何正的 $\delta$ 都无法在全空间满足要求。

</div>

<div data-mb-solution="metric-truncation-answer" data-mb-for="metric-truncation">

**解答 1.4.** 零点条件与对称性沿用 $d$。函数 $s\mapsto\min(1,s)$ 单调，且对 $a,b\ge0$ 有 $\min(1,a+b)\le\min(1,a)+\min(1,b)$。若一项至少为 $1$，右端至少为 $1$。否则右端为 $a+b$。把这两个事实用于 $d$ 的三角不等式可得 $d'$ 的三角不等式。对任意 $0<r<1$，$d'(x,y)<r$ 等价于 $d(x,y)<r$，故小球相同。任意给定的正半径都可缩到小于 $1$，所以两种度量的开集条件等价。

</div>

## 第二章

<div data-mb-solution="topology-finite-subbasis-answer" data-mb-for="topology-finite-subbasis">

**解答 2.1.** 有限交的不同取值为 $X,\{a,b\},\{b,c\},\{b\}$。取并后只需再加入空并，得到

$$
\mathcal T=\{\varnothing,\{b\},\{a,b\},\{b,c\},X\}.
$$

每个非空开集都含 $b$，所以每个点的任意开邻域都与 $\{b\}$ 相交。闭包为 $X$。

</div>

<div data-mb-solution="topology-rational-base-answer" data-mb-for="topology-rational-base">

**解答 2.2.** 若 $x\in U$ 且 $U$ 在实数中开，取 $r>0$ 使 $(x-r,x+r)\subseteq U$。由有理数稠密性，可选有理数 $a,b$ 满足 $x-r<a<x<b<x+r$。于是 $(a,b)$ 是含 $x$ 且包含于 $U$ 的基成员。

设 $\mathcal U$ 是一个开覆盖。对每个包含于某个 $U\in\mathcal U$ 的有理端点开区间 $B$，选取一个这样的 $U_B$。这些区间至多可数，选择也只涉及至多可数个成员。任取 $x\in\mathbb R$，先用覆盖找到一个含 $x$ 的 $U$，再在其中找到含 $x$ 的基成员 $B$。这使 $x\in U_B$，故所选 $U_B$ 覆盖 $\mathbb R$。

</div>

<div data-mb-solution="topology-open-classifier-answer" data-mb-for="topology-open-classifier">

**解答 2.3.** 对任意 $x\in X$，$(\chi_V\circ f)(x)=1$ 当且仅当 $f(x)\in V$。所以 $\chi_V\circ f=\chi_{f^{-1}(V)}$，且连续时对应的开集就是 $f^{-1}(V)$。若每个这样的复合都连续，则针对每个开集 $V$，取目标开集 $\{1\}\subseteq S$ 的逆像可知 $f^{-1}(V)$ 开，这正是 $f$ 连续。

</div>

<div data-mb-solution="topology-cocountable-closure-answer" data-mb-for="topology-cocountable-closure">

**解答 2.4.** 若 $A$ 可数，则其补集开，所以 $\overline A=A$。若 $A$ 不可数，每个非空开集只排除可数个点，因此与 $A$ 相交，故 $\overline A=X$。在 $A$ 为真不可数子集时，任取 $x\in X\setminus A$。任何收敛到 $x$ 的序列必须最终等于 $x$，而取值于 $A$ 的序列各项均与 $x$ 不同。所以每个这样的 $x$ 都在闭包中，同时排除了来自 $A$ 的序列极限。

</div>

## 第三章

<div data-mb-solution="subspace-composition-answer" data-mb-for="subspace-composition">

**解答 3.1.** 后一种开集形如 $A\cap(B\cap U)$，其中 $U$ 在 $X$ 中开。由于 $A\subseteq B$，这恰是 $A\cap U$。两批开集相同。

</div>

<div data-mb-solution="product-finite-coordinates-answer" data-mb-for="product-finite-coordinates">

**解答 3.2.** 零序列属于这个集合。每个含零序列的基开集只限制有限个坐标。在其他一个坐标上改填 $2$，所得点仍在该基开集中，却离开了所求集合。所以零序列处没有包含在其中的基邻域。

</div>

<div data-mb-solution="quotient-glued-map-answer" data-mb-for="quotient-glued-map">

**解答 3.3.** 下降的充要条件是 $h(0)=h(1)$。这正是唯一非单点的等价类上取同一值的条件。商的泛性质给出唯一连续下降映射。

</div>

## 第四章

<div data-mb-solution="nets-two-limits-answer" data-mb-for="nets-two-limits">

**解答 4.1.** 尾集都为 $\{1\}$，所以滤子由包含 $1$ 的子集组成。$1$ 的所有邻域含 $1$，而 $0$ 唯一的开邻域是全集，也含 $1$。故滤子收敛到两点。

</div>

<div data-mb-solution="filters-cofinite-answer" data-mb-for="filters-cofinite">

**解答 4.2.** 补集有限的集合含全集，不含空集，对取超集及有限交封闭。Zorn 的论证给出扩张。任一有限集 $A$ 的补集已在原滤子内，若扩张也含 $A$ 就会含空集。

</div>

<div data-mb-solution="filters-dichotomy-union-answer" data-mb-for="filters-dichotomy-union">

**解答 4.3.** 若所有成员都不属于，由二选一性质它们的补集都属于。取补集的有限交，得到并的补集也属于。于是滤子同时含并与其补集，矛盾。

</div>

## 第五章

<div data-mb-solution="separation-subspaces-answer" data-mb-for="separation-subspaces">

**解答 5.1.** 子空间中的两点先在全空间取不交开邻域，再与子空间取交。积中的不同点必有一个不同坐标，在这一坐标取不交开邻域，再沿投影取逆像即可。空积是单点，空空间也自动满足条件。

</div>

<div data-mb-solution="countability-countable-dense-answer" data-mb-for="countability-countable-dense">

**解答 5.2.** 从每个非空基开集取一点，所得至多可数。每个非空开集含一个非空基开集，从而与所取子集相交。空空间取空集即可。

</div>

<div data-mb-solution="countability-cocountable-lindelof-answer" data-mb-for="countability-cocountable-lindelof">

**解答 5.3.** 开覆盖有一个非空成员，它的补集至多可数，对剩余各点再取一个覆盖成员即可。单点的补集开，给出 $T_1$。两个非空开集的交仍是余可数集，在不可数的全集中非空，所以不同点无法取不交开邻域。

</div>

## 第六章

<div data-mb-solution="compact-cover-real-answer" data-mb-for="compact-cover-real">

**解答 6.1.** 有限集合中为每点选一个覆盖成员，就得到有限子覆盖。若集合无限，全部单点组成开覆盖，但有限多个单点只覆盖有限子集。

</div>

<div data-mb-solution="compact-closed-equivalence-answer" data-mb-for="compact-closed-equivalence">

**解答 6.2.** 等价关系是 $\Delta_X\cup(A\times A)$，其中两集合都闭。第 6.4 节给出商为 Hausdorff，商映射的连续满射性质给出紧致性。空集 $A$ 时等价关系只是对角。

</div>

<div data-mb-solution="compact-open-projection-answer" data-mb-for="compact-open-projection">

**解答 6.3.** 设闭集 $F$ 的投影不含 $x$，则 $\{x\}\times K$ 包含于积中开集 $(X\times K)\setminus F$。用第 6.3 节的有限邻域论证，在 $x$ 处取得开邻域 $U$ 使 $U\times K$ 都包含于该开集。于是 $U$ 与所取投影不交。

</div>

<div data-mb-solution="ordinal-countable-open-cover-answer" data-mb-for="ordinal-countable-open-cover">

**解答 6.4.** 若可数覆盖 $(U_n)_{n\ge1}$ 没有有限子覆盖，对每个 $n$ 可选 $x_n\notin U_1\cup\cdots\cup U_n$。由序列紧致性，某子列 $(x_{n_j})$ 收敛到一个 $x$。选 $U_m$ 含 $x$，则子列最终进入 $U_m$。但只要 $n_j\ge m$，就有 $x_{n_j}\notin U_m$，矛盾。全体初段组成的覆盖没有可数子覆盖，因为可数多个初段的端点仍有小于 $\omega_1$ 的共同上界。

</div>

## 第七章

<div data-mb-solution="products-sequence-limits-answer" data-mb-for="products-sequence-limits">

**解答 7.1.** 取极限点的一个积基邻域，涉及有限多个坐标。每个坐标提供一个从此往后满足条件的指标。取这些指标的最大值即可。若基邻域不加坐标限制，它含每个序列项。

</div>

<div data-mb-solution="inverse-closed-intersection-answer" data-mb-for="inverse-closed-intersection">

**解答 7.2.** 取 $X_n=K_n$，向前的映射为包含。一个兼容族在各 $K_n$ 中代表同一个 $X$ 的点，故逆极限与全交同胚（投影至 $K_1$ 给出相反映射）。由命题的非空结论得到全交非空。

</div>

<div data-mb-solution="inverse-projection-example-answer" data-mb-for="inverse-projection-example">

**解答 7.3.** 令每个 $X_n=\{0,1\}$ 离散，$n>m$ 时令 $p_{mn}$ 为常值 $0$，相同指标的映射为恒等。这是逆系统。兼容性要求各坐标为 $0$，于是逆极限为单点，投影无法取值 $1$。

</div>

## 第八章

<div data-mb-solution="connected-indiscrete-answer" data-mb-for="connected-indiscrete">

**解答 8.1.** 进入平凡拓扑空间的任意集合函数都连续，因为只需取空集和全集的逆像。对两个给定端点可定义一个在两半区间分别取这两个值的函数，它就是所需道路。

</div>

<div data-mb-solution="connected-configuration-answer" data-mb-for="connected-configuration">

**解答 8.2.** 三个区间 $(-\infty,0),(0,1),(1,\infty)$ 都是道路连通的，在该子空间中也都是开闭的。一个连通子集不能同时碰到某个区间和其开补，因此这些区间恰是两种分支。

</div>

<div data-mb-solution="connected-image-discrete-answer" data-mb-for="connected-image-discrete">

**解答 8.3.** 像连通。如果像至少有两个点，其中一个单点和其非空补集在离散子空间中都是开集，构成分离。因此像至多一个点。

</div>

## 第九章

<div data-mb-solution="localcompact-rationals-answer" data-mb-for="localcompact-rationals">

**解答 9.1.** 若有紧邻域 $K$ 含有某个有理区间 $\mathbb Q\cap(a,b)$，则包含映射到 $\mathbb R$ 的像 $K$ 在实数中紧且闭。由有理数稠密性，$K$ 必包含 $(a,b)$ 的所有实数，与 $K\subseteq\mathbb Q$ 矛盾。

</div>

<div data-mb-solution="localcompact-reals-circle-answer" data-mb-for="localcompact-reals-circle">

**解答 9.2.** 从 $t\in\mathbb R$ 取 $((2t)/(1+t^2),(t^2-1)/(1+t^2))$，并将 $\infty$ 取到 $(0,1)$。原有部分连续，且对圆中 $y\ne1$ 的点，$t=x/(1-y)$ 是唯一原像。$|t|\to\infty$ 时图像趋于 $(0,1)$，故任一开邻域的逆像含一个 $\mathbb R^+$ 中的余紧邻域，并在原空间内开。得到紧空间到 Hausdorff 圆周的连续双射，所以同胚。

</div>

<div data-mb-solution="proper-composition-answer" data-mb-for="proper-composition">

**解答 9.3.** 对末端空间的任意紧集 $K$，先沿第二张真映射取逆像，仍紧；再沿第一张真映射取逆像，一样紧。这正是复合映射的逆像。

</div>

## 第十章

<div data-mb-solution="normal-closed-neighborhood-answer" data-mb-for="normal-closed-neighborhood">

**解答 10.1.** 取 $f$ 在 $A$ 上为 $0$、在 $X\setminus O$ 上为 $1$。令 $V=f^{-1}([0,1/2))$。它的闭包包含于闭集 $f^{-1}([0,1/2])$，后者避开 $X\setminus O$，故满足所需包含。

</div>

<div data-mb-solution="normal-interval-extension-answer" data-mb-for="normal-interval-extension">

**解答 10.2.** 先将 $u$ 送到 $2u-1$，它取值于 $[-1,1]$。按有界的 Tietze 延拓至 $V:X\to[-1,1]$，再令 $(V+1)/2$。

</div>

<div data-mb-solution="metrization-weighted-cube-answer" data-mb-for="metrization-weighted-cube">

**解答 10.3.** 三角不等式逐项成立，且不同点的一个坐标产生正距离。固定 $x$ 时距函数是连续有限和的一致极限，所以球在积拓扑下开。反向，任一个积基邻域只限制有限多个坐标。对每个受限坐标 $n$ 取半径 $\varepsilon_n>0$ 的区间含于要求，用小于每个 $2^{-n}\varepsilon_n$ 的 $d$ 半径即可。若没有受限坐标，整个空间本来就是邻域。

</div>

## 第十一章

<div data-mb-solution="complete-rationals-answer" data-mb-for="complete-rationals">

**解答 11.1.** 有理 Cauchy 序列在实数中有极限，交给等价类的是良定义函数。对两列取极限得到原定义的距离，所以是等距嵌入。有理数稠密保证每个实数都是有理序列极限，故满射。

</div>

<div data-mb-solution="baire-countable-answer" data-mb-for="baire-countable">

**解答 11.2.** 若可数，它是可数个单点的并。每个单点闭且内部空，其补集开且稠密。Baire 定理给出这些补集的交稠密，因空间非空而交非空，与这些单点覆盖空间矛盾。

</div>

<div data-mb-solution="ascoli-no-equicontinuity-answer" data-mb-for="ascoli-no-equicontinuity">

**解答 11.3.** 每个值在 $[0,1]$，故一致有界。若在 $1$ 处等度连续，给 $\varepsilon=1/2$ 的共同尺度要求所有 $n$ 在某个足够接近 $1$ 的固定 $x<1$ 处满足 $1-x^n<1/2$。但这个 $x^n\to0$，所以该尺度无法成立。

</div>

<div data-mb-solution="ascoli-incomplete-values-answer" data-mb-for="ascoli-incomplete-values">

**解答 11.4.** 常值函数在任意两点的振荡都是零。给定 $\varepsilon>0$，足够靠后的 $q_n$ 都与某个固定尾项相距小于 $\varepsilon$，这是实数列的 Cauchy 性。再给剩余有限个值各取一个球，就得到取值集的有限覆盖。若有一致收敛子列，固定一点取值，便得到在 $\mathbb Q$ 中有极限的子列。但它在 $\mathbb R$ 中的极限必为 $\sqrt2$。因此取值集在 $\mathbb Q$ 中的闭包不紧，其全有界性无法保证函数族的相对紧致性。

</div>

## 第十二章

<div data-mb-solution="profinite-product-basic-answer" data-mb-for="profinite-product-basic">

**解答 12.1.** 每条纤维开并闭，而且紧。用包含于该纤维的柱集覆盖它，再取有限个。目标有限，故总共只用了有限多个柱集，依赖的坐标有共同上界 $n$。两个点若在前 $n$ 个坐标相同，会属于完全相同的这些柱集，故同纤维。

</div>

<div data-mb-solution="profinite-finite-cover-answer" data-mb-for="profinite-finite-cover">

**解答 12.2.** 对每点取一个开闭邻域包含于某个 $O_i$，再由紧致性抽有限子覆盖 $V_j$。这些 $V_j$ 及其补集的所有非空有限布尔交形成分割。每块和每个 $V_j$ 或包含或不交，至少包含于某个 $V_j$，得结论。

</div>

<div data-mb-solution="profinite-binary-fibers-answer" data-mb-for="profinite-binary-fibers">

**解答 12.3.** $3/8$ 等于 $2^{-2}+2^{-3}$，所以有限展开后接零是 $011\,000\ldots$。把第三位的 $1$ 换成 $0$，再令此后的位全为 $1$，得到 $010\,111\ldots$。第 12.3 节的纤维判据说明没有第三条串。若给定前缀 $w$，就在它后面分别接 $0\,111\ldots$ 和 $1\,000\ldots$。两个尾串分别有几何级数和 $1/2$ 与首项 $1/2$，接在 $w$ 后同乘 $2^{-|w|}$，故同像。

</div>

## 第十三章

<div data-mb-solution="stone-finite-atoms-answer" data-mb-for="stone-finite-atoms">

**解答 13.1.** 假如 $D$ 为空，它的幂集代数只有一个元素，没有超滤子。否则 $D$ 是有限个单点之并，超滤子的二选一性质迫使它含某个单点，而且只能含一个。这样的超滤子正是对应点的主超滤子，且单点的基开集在 Stone 空间里仍为单点。

</div>

<div data-mb-solution="stone-image-function-answer" data-mb-for="stone-image-function">

**解答 13.2.** 逆像 $f^{-1}:\mathcal P(E)\to\mathcal P(D)$ 保并交补与底顶，故 Stone 构造得到从 $\beta D$ 到 $\beta E$ 的连续映射。对来自 $d$ 的主超滤子，$A\subseteq E$ 属于像当且仅当 $d\in f^{-1}A$，即 $f(d)\in A$，所以像为 $f(d)$ 的主超滤子。

</div>

<div data-mb-solution="stone-subset-closure-answer" data-mb-for="stone-subset-closure">

**解答 13.3.** 闭开集 $[A]$ 含其全部主超滤子，故闭包包含于 $[A]$。若 $u\in[A]$ 且 $u\in[B]$，则 $A\cap B\in u$，因此非空。取 $d\in A\cap B$，相应主超滤子位于 $[B]$ 并来自 $A$。这对每个基邻域成立，故闭包为 $[A]$。

</div>

## 第十四章

<div data-mb-solution="extremal-cantor-answer" data-mb-for="extremal-cantor">

**解答 14.1.** 令 $U$ 为所有首次出现 $1$ 的位置为偶数的串的并。规定这类有限前缀的集合是开闭柱集，所以 $U$ 开。全零串的每个前缀邻域都同时含有首次 $1$ 位置为偶数和奇数的串，因此全零串在闭包中。首次 $1$ 为奇数的串各有避免 $U$ 的柱邻域，故不在闭包中。这样全零串没有开邻域包含于闭包，闭包不开。

</div>

<div data-mb-solution="projective-finite-discrete-answer" data-mb-for="projective-finite-discrete">

**解答 14.2.** 对每个 $e\in E$，从满射 $q:Z\to Y$ 中取一个 $z_e$ 映到 $f(e)$。有限选择后得到函数 $e\mapsto z_e$，离散定义域保证连续，并逐点满足提升等式。空空间时取唯一函数。

</div>

<div data-mb-solution="gleason-irreducible-fixed-answer" data-mb-for="gleason-irreducible-fixed">

**解答 14.3.** 本章已证该覆盖是不可约连续满射。对极不连通值域，任何不可约满射是同胚：若同纤维含两点，两个开邻域的整纤维像的闭包需都含共同像，而不交开集的闭包在这种值域中不交。套用第 14.2 节即可。

</div>
