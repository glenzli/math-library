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

## 第十五章

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

**解。** $f$ 连续且严格递增，把实线双射到 $(-1,1)$，其反函数 $s\mapsto s/(1-|s|)$ 连续。故 $d_1$ 的开集由 $(-1,1)$ 的开集拉回，恰是 $d_0$ 的开集。若 $0\le x\le y$，则
$$
f(y)-f(x)=\frac{y-x}{(1+x)(1+y)}\le y-x.
$$
两点都非正时用 $f(-x)=-f(x)$；若横跨 $0$，把两段估计相加，仍得 $d_1(x,y)\le d_0(x,y)$。所以从 $d_0$ 到 $d_1$ 的恒等映射一致连续。反方向上，$d_0(n,n+1)=1$ 不变，而 $d_1(n,n+1)=1/((n+1)(n+2))\to0$。要求像的距离小于 $1/2$ 时，任何正的源距离阈值都不够，故反向恒等映射不一致连续。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**解。** 任取 $x\in X$。若 $N_1,N_2,\ldots$ 是 $x$ 的可数邻域基，各取有限集 $F_n$，使固定 $x$ 的 $F_n$ 坐标所得的柱邻域含于 $N_n$。选 $\lambda\notin\bigcup_n F_n$，并取只在该坐标翻转 $x$ 得到的 $y$。于是 $y$ 属于每个 $N_n$，却不属于只要求 $\lambda$ 坐标等于 $x_\lambda$ 的开邻域。邻域基应有一个成员含于这个开邻域，矛盾。度量空间的每个点都以半径 $1/n$ 的球作为可数邻域基，故这里排除了任何与积拓扑相容的度量，而不仅是排除给定一致结构由一份度量生成。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

**解。** 每项非负，且总和由 $\sum_{n\ge1}2^{-n}=1$ 控制。对非负 $a,b$ 有 $\min(1,a+b)\le\min(1,a)+\min(1,b)$，逐坐标应用三角不等式并求和。对称性逐项成立，若 $d=0$，每项皆为零，所以所有坐标相同，确为度量。给定 $\varepsilon>0$，选 $N$ 使 $2^{-N}<\varepsilon/2$。若前 $N$ 坐标的差均小于 $\min(1/2,\varepsilon/2)$，前 $N$ 项和小于 $\varepsilon/2$，尾和至多为 $2^{-N}$，故 $d<\varepsilon$。反过来，若要求在有限非空的 $F$ 上各自满足 $|x_n-y_n|<\varepsilon_n$，取
$$
r=\min_{n\in F}2^{-n}\min(1,\varepsilon_n)>0 .
$$
$d<r$ 强迫每个指定项的 $2^{-n}\min(1,|x_n-y_n|)$ 都小于 $r$，于是该坐标差必小于 $\varepsilon_n$。空的 $F$ 不加条件。两种邻近标准各自含有对方的基本关系，所以生成同一结构。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

**解。** 若首次不同在第 $m$ 位，则两条序列在 $E_{m-1}$ 中，可直接用价为 $2^{-(m-1)}$ 的一条边。另一方面，无论怎样选中间序列，沿一条有限链从开头到结尾时，第 $m$ 位的值由 $0$ 变到 $1$ 或由 $1$ 变到 $0$，至少有一条边的两个端点在该位不同。此边不能属于任何 $E_k$ 且 $k\ge m$，所以指派给它的代价至少是 $2^{-(m-1)}$，总价也不小于这个数。因此 $d$ 恰为 $2^{-(m-1)}$。这个例子中最好的一条链只有一边；定义 (15.4) 并不预设这一点。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

**解。** 自反、对称来自伪度量公理；若 $d(x,y)=d(y,z)=0$，则 $d(x,z)\le d(x,y)+d(y,z)=0$，故传递。设 $x\sim x'$、$y\sim y'$，由两次三角不等式，
$$
|d(x,y)-d(x',y')|\le d(x,x')+d(y,y')=0.
$$
距离因而与代表无关；其余公理沿代表继承，商集上的零距离意味着代表同类，故是真度量。设 $q$ 为商映射。式 $(q\times q)^{-1}(\{d_\sim<r\})=\{d<r\}$ 表明每份基本关系都是商中基本关系的精确原像。一般邻近关系只需**包含**这种原像，不必自身是一个原像。例如 $a,b$ 在同一零距离类中，$c$ 与两者距离均为 $1$；在 $\{d<1/2\}$ 中只额外加入 $(a,c)$ 而不加入 $(b,c)$，仍是邻近关系，但不可能是任何商上关系的原像。

</div>

## 第十六章

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

**解。** $f$ 把 $(\mathbb R,d_1)$ 等距送到通常开区间 $(-1,1)$，该区间在完备的 $[-1,1]$ 中稠密，所以完备化可以取 $[-1,1]$。原来的 $n$ 与 $-n$ 在这一模型中分别趋于 $1$ 与 $-1$。若到通常实线的恒等映射能连续延拓，把趋向新点 $1$ 的原序列 $n$ 连续映过去就必须收敛到该点的像。但通常度量下 $n$ 不收敛，故连连续延拓也不存在。定理 16.5 对这里不构成矛盾，因为这个恒等映射并非一致连续。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

**解。** 包含 $\mathbb Q^I\hookrightarrow\mathbb R^I$ 在每个坐标上保留通常距离，所以有限坐标关系精确拉回为原来的有限坐标关系，是一致嵌入。给定实数组及其积邻域，只需在有限个受限制坐标各选一个落在相应开区间中的有理数；其余坐标可以全为零。故像稠密。$\mathbb R^I$ 完备分离，因而是所求完备化。取 $\lambda\in I$ 并要求 $|x_\lambda-y_\lambda|<1$。任何有限批中心的这些邻域在 $\lambda$ 坐标上都只覆盖有限个长度为 $2$ 的区间；选一个足够大的有理数在这些区间之外，就得到漏掉的点。所以原空间并不全有界，完备化也不紧致。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

**解。** 给定只限制有限集 $F$ 上距离小于相应正数 $\varepsilon_n$ 的基本关系，在每个 $n\in F$ 上选整数 $m_n$ 使 $1/m_n<\varepsilon_n$。取坐标网格 $\{0,1/m_n,\ldots,1\}$，把这些有限网格积起来作为各个中心的 $F$ 坐标，其余坐标全为零。每个中心都属于 $X$。任意点的每个指定坐标与一个网格点距离至多 $1/m_n$，同时选好后就命中其中一个中心的邻域，所以全有界。任何有限坐标邻域又都能用这种有理坐标近似，故 $X$ 在 $[0,1]^{\mathbb N}$ 稠密；该积完备分离，是原空间的完备化。由定理 16.6 及已证全有界性，此完备化紧致。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

**解。** 对任意 $z,z'\in Z$，从稠密性取 $a_n,a_n'\in A$ 分别趋于这两个点。$F$ 连续且在 $A$ 等于 $f$，故 $d_Y(f(a_n),f(a_n'))\to d_Y(F(z),F(z'))$。源距离同样收敛到 $d_Z(z,z')$。把 $d_Y(f(a_n),f(a_n'))\le Ld_Z(a_n,a_n')$ 取极限即得延拓的 Lipschitz 不等式；若原来是等距，则每步都是等式，取极限也仍为等式。最后若 $Z$ 完备并且 $f(A)$ 稠密，对任意 $y\in Y$ 取一列 $f(a_n)$ 趋近它；由等距性 $(a_n)$ 在 $Z$ 中 Cauchy，收敛到某个 $z$。于是 $F(z)=y$，延拓为满射。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

**解。** 若积全有界，固定任一坐标 $i$ 和该因子的邻近关系 $U_i$。投影是满射，因为积非空；仅约束此坐标的积关系的有限中心覆盖投影后，正给 $U_i$ 的有限中心覆盖。故每个因子全有界。反之，给积的有限坐标关系，对其中的每个因子选一批有限中心。它们在指定坐标上组成有限个元组；每个元组未指定的坐标补成一份固定积点的坐标，成为积中的中心。这有限批中心覆盖整个积，因为对任一点可在每个指定坐标找到一个合适的中心，所得元组正是已列出的一个。零个指定坐标时只要一个中心。每个二点离散一致空间显然全有界，而且 Cauchy 滤子必含一个单点（取对角关系），所以完备。由命题 16.2 和定理 16.6，不可数积仍紧致。例题 15.2 说明这种紧致不带来可数一致基。

</div>

## 第十七章

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

**解。** 最小指标为 $0$ 的是 $-2<x<2$，为 $1$ 的是 $x\ge2$，为 $2$ 的是 $x\le-2$。当 $3r_n=3/4$，中心在第一段内且左右留出该距离才行，因此 $C_{0,n}=[-5/4,5/4]$。端点处小球仍在 $U_0$ 里，因为小球不含自己边界。另两组中心都距相应开半轴的端点有至少 $2$，所以 $C_{1,n}=[2,\infty)$、$C_{2,n}=(-\infty,-2]$。各自再向外取半径 $1/4$ 的开球，得到 $V_{0,n}=(-3/2,3/2)$、$V_{1,n}=(7/4,\infty)$、$V_{2,n}=(-\infty,-7/4)$。例如 $x=8/5$ 这一层没覆盖，但它仍在最小所属开集 $U_0$，离右边界为 $2/5$；取更细的 $r=1/8$ 便有 $3r<2/5$，所以它成为该细层的中心，必被覆盖。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

**解。** 取 $\{\{1/n\}:n\ge1\}$，每项闭、各点只属于至多一项，但 $0$ 的任何邻域都碰到无穷多项，所以不是局部有限；其并不含自己的极限点 $0$。反过来，对局部有限族，在计算某一点是否落入总闭包时，先取一个只碰到有限项的开邻域 $O$。任何没碰到 $O$ 的项，其闭包也不碰到 $O$：若在 $O$ 中有闭包点，开集 $O$ 本身就应与原项相交。于是局部只需考虑有限项；如果该点不在这有限个闭包的并中，把这些闭包从 $O$ 中删去，就得到一个不碰原来任何项的新邻域。由此得到 (17.1) 的非平凡包含方向。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

**解。** 设 $A$ 为闭子空间，$(U_i)$ 是它的任一相对开覆盖。写 $U_i=A\cap O_i$，$O_i$ 为全空间开集。添入开集 $X\setminus A$，得到 $X$ 的开覆盖；求一份局部有限开细化，再与 $A$ 相交，并丢掉空项。交后的族局部有限且覆盖 $A$，每个非空项必不是仅由 $X\setminus A$ 负责，而是落在某个 $O_i$ 中，故限制到 $A$ 后细化相应的 $U_i$。若 $A$ 仅为开子集，$X\setminus A$ 未必开，添入之后就未必是可应用仿紧性的开覆盖。这不是说所有开子空间都失败；练习 17.5 给出确实不能一般遗传的例子。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

**解。** 若有可数无穷个不同的非空项 $W_n$ 来自一份局部有限族，取 $x_n\in W_n$。每个点有一个邻域只碰到有限项，因此只包含有限多个这列点。特别地可以抽取一列互异点，且它们组成的集合在全空间局部有限。Hausdorff 空间的单点闭，于是由引理 17.1，每个尾部点集 $F_N=\{x_n:n\ge N\}$ 都闭。在互异列上，递减非空闭集 $F_N$ 的交为空；其补集给一个没有有限子覆盖的可数开覆盖，与可数紧致性矛盾。于是任一局部有限的非空项族只能有限。对任意开覆盖用仿紧性细化，得到有限细化，逐项回选负责的原开集，便得到有限子覆盖。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

**解。** 序拓扑是 Hausdorff。对任意序数 $\gamma$，给 $[0,\gamma]$ 一份开覆盖。沿 $\beta\le\gamma$ 作超限归纳，证明 $[0,\beta]$ 有限可盖：$\beta=0$ 明显；后继时补上覆盖新端点的一项；对非零极限 $\beta$，某个开集含 $\beta$，必含相对 $[0,\beta]$ 的某个末段 $(\eta,\beta]$，而 $[0,\eta]$ 已可有限覆盖。因而 $[0,\omega_1]$ 紧，$[0,\omega_1)$ 是其开初段。

对 $[0,\omega_1)$，所有 $[0,\beta)$（$\beta<\omega_1$）构成开覆盖，有限多个初段仍只到某个可数序数之前，故不紧。但它可数紧致：若一份可数开覆盖没有有限子覆盖，取 $x_n$ 不在前 $n$ 项之并。$\gamma=\sup_n x_n<\omega_1$，所以所有 $x_n$ 都在紧子区间 $[0,\gamma]$。原覆盖限制到这个区间有有限子覆盖，该有限组均在原序列的前某个 $N$ 项中，矛盾于 $x_N$ 的选取。由上一题，该空间若仿紧则应紧，因此不仿紧。证明还区分了“某个开子空间非紧”和“它确实非仿紧”所需的额外一步。

</div>

## 第十八章

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

**解。** $x=1/2$ 离 $0,1$ 都为 $1/2$，其余整数更远。故只有 $\rho_0=\rho_1=1-(4/3)(1/2)=1/3$，归一化后 $\phi_0=\phi_1=1/2$。在 $x=1/4$，$\rho_0=2/3$，而离 $1$ 为 $3/4$，恰在支撑末端，函数值 $\rho_1=0$；故只剩 $\phi_0=1$。原来的较宽三角峰在 $U_n$ 外确实为零，但从 $U_n$ 内紧贴两个端点的点上仍有正值，两个端点因此进入非零集的闭包。不能把“在外面取零”误换成“支撑避开外面”；后一个条件保证端点外还有一块权重为零的邻域。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

**解。** 在给定参考列坐标里，欧氏内积的局部读数为 $(T_\alpha v)^\mathsf T(T_\alpha w)$，故合成矩阵为
$$
G(x)=\sum_\alpha\phi_\alpha(x)T_\alpha(x)^\mathsf T T_\alpha(x).
$$
其中每一项只在两坐标图重叠时用到；在权重支撑之外补零。由于支撑包含在对应图内，补零项在图外点的一个邻域内恒零；再由局部有限性知矩阵各元连续。对 $v\ne0$，至少一项权重为正且该项 $T_\alpha$ 可逆，所以 $v^\mathsf T Gv=\sum_\alpha\phi_\alpha\|T_\alpha v\|^2>0$。若新坐标为 $v'$ 且旧坐标 $v=B(x)v'$，相同内积在新参考图的矩阵变为 $B^\mathsf TGB$，符合双线性型的换基规则。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

**解。** 在 (18.3) 中采样点与权重均不依赖输入函数，逐点有限的凸组合给线性，而在 $A$ 上限制回来是原函数，所以映射单射。对补集各点，权重非负且和为一，范数至多 $\|f\|_\infty$；在 $A$ 上恰保留原来取的全部值，故 $\|Tf\|_\infty=\|f\|_\infty$。因此是等距线性嵌入，非零空间中算子范数为 $1$（可直接用任一非零常值函数核对）。若 $f(A)=\{v,w\}$，每项凸组合都可合并相同采样值，写成 $t v+(1-t)w$，$0\le t\le1$，只在线段上取值，不会跑出凸包。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

**解。** 置 $f(0)=-1$、$f(1)=1$。两点的相对拓扑离散，$f$ 连续。若存在取值于 $\{-1,1\}$ 的延拓，则连通区间的像必须连通；但像含目标的两个分离点，矛盾。也可把延拓看成实函数，介值定理强迫某点取 $0$，失败同样明显。取凸包 $[-1,1]$ 则可直接令 $(Tf)(t)= (1-t)(-1)+t(1)=2t-1$，这是非负权重和为一的插值。凸性解决的正是中间值应留在目标内的问题。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

**解。** 令峰心 $c_n=1/n$，半宽 $r_n=1/(4n(n+1))$，取
$$
\rho_n(x)=\max\{0,1-|x-c_n|/r_n\}.
$$
相邻峰心间距为 $1/(n(n+1))$，大于 $r_n+r_{n+1}$，故这些闭支撑两两不交，且都不含 $0$。所以每点最多有一项为正，逐点和也定义良好。但 $\sum_n\rho_n(0)=0$，而 $\sum_n\rho_n(c_n)=1$、$c_n\to0$；故和不连续。原因是 $0$ 的每个邻域都碰到无穷多支撑，无法在同一个邻域把总和写成有限个连续函数之和。逐点有限只保证能把每一个数算出，并不提供这种邻域控制。

</div>

## 第十九章

<div data-mb-solution="ch19-ex01-answer" data-mb-for="ch19-ex01">

**解答 19.1。** 低位在先的 $1110$ 表示 $1+2+4=7$。加一成为 $8$，故低四位为 $0001$，无论更高位为何值。若原来所有位都为 $1$，则在第 $j$ 层是 $2^j-1$，所以加一后第 $j$ 层为零，且这对所有 $j$ 成立。若零点经过正整数 $t$ 步回到自身，每个 $2^j$ 都要整除 $t$，矛盾。两点位于同一条非周期轨道。

</div>

<div data-mb-solution="ch19-ex02-answer" data-mb-for="ch19-ex02">

**解答 19.2。** 第 $2$ 层模数为 $9$，命中条件是 $5+t\equiv2\pmod9$，即 $t\equiv6\pmod9$。在题给区间内是 $6,15,24$ 三次，频率 $3/25$。不变概率为 $1/9$，实际频率比它高 $3/25-1/9=2/225$。

</div>

<div data-mb-solution="ch19-ex03-answer" data-mb-for="ch19-ex03">

**解答 19.3。** 加 $3$ 时 $\gcd(3,2^j)=1$，故所有有限层都能访问全部读数，闭包是全空间。加 $6$ 时对每层都由 $\gcd(6,2^j)=2$ 得到只访问与起点奇偶相同的读数；反过来任一这样的读数都可在该层命中。故每个点的轨道闭包恰为其低位所属的柱集 $C(1,0)$ 或 $C(1,1)$。二者均闭且不变，块内的每条正向轨道稠密。因此这两个就是全部闭的极小子系统，其他非空闭不变集若含某点就须包含该点的轨道闭包。

</div>

<div data-mb-solution="ch19-ex04-answer" data-mb-for="ch19-ex04">

**解答 19.4。** 设 $\pi(x)_j=x_j\bmod 2^j$。因为 $2^j\mid 6^j$，取余有意义；同样 $2^j\mid 6^{j+1}$，所以相邻坐标兼容。这是连续映射，并且逐层与加一交换。每个整数在 $6^j$ 各层的标签都映成它在 $2^j$ 各层的标签。后者稠密，因为任意一个有限柱里有某整数的标签。像又紧而闭，所以满射。另一方面，对每个 $j$ 在 $C_{6^j}$ 取唯一满足模 $2^j$ 为 $0$、模 $3^j$ 为 $1$ 的读数。唯一性保证这些读数逐层兼容。该点非零，但与零点一样映为零，不是单射。

</div>

<div data-mb-solution="ch19-ex05-answer" data-mb-for="ch19-ex05">

**解答 19.5。** 任意开闭集由有限多个柱集覆盖，再统一细化到某个第 $j$ 层，等于这个层的若干不交柱之并。若有 $a$ 个柱，其质量就是 $a/2^j$。第 $3$ 层取任意三个不同的柱就给出质量 $3/8$。若质量为 $1/3$，则要求 $3a=2^j$，而 $3$ 不整除 $2^j$，故没有这种开闭集。

</div>

[返回第十九章习题](19_odometers_and_uniform_cylindrical_frequencies.md#习题)

## 第二十章

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

**解答 20.1。** 把第一个循环内各块相并，得到非空开闭集 $U$；它真包含于全空间，因为第二循环的块都不在其中。$T$ 把 $U$ 送回 $U$，故从其中起步的轨道不能到达第二循环内的开块，不稠密。在题给长度下，将三块依次记为 $U_0,U_1,U_2$，四块记为 $V_0,V_1,V_2,V_3$；两组各自按其次序回到开头。所求开闭不变集就是 $\bigcup_{a=0}^{2}U_a$ 与 $\bigcup_{b=0}^{3}V_b$。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

**解答 20.2。** 记旧编号为 $\Phi(x)_j$，令 $a_j=\Phi(x_\bullet)_j$，则 $a=(a_j)_j$ 是兼容的里程表标签。新编号从旧编号为 $a_j$ 的那一块开始、按同一方向枚举，故新编号是 $\Phi(x)_j-a_j\bmod m_j$。所以新映射是逐层平移 $-a$ 后的旧映射。逐层都是加法群中的固定平移，与逐层加一交换。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

**解答 20.3。** $8=2^3$ 整除第三层，可取第 $3$ 层的读数本身。$12$ 含因子 $3$，不整除任何 $2^j$，故不存在这一因子。对阶乘链，任意正整数 $d$ 都整除某个 $(j+1)!$，例如取 $j+1\ge d$；所以每个正长度都能实现，也包括长度 $1$ 的单点循环。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

**解答 20.4。** $6^j$ 整除 $2^{2j}3^j$，而 $2^{2j}3^j$ 整除 $6^{2j}$，故前两条符合定理 20.2 的双向整除，因而共轭。前两条都有长度 $9$ 的有限因子，而 $2^j3$ 每层只有一个因子 $3$，不可能出现长度 $9$。因子长度在共轭下不变，所以第三条与前二者均不共轭。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

**解答 20.5。** 无限 $Y$ 中，任给整数 $R$，只有有限种中央块 $-R,\ldots,R$，所以存在不同的两点共享该块。其距离至多 $2\sum_{k>R}2^{-k}$，可随 $R$ 任意小；但两点必在某个坐标 $k$ 不同，某次双向移位将该位置移到零，移位后的距离至少 $1$。因此找不到让所有迭代保持距离小于 $1$ 的一致初始半径，不等度连续。共轭和逆共轭在紧空间上一致连续，故等度连续性是共轭不变量，不可能有这种无限子移位与里程表共轭。有限 $Y$ 上的移位是置换，每条轨道就是某个循环；若极小，则只能有一个循环。

</div>

[返回第二十章习题](20_equicontinuous_minimal_systems_and_odometer_classification.md#习题)

## 第二十一章

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

**解。** 记端点最大偏差为 $M=\max\{|a-c|,|b-d|\}$。对任意 $x\in A$，选 $\lambda\in[0,1]$ 使 $x=(1-\lambda)a+\lambda b$。同参数的 $y=(1-\lambda)c+\lambda d$ 在 $B$ 中，且
$$
|x-y|\le (1-\lambda)|a-c|+\lambda|b-d|\le M.
$$
反向也可从 $y$ 出发任选一个插值参数，因此 $h(A,B)\le M$；退化区间仍可这样选参数。若 $a<c$，距离 $d(a,B)=c-a$，若 $c<a$ 则 $d(c,A)=a-c$，故 $h(A,B)\ge |a-c|$；对右端点同理，较靠右的一个离另一整个区间正好为 $|b-d|$。结合两向即得等式。平移一个区间不改长度，但若平移量为 $s$，两个端点都移动 $s$，Hausdorff 距离为 $|s|$，所以长度不能替代位置比较。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

**解。** 两种网点都在 $[0,1]$，所以从网点出发的单向误差是零。对 $A_n$，任一点处于相邻网点间的某闭区间 $[j/n,(j+1)/n]$，距较近端点至多 $1/(2n)$，而这个区间的中点确好离所有网点至少这么远。于是 $h(A_n,[0,1])=1/(2n)$。对 $B_n$，内部相邻网点之间仍至多有同一个误差；两端的缺块 $[0,1/n]$ 与 $[(n-1)/n,1]$ 各以区间外端点取得最大误差 $1/n$。对 $n=2$，内部缺块不存在，但同一个结论成立。两个距离都趋于零，且定理 21.2 说 Hausdorff 与 Vietoris 给出同一收敛，所以极限同为 $[0,1]$。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

**解。** 对任意 $x$，先经过任一 $a\in A$ 去 $B$，得 $d(x,B)\le d(x,a)+d(a,B)\le d(x,a)+h(A,B)$。对 $a$ 取下确界，得 $d(x,B)-d(x,A)\le h(A,B)$；交换 $A,B$ 得反方向。为证上界能达到相应的上确界，在函数差中取 $x=a\in A$ 可读出 $d(a,B)$，取 $x=b\in B$ 可读出 $d(b,A)$。比较这两族值的上确界就是 $h(A,B)$。

若同心两圆的半径是 $r,R$，径向配对给出距离 $|R-r|$，而反三角不等式说明没有更近的跨圆配对，因此两个单向误差都是 $|R-r|$。半径 $r$ 的圆包含于其闭圆盘，从圆出发的误差为零；圆盘内距中心 $\rho$ 的点，最近到圆周的距离为 $r-\rho$，其中中心取最大值 $r$。闭圆盘与圆周的 Hausdorff 距离因而为 $r$。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

**解。** 命题 21.1 给出 $\mathcal K(f)$ 关于 Vietoris 拓扑的连续性，定理 21.2 将它转成关于 Hausdorff 度量的连续性。取 $n\ge1$，单点集 $\{n\}$ 和 $\{n+1/n\}$ 的距离为 $1/n$，像集也为单点，其距离是
$$
(n+1/n)^2-n^2=2+1/n^2.
$$
任意小的原距离都能由这列单点集实现，而像距离始终大于 $2$，故一致连续性失败。这里没有与连续性冲突，因为比较的点对整体逃向无穷远，没有集中到某个固定输入的邻域内。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

**解。** 把 $X^m$ 赋予最大坐标距离。映射 $(x_1,\ldots,x_m)\mapsto\{x_1,\ldots,x_m\}$ 连续：给两个元组的点按位置配对，Hausdorff 距离不超过最大坐标距离。它的像 $F_m$ 正是至多含 $m$ 点的非空有限子集，因为重复元素可以补齐坐标。有限个连通空间的积连通，故各 $F_m$ 连通。它们嵌套且共享每个单点集，因而 $\bigcup_{m\ge1}F_m$ 连通。

对于任意 $A\in\mathcal K(X)$ 和 $\epsilon>0$，选有限个 $A$ 中的点组成 $\epsilon/2$ 网。它们组成的集合 $F$ 包含在 $A$ 中，而每个 $A$ 中的点离 $F$ 至多 $\epsilon/2$，故 $h(F,A)<\epsilon$。所以这族有限集在整个 $\mathcal K(X)$ 中稠密。连通子集的闭包仍连通，于是 $\mathcal K(X)$ 连通。

</div>

## 第二十二章

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

**解。** 第 $n$ 段迭代 $A_n$ 是 $2^n$ 个长 $3^{-n}$ 的闭区间的并，且 $K=\bigcap_jA_j\subset A_n$，所以从 $K$ 到 $A_n$ 的误差是零。对 $A_n\setminus K$ 中的点，第一次被删时落入某个开间隙；这道间隙的两端在所有后续阶段仍保留，故都在 $K$。间隙内任一点到 $K$ 的距离恰是到两端中较近一端的距离。由于只看 $A_n$，最宽的间隙来自第 $n+1$ 次删除，长 $3^{-(n+1)}$。因此
$$
h(A_n,K)=\frac{1}{2\cdot3^{n+1}}=\frac{3^{-n}}{6},
$$
任一第 $n+1$ 层间隙的中点都取到它。通用估计用 $c=1/3$ 与 $h(A_1,A_0)=1/6$，得到 $3^{-n}/4$；它略宽，因为累加相邻过程的最大误差不会跟踪各层间隙究竟出现在哪里。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

**解。** 两个映射将 $[0,1]$ 分别送到 $[0,1/2]$ 与 $[1/2,1]$，并起来还是 $[0,1]$，故由唯一性 $K=[0,1]$。常值码 $000\ldots$ 编到 $f_0$ 的固定点 $0$，而 $111\ldots$ 编到 $f_1$ 的固定点 $1$。所以
$$
\kappa(0,1,1,\ldots)=f_0(1)=1/2,\qquad
\kappa(1,0,0,\ldots)=f_1(0)=1/2.
$$
两个映射都单射，失败的是一层像两两不交的条件，交点恰是这两个码共同的值。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

**解。** 每个非空紧集的两个像都是 $\{0\}$、$\{1\}$，因而第一步就固定在 $K=\{0,1\}$。任意词的前缀复合只留下最外层的常值映射，所以 $\kappa(\xi)=\xi_1$。例如 $000\ldots$ 与 $011\ldots$ 是不同码，但都以 $0$ 开头，均编到 $0$。两块像虽然相离，两点组成的 $K$ 却被每个 $f_i$ 整体送到一个点，故不能省略「每个 $f_i$ 在 $K$ 上单射」。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

**解。** 记平移 $T_s(x)=x+s$。因每个 $f_i$ 的斜率为 $1/3$，有 $T_s f_i T_s^{-1}(x)=f_i(x)+(2/3)s$，故取 $s=3\delta/2$ 就得到 $g_i=T_s f_i T_s^{-1}$。于是 $T_s(K)$ 在这组新映射下不变，按唯一性它就是新不变集。任一 $x\in K$ 与 $x+s\in K+s$ 配对，给出 $h(K,K+s)\le |s|$。反向比较最小点：若 $s\ge0$，$\min K$ 到 $K+s$ 的距离正好为 $s$；若 $s<0$，交换两集即可。因此 $h(K,K+s)=3|\delta|/2$，恰等于命题 22.4 的上界 $|\delta|/(1-1/3)$。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

**解。** 若 $A$ 非空紧且 $f(A)=A$，它在实轴中也紧，且有最小点 $a>0$。而 $f(A)$ 的最小点是 $a/2$，与不变性矛盾。对任意非空紧集 $A_0$，第 $n$ 轮为 $A_n=2^{-n}A_0$；用伸缩对 Hausdorff 距离的作用得 $h(A_{n+1},A_n)=2^{-n}h(A_1,A_0)$。后续任意两项的距离由这些相邻差之和控制，而几何级数的尾和趋于零，所以是 Cauchy 列。把底空间补成 $[0,1]$ 后，$h(A_n,\{0\})=2^{-n}\max A_0\to0$，极限为原空间不包含的单点集 $\{0\}$。

</div>

## 第二十三章

<div data-mb-solution="ch23-sol01" data-mb-for="ch23-ex01">

**解。** 若 $X$ 有紧 Hausdorff 紧化 $K$，则 $X$ 同胚于 $K$ 的子空间。$K$ 完全正则，所以对 $X$ 的相对闭集写成 $F\cap X$（$F$ 在 $K$ 中闭），先在 $K$ 分离点与 $F$，限制就给出 $X$ 所需的函数。反之，若 $X$ 完全正则，求值映射式（23.1）为嵌入，取闭包式（23.2）得到一个紧 Hausdorff 紧化。若 $X$ 已紧，$e_X(X)$ 在 Hausdorff 积中是紧子集且已闭，所以闭包等于它本身。

</div>

<div data-mb-solution="ch23-sol02" data-mb-for="ch23-ex02">

**解。** 取 $x_j=2\pi j+\pi/2$ 与 $y_j=2\pi j+3\pi/2$，读数分别一直为 $1$、$0$。在两点紧化中，两列都趋向正无穷端，所以该读数不能延拓到两点紧化；但它连续有界，能延到 $\beta\mathbb R$，故两点紧化不能在固定 $\mathbb R$ 的意义下映回 $\beta\mathbb R$。归一化反正切在正负两端极限分别为 $1,0$，所以一点紧化也不能映回两点紧化。正方向是 $\beta\mathbb R\to[-\infty,\infty]\to\mathbb R\cup\{\infty\}$，第一箭头是泛延拓，第二箭头合并两端。两个不可逆的方向，也可分别用式（23.3）中一个能延拓的函数不属于另一侧的集合来排除。

</div>

<div data-mb-solution="ch23-sol03" data-mb-for="ch23-ex03">

**解。** 单坐标的闭包为 $[0,1]$，只添入 $0$。记 $g(x)=(1+\sin(1/x))/2$；双坐标的闭包是原来的图像加 $\{0\}\times[0,1]$。若极限点的第一坐标正，因 $g$ 在那里连续，第二坐标必须为该点的 $g$ 值。若第一坐标为零，给定任意 $v\in[0,1]$，选 $\theta$ 使 $\sin\theta=2v-1$，取 $x_j=(\theta+2\pi j)^{-1}$，$j$ 充分大时 $x_j\in X$、$x_j\to0$ 而 $g(x_j)=v$。所以整条竖直线段都出现。投影到第一坐标正好把这条线段压成单点 $0$，其余点没有被压在一起。

</div>

<div data-mb-solution="ch23-sol04" data-mb-for="ch23-ex04">

**解。** 对 $f:\mathbb N\to[0,1]$，在每个 $[n,n+1]$ 之间连直线并在 $x\le1$ 取常数 $f(1)$，得到连续 $F:\mathbb R\to[0,1]$。由定理 $F$ 延拓到 $\beta\mathbb R$。对任意两个不同的 $\beta\mathbb N$ 点，积模型中的某个坐标函数 $f$ 的延拓取值不同。若两个点在延拓映射下的像相同，延拓后的 $F$ 在两个像处同值，限制到 $\beta\mathbb N$ 后恰是 $f$ 的延拓（由稠密性唯一），矛盾。故延拓单射，紧源到 Hausdorff 的连续单射为拓扑嵌入。其像闭且包含 $\mathbb N$；而 $X$ 在 $\beta X$ 稠密，连续像落在 $X$ 的像的闭包中。合在一起，所求像正是闭包。

</div>

<div data-mb-solution="ch23-sol05" data-mb-for="ch23-ex05">

**解。** 恒等映射的延拓与 $\beta X$ 上的恒等在稠密子集 $X$ 上相同，故二者相等。若 $f:X\to Y,h:Y\to Z$，$\beta(h\circ f)$ 与 $(\beta h)\circ(\beta f)$ 都连续，且对 $x\in X$ 都给 $h(f(x))$ 在 $\beta Z$ 中的嵌入值，故唯一性给
$$
\beta(h\circ f)=(\beta h)\circ(\beta f).
$$
若 $f$ 为同胚，对 $f$ 和 $f^{-1}$ 的两次复合应用这个等式，得到 $\beta f$ 与 $\beta(f^{-1})$ 互为逆映射，因而是同胚。

</div>

## 第二十四章

<div data-mb-solution="ch24-sol01" data-mb-for="ch24-ex01">

**解。** $A\in n+q$ 等价于 $A-n\in q$。另一方面，$D_n(A)=\{k:k+n\in A\}=A-n$，故 $A\in q+n$ 也等价于同一个条件。对有限集合 $A$，每个 $A-n$ 都有限；若 $q$ 自由，$D_q(A)=\varnothing$，所以 $A\notin p+q$，无论 $p$ 是谁。若 $q=n$ 是主点而 $p$ 自由，则 $D_n(A)=A-n$ 有限，仍有 $A\notin p+n$。在自然数上超滤子是自由的当且仅当不含有限集，因此两种情形都成立。

</div>

<div data-mb-solution="ch24-sol02" data-mb-for="ch24-ex02">

**解。** 取开闭集 $\widehat A$。由构造，$p+q$ 在其中；而对每个主点 $b_j$，由于 $A-b_j$ 只与全体 $a_i$ 中有限多个相交，$A-b_j\notin p$，故 $p+b_j\notin\widehat A$。又因为全体 $b_j$ 的集合属于 $q$，$q$ 的每个基本开邻域 $\widehat B$（$B\in q$）都与这些主点相交：$B$ 与全体 $b_j$ 的交属于 $q$，故非空。因此左平移下 $\widehat A$ 的逆像包含 $q$ 却不包含它的任何开邻域，映射在 $q$ 处不连续。这个论证而非“不交换”本身排除了左连续性。

</div>

<div data-mb-solution="ch24-sol03" data-mb-for="ch24-ex03">

**解。** 记 $B_k=\{n:n\equiv k\bmod m\}$，其中 $k\in\mathbb Z/m\mathbb Z$。有限划分恰有一块 $B_a$ 在 $p$ 中。对任意 $n$，$B_k-n=B_{k-n}$，所以 $D_p(B_k)=B_{k-a}$。由式（24.1），$B_k\in p+p$ 当且仅当 $B_{k-a}\in p$，即 $k=2a$。幂等性迫使 $2a=a$，在循环群中消去 $a$ 得 $a=0$。因此 $p$ 选中的块是 $B_0=m\mathbb N$。这里没有声称选中每个倍数集就已足以保证幂等。

</div>

<div data-mb-solution="ch24-sol04" data-mb-for="ch24-ex04">

**解。** 归纳时把尾集合改为 $\{n:n>2\sum_{j=1}^{k}x_j\}$ 即可；这个集合依然余有限，所以与原来的有限个 $A^*$ 条件可以同时满足，也不会破坏有限和同色的归纳不变量。若两个有限指标集不同，令 $i$ 为其对称差的最大元素。两和相减后，绝对值至少为 $x_i-\sum_{j<i}x_j>0$，因为较小指标的系数只能是 $0,\pm1$。故两和不同。我们只用了从充分大的尾部取数的自由性，没有给出数值搜索上界。

</div>

<div data-mb-solution="ch24-sol05" data-mb-for="ch24-ex05">

**解。** 若 $A$ 属于一个幂等 $p$，§24.3 的构造不需重新涂色，可直接在这个 $A$ 内给一列严格递增数及其全部有限和。特别地，$x_1,x_2,x_1+x_2$ 均在 $A$，且 $x_1\ne x_2$，与第一条假设矛盾。如果只排除 $u,2u$，序列的有限和不允许重复同一指标，因此并没有要求 $2x_1$ 落在 $A$。而且此排除真的可能与幂等相容：将正整数按 $2$ 在其素因子分解中出现的次数之奇偶分为两类。把 $u$ 加倍总会换类，每一类都不包含一对 $u,2u$；任何幂等超滤子却必选这两类中的一类。这与定理不矛盾。

</div>

## 第二十五章

<div data-mb-solution="ch25-sol01" data-mb-for="ch25-ex01">

**解。** 令 $h(x)=\log(x/(1-x))$，这是从 $(0,1)$ 到 $\mathbb R$ 的严格递增同胚。取 $\rho(x,y)=|h(x)-h(y)|$，则 $h$ 按新距离是到完备实线上的等距双射，故 $\rho$ 完备且拓扑未改。对 $x_n=1/(n+1)$，有 $h(x_n)=-\log n$，所以 $\rho(x_n,x_{2n})=\log2$ 恒不趋零。这条原距离的 Cauchy 列在新距离下不再 Cauchy。

</div>

<div data-mb-solution="ch25-sol02" data-mb-for="ch25-ex02">

**解。** $C$ 在实线上闭且有界，所以用相对的通常距离是可分、紧且完备的。去掉零点以后，每个 $1/n$ 都有相对开区间只含自身，因而剩余空间带离散拓扑。离散距离取异点距离为一，Cauchy 列最终必须恒定，所以这是一把相容完备度量；空间可数，故 Polish。但是全体单点构成开覆盖，有限个单点只能覆盖有限个成员，因此这个无穷离散空间不紧。

</div>

<div data-mb-solution="ch25-sol03" data-mb-for="ch25-ex03">

**解。** 以 $\{x:x_m=1\}$ 表示确定第 $m$ 项的开柱，则
$$
Z=\bigcap_{n\ge1}\bigcup_{m\ge n}\{x:x_m=1\}.
$$
每个内层并都开且稠密，因为任何指定了有限多个坐标的柱都可在更后的坐标置一；交集也是稠密的（任何有限前缀后面都可加无穷多个一）。对 $(k_j)_{j\ge1}\in\mathbb N_0^\mathbb N$，依次写 $k_1$ 个零、一个一、$k_2$ 个零、一个一，如此继续。每个 $Z$ 中的二进制列都能唯一读出这样的各段零个数，给出双射。确定原列的有限多段即可确定输出的任意给定有限前缀，故写入映射连续；反读时只需看到第 $j$ 个一即可确定前 $j$ 段零个数，所以逆映射也连续。

</div>

<div data-mb-solution="ch25-sol04" data-mb-for="ch25-ex04">

**解。** 开柱是对有限个坐标规定某个值的交。单个坐标在离散空间里既开又闭，所以这类非空柱既开又闭。取未规定的一个坐标，该柱在该坐标上的连续投影是全体 $\mathbb N$，而无穷离散空间不紧，故该柱不紧。若某点有紧邻域 $K$，可在 $K$ 的某个含该点的开集中放入一个开柱。此柱在环境中闭，因而在 $K$ 中也闭，若 $K$ 紧就会使它紧，矛盾。

</div>

<div data-mb-solution="ch25-sol05" data-mb-for="ch25-ex05">

**解。** 非空闭子空间可用原空间的一把完备距的限制，因闭性仍完备；它也可分，因而仍 Polish。若它可数又没有孤立点，每个单点都是闭而无内点，从而相对于自身是一个可数个无处稠密集的并，违反 Baire 定理。故必有孤立点。另一方面，通常拓扑下的 $\mathbb Q$ 可数而没有孤立点，同一论证给它不是 Polish；但可以枚举它的所有点，用离散的 $\mathbb N$ 作定义域。离散定义域到任何拓扑空间的函数都连续，枚举给出的确是连续满射，说明一般的连续像并不保 Polish 性。

</div>

## 第二十六章

<div data-mb-solution="ch26-sol01" data-mb-for="ch26-ex01">

**解。** 令 $U=(0,1)\cup(1,2)$，$A$ 与它只差可数个有理点。每个单点在实线上闭且无内点，因此差集贫。$U$ 的闭包是 $[0,2]$，其内部是 $(0,2)$，严格包含 $U$（多了点 $1$），所以 $U$ 不是正则开。按命题 26.3，$(0,2)$ 是唯一的正则开代表。这也可直接看出：将 $U$ 改为 $(0,2)$ 只改动一个单点，不影响按贫集取商后的类。

</div>

<div data-mb-solution="ch26-sol02" data-mb-for="ch26-ex02">

**解。** $\mathbb Q$ 是闭单点的可数并，故 Borel，其补也 Borel。$f$ 只取零与一，目标开集的原像只有空集、实线、$\mathbb Q$ 或其补集四种，因此 $f$ 可测。取 $G=\mathbb R\setminus\mathbb Q$，它是稠密 $G_\delta$，且 $f|_G$ 恒为零，所以连续。但在任一实数的任一开邻域中有有理数也有无理数，因而 $f$ 总在其中同时取零与一，振荡不能被压到 $1/2$ 以下，所以原函数处处不连续。

</div>

<div data-mb-solution="ch26-sol03" data-mb-for="ch26-ex03">

**解。** 由命题 26.2，每个 $f_j$ 的开集原像具有 Baire 性质；对每个 $j$ 用定理 26.4 找稠密 $G_\delta$ 集 $G_j$，使该函数限制连续。令 $G=\bigcap_jG_j$。它仍是可数个稠密开集的交，由 $X$ 是 Baire 空间知它稠密；由 $G_\delta$ 子空间定理，$G$ 以相对拓扑仍为 Polish。限制到更小的 $G$ 后各坐标映射依旧连续；积拓扑的子基原像只依赖一个坐标，故联合映射也连续。

</div>

<div data-mb-solution="ch26-sol04" data-mb-for="ch26-ex04">

**解。** Borel 集有 Baire 性质。若 $A$ 不是贫集，由 Pettis 引理，$A-A$ 含零的一个开邻域。$A$ 是子群，故 $A-A=A$；因此存在 $\varepsilon>0$ 使 $(-\varepsilon,\varepsilon)\subset A$。对任意 $x\in\mathbb R$，选正整数 $n$ 使 $|x/n|<\varepsilon$，于是 $x/n\in A$，由加法封闭性 $x=n(x/n)\in A$。故 $A=\mathbb R$。$\mathbb Q$ 是可数个闭单点的并，每个单点都无内点，所以它虽然稠密，仍属于贫集情形，不触发 Pettis 的非贫假设。

</div>

<div data-mb-solution="ch26-sol05" data-mb-for="ch26-ex05">

**解。** 实线加法群是 Baire 拓扑群，目标实线第二可数。题设的加法性给出群同态，开集原像的 Baire 性质由题设提供，故推论 26.6 给 $f$ 连续。令 $c=f(1)$，逐次相加和取负知 $f(m)=mc$ 对所有整数 $m$ 成立。若 $n>0$，则 $n f(m/n)=f(m)=mc$，所以 $f(q)=cq$ 对所有有理数 $q$ 成立。任取有理列 $q_j\to x$，由连续性得 $f(x)=\lim_jcq_j=cx$。

</div>

## 第二十七章

<div data-mb-solution="ch27-ex01-answer" data-mb-for="ch27-ex01">

**解。** 三个 $(-4^{-(n+1)},4^{-(n+1)})$ 之和包含于 $(-4^{-n},4^{-n})$，因为 $3\cdot4^{-(n+1)}<4^{-n}$，$n=0$ 的包含也成立。记 $t=|x|$，取最大的 $N$ 使 $t<4^{-N}$，则 $4^{-(N+1)}\le t<4^{-N}$。因而
$$
\sqrt t< w(x)=2^{-N}\le2\sqrt t.
$$
一项分解给 $d_L(0,x)\le w(x)$。而 $x\notin V_{N+1}$，由 (27.3) 得 $d_L(0,x)\ge 2^{-(N+1)}=w(x)/2$。合起来，$\tfrac12\sqrt t\le d_L(0,x)\le2\sqrt t$。

</div>

<div data-mb-solution="ch27-ex02-answer" data-mb-for="ch27-ex02">

**解。** 每项是截断的坐标距离；由 $\min(1,a+b)\le\min(1,a)+\min(1,b)$ 可逐项加出三角不等式。若和为零，每个坐标差都为零；同时平移不改任何坐标差。给一个目标半径 $\varepsilon$，选 $N$ 使 $\sum_{n>N}2^{-n}<\varepsilon/2$，再只限制前 $N$ 个坐标，使这些有限项之和小于 $\varepsilon/2$，就能落入所给度量球。反过来，若一个乘积邻域在有限多个坐标 $j$ 要求 $|x_j-y_j|<\delta_j$，取度量半径小于这些 $2^{-j}\min(1,\delta_j)$ 的最小值，即可同时满足要求。因此两种拓扑相同。

</div>

<div data-mb-solution="ch27-ex03-answer" data-mb-for="ch27-ex03">

**解。** 取离散拓扑的加法 $\mathbb R$ 仍是 Hausdorff 拓扑群；在零点，$\{0\}$ 已是局部基。取距离 $d(x,y)=\mathbf1_{\{x\ne y\}}$，它左、右不变并诱导离散拓扑。若有可数开集基，那么每个单点开集 $\{x\}$ 都必须包含一个包含 $x$ 的基本开集；该基本开集只可能就是 $\{x\}$。实数不可数，故不存在整体可数开集基。定理只要求单位元处可数局部基。

</div>

<div data-mb-solution="ch27-ex04-answer" data-mb-for="ch27-ex04">

**解。** $\sqrt{a+b}\le\sqrt a+\sqrt b$，并且用一截断仍保三角不等式，所以 $d_2$ 是度量。两者都平移不变；对 $0<\varepsilon<1$，$d_1<\varepsilon^2$ 等价于 $d_2<\varepsilon$，故相容且一致等价。若有 $d_2\le C d_1$，取 $|x-y|=t\downarrow0$，比值 $d_2/d_1=t^{-1/2}$ 无界。若有 $d_1\le C' d_2$，取 $t\to\infty$，此时 $d_2=1$ 而 $d_1=t$。所以更不可能双 Lipschitz 等价。

</div>

<div data-mb-solution="ch27-ex05-answer" data-mb-for="ch27-ex05">

**解。** 共同左乘 $a$ 后，每个坐标的像变为 $a(g(i)),a(h(i))$，因为 $a$ 单射，等同关系完全不改，所以 $d_L$ 左不变。单位置换与 $(12)$ 相异于坐标一、二，距离为 $1/2+1/4=3/4$。两者右乘 $s=(23)$ 后，相异处为 $i$ 使 $s(i)\in\{1,2\}$，即一、三；距离为 $1/2+1/8=5/8$。这两个距离不同，所以不右不变。

</div>

## 第二十八章

<div data-mb-solution="ch28-ex01-answer" data-mb-for="ch28-ex01">

**解。** 加法群逆元为 $-x$，而 $|-x-(-y)|=|x-y|$，所以 $d_R=d_L=D$。有理数在完备的实数空间中稠密，且加法在该处已经连续，故度量完备化是带通常加法的 $\mathbb R$。例如 $q_n=\lfloor10^n\sqrt2\rfloor/10^n$ 为有理 Cauchy 列，在 $\mathbb R$ 趋于 $\sqrt2$；若它也在有理数中收敛，作为实数列的极限仍必须是同一个 $\sqrt2$，矛盾。

</div>

<div data-mb-solution="ch28-ex02-answer" data-mb-for="ch28-ex02">

**解。** 当 $m>n$，对每个 $i\le n$ 两置换都把它送到 $i+1$。因而 $d_L(g_n,g_m)\le\sum_{i>n}2^{-i}=2^{-n}$。但逆置换在一号坐标上分别读出 $n+1$ 与 $m+1$，所以 $d_R(g_n,g_m)=d_L(g_n^{-1},g_m^{-1})\ge1/2$。这恰好给出一侧 Cauchy、另一侧不 Cauchy 的定量证据。

</div>

<div data-mb-solution="ch28-ex03-answer" data-mb-for="ch28-ex03">

**解。** 设已给的有限部分双射为 $f:S\to T$，$S,T$ 同基数。取 $U=S\cup T$。在 $S$ 上保持 $f$ 不变，再用任意双射把 $U\setminus S$ 送到 $U\setminus T$；二者同基数，所以这可能。所得是 $U$ 上的置换，令它在 $U$ 外为恒等便是有限支撑置换。对给定 $g$，取 $S=\{1,\ldots,N\}\cup g^{-1}(\{1,\ldots,N\})$、$T=g(S)$，把 $g|_S$ 按此延拓。这样 $h_N$ 直接在前 $N$ 个点复制正向读数，同时每个 $i\le N$ 的 $g^{-1}(i)$ 也在 $S$，故 $h_N(g^{-1}(i))=i$，逆向读数也复制。

</div>

<div data-mb-solution="ch28-ex04-answer" data-mb-for="ch28-ex04">

**解。** 在加法群中取负不改各坐标绝对差，所以双边度量就是给定度量。若 $(x^{(j)})$ 是 Cauchy 列，则固定第 $n$ 坐标，缩小度量阈值到 $2^{-n}\varepsilon$（$0<\varepsilon<1$）可知这一坐标是实数 Cauchy 列。令各实极限组成数列 $x$；前 $N$ 坐标逐个收敛，尾部度量总贡献小于或等于 $2^{-N}$，所以全列在乘积度量中趋于 $x$。因此全空间完备。任一数列可由保留前 $N$ 坐标、其余填零的数列在同一度量下逼近，误差至多 $2^{-N}$，所以有限支撑子群稠密，完备化为全空间。

</div>

<div data-mb-solution="ch28-ex05-answer" data-mb-for="ch28-ex05">

**解。** 把 (28.3) 用到整个 $S_\infty$。对其任一 $D$-Cauchy 列，正向和逆向每个坐标最终都稳定，记极限分别为 $g,h$。例如 $h(j)=i$ 时，最终 $g_n^{-1}(j)=i$，所以最终 $g_n(i)=j$，给 $g(i)=j$。反过来同理，得到 $gh=hg=\mathrm{id}$。因此 $g$ 仍是置换，有限前段配尾和又说明 $D(g_n,g)\to0$，故 $D$ 是相容的完整度量。
若存在另一个相容且左不变的完整度量，推论 27.3 保证它与 (28.3) 的左度量有同样的 Cauchy 列。例 28.3 的循环置换就会在该完整度量下收敛，却因逐坐标极限漏掉一而在原拓扑没有置换极限。这是矛盾，所以相容完整的度量不能兼具左不变性。

</div>
