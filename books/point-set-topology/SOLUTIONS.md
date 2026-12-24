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

## 第二十九章　序列闭包、商拓扑与 Arens 两层空间

<div data-mb-solution="ch29-ex01-answer" data-mb-for="ch29-ex01">

若 $(\alpha_n)$ 各项低于 $\omega_1$，则 $\beta=\sup_n\alpha_n$ 仍是可数序数。邻域 $(\beta,\omega_1]$ 完全避开这列，故它不能趋于 $\omega_1$。但任一包含 $\omega_1$ 的开邻域都含一段尾区间，从而含有低于 $\omega_1$ 的点，所以 $[0,\omega_1)$ 并不闭。取函数 $f(\omega_1)=1$、其余为零。极限低于 $\omega_1$ 的序列最终在开集 $[0,\omega_1)$ 中，而趋于 $\omega_1$ 的序列最终等于 $\omega_1$（否则从其中的真可数序数抽子列，仍须趋于 $\omega_1$）。所以 $f$ 序列连续；$\{1\}$ 的原像不是开集，因而不连续。

</div>

<div data-mb-solution="ch29-ex02-answer" data-mb-for="ch29-ex02">

偶数行各有无穷多个点，奇数行各只有一个，所以能由 $B$ 走到的行点恰是 $p_{2k}$。从任一孤立点序列都不能直接到 $p$，因此 $s(B)=B\cup\{p_{2k}:k\ge1\}$。再取一层，$p_{2k}\to p$，其余奇数行仍只有一个孤立点且不含自己的行点，故 $s(s(B))=B\cup\{p_{2k}:k\ge1\}\cup\{p\}$。

</div>

<div data-mb-solution="ch29-ex03-answer" data-mb-for="ch29-ex03">

将邻域基列为 $W_k$。每个 $W_k$ 含所有足够大的行的某个尾段，因此可递归取严格递增的行号 $n_k$ 和一个 $p_{n_k,m_k}\in W_k$。定义 $a(n_k)=m_k+1$，其他行的值取一。则 $U(1,a)$ 是 $p$ 的邻域却不含任一被选点，故对每个 $k$ 都有 $W_k\not\subseteq U(1,a)$。这与邻域基的定义矛盾。

</div>

<div data-mb-solution="ch29-ex04-answer" data-mb-for="ch29-ex04">

第零副本的极限映为 $p$，它的第 $n$ 个孤立点映为 $p_n$；第 $n$ 副本（$n\ge1$）的极限映为 $p_n$，第 $m$ 个孤立点映为 $p_{n,m}$。若集合的原像在每个副本里开，则凡含 $p_n$ 时，它就含第 $n$ 行的某个尾段；凡含 $p$ 时，它还含所有充分大的 $p_n$，每行尾段可有独立阈值。这恰是（29.1）及行邻域的开条件。反过来，具备这些条件的集合在每个副本的原像显然开。映射是满射，因而是商映射。

</div>

<div data-mb-solution="ch29-ex05-answer" data-mb-for="ch29-ex05">

若 $Y$ 闭，$Y$ 内任一序列闭集 $B$ 也在全空间中序列闭，因为取 $B$ 中序列的全空间极限仍在 $Y$，且在子空间拓扑中也是极限。于是 $B$ 闭。若 $Y$ 开，取 $B\cup(X\setminus Y)$；某一列若极限在 $Y$，尾部一定进入 $Y$，于是尾部属于 $B$，极限也在 $B$。所以这个并集在全空间序列闭，因而闭；交回 $Y$ 便知 $B$ 在 $Y$ 内闭。最后令 $Y$ 是 $S_2$ 的孤立点与 $p$ 的并。全体孤立点在 $Y$ 中仍以 $p$ 为闭包点，但没有一列孤立点趋于 $p$；它们在 $Y$ 序列闭而不闭，故 $Y$ 不是序列空间。

</div>

## 第三十章　几乎不交族与紧的两层序列空间

<div data-mb-solution="ch30-ex01-answer" data-mb-for="ch30-ex01">

子空间 $A$ 的各点都孤立，因它无限，单点开覆盖没有有限子覆盖。$p_A$ 的每个邻域都含 $A$ 的尾部，故 $p_A\in\overline A$。对别的新点 $p_B$，可删掉有限交 $A\cap B$ 得到不碰 $A$ 的邻域；对不属于 $A$ 的整数用单点邻域。$\infty$ 也不在闭包，因为 $X_\mathcal A\setminus K_A$ 与 $A$ 不交且含 $\infty$。故闭包恰为 $K_A$。

</div>

<div data-mb-solution="ch30-ex02-answer" data-mb-for="ch30-ex02">

若 $\mathcal A=\{A_1,A_2,\ldots\}$，取 $F_n=\{1,\ldots,n\}$，则 $F_n\cup K_{A_1}\cup\cdots\cup K_{A_n}$ 的补集构成 $\infty$ 处的递减可数基：任一个（30.1）的有限并都包含在这些紧集的某一项里。反过来，若有可数邻域基，可先将每项向内缩成（30.1）的补集，仍是可数基。对任意 $p_A$，存在不含它的 $\infty$ 邻域，故必有一个基邻域不含它。于是可数个基邻域的补集并起来，已包含所有标签 $p_A$。每个补集只含有限个标签，所以 $\mathcal A$ 至多可数，矛盾。

</div>

<div data-mb-solution="ch30-ex03-answer" data-mb-for="ch30-ex03">

设 $E$ 为偶数集，$O$ 为奇数集；$O$ 与每个分支不交，故族在全体整数上还可加入 $O$，并不最大。$E$ 不能被有限分支几乎覆盖，因为选出的有限分支之外还有一条分支，且这条分支几乎全部还在 $E$。但是 $E$ 的每个无限子集都与某个分支相交无穷，这是在 $E$ 内的极大性，所以没有一列 $E$ 点直达 $\infty$。先由 $E$ 达到各 $p_A$，再取一列互异标签能到 $\infty$。相比之下，递增枚举 $O$ 时，每个（30.1）的有限并只挡掉其中有限点，所以这一列直达 $\infty$。

</div>

<div data-mb-solution="ch30-ex04-answer" data-mb-for="ch30-ex04">

任取无限多个互异标签 $p_{A_n}$。整数处有单点邻域，不含任何标签；任一新点处有只含它自己这个标签的邻域。因此任何互异标签子列在原空间都没有极限，$\Psi(\mathcal A)$ 不序列紧致，并不取决于极大性。添上 $\infty$ 后，这列标签最终避过任一个（30.1）的有限并，正是趋于新点的收敛列。

</div>

<div data-mb-solution="ch30-ex05-answer" data-mb-for="ch30-ex05">

若族极大而连续 $f:\Psi(\mathcal A)\to\mathbb R$ 无界，因整数集稠密，每个非空开集 $\{|f|>M\}$ 都能挑出一整数。逐次提高 $M$，可取互异整数 $n_j$ 使 $|f(n_j)|\to\infty$。极大性给一个 $A$ 含无穷多个 $n_j$；这些项组成子列趋于 $p_A$，由连续性其像应趋于有限的 $f(p_A)$，矛盾。若族不极大，取一个与每个分支交有限的无限整数集 $D$，枚举为 $\{d_1,d_2,\ldots\}$。定义 $f(d_j)=j$，所有其余点（包括新点）取零。整数孤立，连续性只须在新点核查：每个 $p_A$ 的某个尾邻域避开 $D$，所以在该邻域 $f$ 恒为零。得到一个无界连续函数，故空间不伪紧。

</div>

## 第三十一章

<div data-mb-solution="ch31-ex01-answer" data-mb-for="ch31-ex01">

有 $\sup_{n\geq1}(\omega+n)=\omega+\omega$。任给 $\beta<\omega+\omega$，若 $\beta<\omega$，所有序列项都超过它；若 $\omega\leq\beta<\omega+\omega$，则 $\beta=\omega+k$ 对某有限 $k$ 成立，从 $n>k$ 起序列就在 $(\beta,\omega+\omega]$ 内。按极限序数的尾邻域基，这证明收敛到 $\omega+\omega$。关于 $\omega$，开初段 $[0,\omega+1)$ 是它的邻域，但所有 $n\geq1$ 的 $\omega+n$ 都不属于它，所以并不收敛到 $\omega$。

</div>

<div data-mb-solution="ch31-ex02-answer" data-mb-for="ch31-ex02">

开初段 $[0,\alpha)$（$\alpha<\omega_1$）覆盖整个 $L$，因此若子集紧，其中必有有限个初段覆盖它，合并为其中最大一个，得到序数上界。$L$ 为 Hausdorff，紧子集也闭。反之若 $C$ 闭且 $C\subseteq[0,\beta]$ 对某 $\beta<\omega_1$，则 $C$ 是紧闭段的闭子集，因此紧。例子 $D=[0,\omega)$ 含所有有限序数，是有界但不闭的；它缺少极限点 $\omega$。也可由它的孤立点单点开覆盖没有有限子覆盖直接证明不紧。

</div>

<div data-mb-solution="ch31-ex03-answer" data-mb-for="ch31-ex03">

令 $\beta=\sup D$，可数性保证 $\beta<\omega_1$。开尾邻域 $(\beta,\omega_1]$ 与 $D$ 不交，故 $\omega_1$ 不是 $D$ 的闭包点。而每个末端的尾邻域都与整个 $L$ 相交，所以 $\omega_1\in\overline L$。这恰违背可数紧度要求，即每个集的每个闭包点都能从某个可数子集得到。同时从 $L$ 取出的任何序列值域可数，从前一论证知其不可能收敛到 $\omega_1$。因而 $L$ 在 $K$ 中序列闭却并非闭，违反序列空间的定义。

</div>

<div data-mb-solution="ch31-ex04-answer" data-mb-for="ch31-ex04">

随着 $n\to\infty$，有限偶序数序列 $2n$ 与有限奇序数序列 $2n+1$ 都收敛到 $\omega$。若 $f$ 连续，两列像都应趋于 $f(\omega)$；一列恒零，另一列恒一，矛盾。因此所规定的赋值不能连续延伸。反过来取 $f=\mathbf1_{\{0\}}$，即在零处为一，其他点为零。零单点是开闭集（序拓扑中零孤立，Hausdorff 中单点闭），故该函数连续、非恒定，但从序数一开始整段恒零。

</div>

<div data-mb-solution="ch31-ex05-answer" data-mb-for="ch31-ex05">

对每个 $f_k$ 使用定理 31.2，取各自恒定的尾段下界 $\alpha_k<\omega_1$。由 (31.1)，$\alpha=\sup_k\alpha_k$ 仍小于 $\omega_1$，因此从 $\alpha$ 起所有函数同时恒定。不可数族不一定具有这样的共同尾段：对每个 $\gamma<\omega_1$ 取 $g_\gamma=\mathbf1_{[0,\gamma]}$。这个初段既开（等于 $[0,\gamma+1)$）又闭，所以函数连续，且各自从 $\gamma+1$ 起恒零。但对任意拟议的共同下界 $\beta$，函数 $g_\beta$ 在 $\beta$ 处为一、在 $\beta+1$ 处为零，故在该尾段还未恒定。

</div>

## 第三十二章

<div data-mb-solution="ch32-ex01-answer" data-mb-for="ch32-ex01">

完整竖边 $\{\omega_1\}\times S$、完整横边 $K\times\{\omega\}$ 在 $T$ 中闭；与 $X$ 相交后得到 $A,B$，故相对闭。$A$ 的每个点 $(\omega_1,n)$ 在其子空间中可由 $K\times\{n\}$ 单独隔离，所以 $A$ 同胚于可数离散集，自身的单点开覆盖可数且无有限子覆盖。因此既不紧也不可数紧。$B$ 由第一坐标同胚于 $L$，据定理 31.1 可数紧但不紧。两条闭边虽然看起来都缺少末端，却并不具有相同的可数紧性。

</div>

<div data-mb-solution="ch32-ex02-answer" data-mb-for="ch32-ex02">

取开集 $U=X\setminus A$，它开因为 $A$ 闭。对每个 $n<\omega$ 再取 $U_n=(K\times\{n\})\cap X$，因为 $n$ 孤立，$U_n$ 也开。这两类集合组成可数覆盖：$U$ 盖掉 $A$ 外的点，$U_n$ 盖掉 $A$ 上相应第 $n$ 点。如果只取有限多个 $U_n$，一定存在另一个自然数 $m$ 未被选取，它对应的 $(\omega_1,m)\in A$ 既不属于 $U$，也不属于所选的 $U_n$，故未被覆盖。这是一个直接证明 $X$ 不可数紧的开覆盖。

</div>

<div data-mb-solution="ch32-ex03-answer" data-mb-for="ch32-ex03">

在第二因子 $S$ 中，有限初段 $[0,m]$ 与它的补 $(m,\omega]$ 都是开闭集。所以可取
$$
U_m=(K\times[0,m])\cap X,\qquad V_m=(K\times(m,\omega])\cap X .
$$
两者开且不交，前者包含 $A_m$，后者包含 $B$。若想对所有 $m$ 使用这对构造，就需要取所有 $U_m$ 的并及所有 $V_m$ 的交；但后一个交仅为 $B$，在 $X$ 中不是开集。任一 $(\beta,\omega)$ 的积邻域都包含 $(\beta,n)$ 对充分大的有限 $n$，所以没有只落在 $B$ 中的邻域。有限初段能分开不能推出整个 $A$ 能分开。

</div>

<div data-mb-solution="ch32-ex04-answer" data-mb-for="ch32-ex04">

对每一有限行，定理 32.2 证明该行连续实函数最终恒定，而末端的连续性迫使其常值等于 $f(\omega_1,n)=1/(n+1)$。取所有行尾段及最高横边尾段下界的上确界 $\alpha<\omega_1$，再选固定 $\beta>\alpha$。由这条竖列的连续性，
$$
f(\beta,\omega)=\lim_{n\to\infty}f(\beta,n)
=\lim_{n\to\infty}\frac1{n+1}=0.
$$
因这一 $\beta$ 又处于最高横边的恒定尾段，所以整条横边的尾常值为零。延拓到角时，充分晚的长方向和短方向邻域内也只有这些趋零的行常数，所以唯一的连续延拓值是零。

</div>

<div data-mb-solution="ch32-ex05-answer" data-mb-for="ch32-ex05">

积邻域补集按 De Morgan 律为
$$
([0,\alpha]\times S)\ \cup\ (K\times[0,m]).
$$
两项均为紧集的有限积，因此它们的并在 $T$ 中紧，且不含 $p$；看作 $X$ 的子集仍紧。反之若 $C\subseteq X$ 为紧集，它在 Hausdorff 的 $T$ 中闭，且不含角，所以 $T\setminus C$ 是 $p$ 的开邻域。按积拓扑基，存在某 $\alpha<\omega_1$、$m<\omega$ 使题中的积尾邻域包含于 $T\setminus C$。取补得到 $C$ 包含于该型紧集内。这证明了所列角邻域与一点紧化的邻域基确实一致。

</div>

## 第三十三章

<div data-mb-solution="ch33-ex01-answer" data-mb-for="ch33-ex01">

三个序列在普通实数轴中全都趋零。对下限拓扑，$1/n\geq0$ 对所有 $n$ 成立，故应收敛到零；$-1/n$ 始终在零左侧，在邻域 $[0,1)$ 中不出现，不能收敛。交替的 $(-1)^n/n$ 也有无穷多个负项，故不最终属于该邻域。由命题 33.1 的充分必要条件，后两个序列均不在下限拓扑下趋零。

</div>

<div data-mb-solution="ch33-ex02-answer" data-mb-for="ch33-ex02">

在下限拓扑中，$[a,b)$ 既是基本开集又为闭集，其补 $(-\infty,a)\cup[b,\infty)$ 是开集。因此闭包、内部都等于 $[a,b)$ 本身；普通实数拓扑下闭包是 $[a,b]$，内部是 $(a,b)$。特征函数 $\mathbf1_{[a,b)}$ 只取零和一，任意实开集的原像均为全空间、空集、$[a,b)$ 或其补，四者都开，所以在下限拓扑中连续。这体现开闭基与连续零一函数的紧密关联。

</div>

<div data-mb-solution="ch33-ex03-answer" data-mb-for="ch33-ex03">

每个非空下限开集含一个非空的 $[a,b)$，其中普通内部 $(a,b)$ 更已含有理点，故 $\mathbb Q$ 稠密。但若 $x$ 为无理数，考虑下限邻域 $[x,x+1)$。任何包含 $x$ 的有理端点基本区间 $[p,q)$ 必有 $p<x<q$（$p,q$ 有理且 $x$ 无理），于是它包含 $p<x$，不能成为 $[x,x+1)$ 的子集。这就表明仅取有理端点的候选集合不满足基的局部细化性质。可分并不强制给出一组可数拓扑基。

</div>

<div data-mb-solution="ch33-ex04-answer" data-mb-for="ch33-ex04">

若 $O=\bigcup_{x\in A}(x,b_x)$ 且 $D=A\setminus O$，对其中两点 $x<y$，若 $y<b_x$ 便会推出 $y\in(x,b_x)\subseteq O$，与 $y\in D$ 矛盾。故 $b_x\leq y$，区间 $(x,b_x)$ 与后一个 $(y,b_y)$ 不交。每个区间取到一个有理数，不交保证这些有理数各不相同。因此 $D$ 至多可数，可能有无穷多个点却不可能不可数。余下点可逐个添加对应覆盖项，只需可数多个。

</div>

<div data-mb-solution="ch33-ex05-answer" data-mb-for="ch33-ex05">

在 $[0,1]$ 的下限相对拓扑中，$\{1\}=[1,2)\cap[0,1]$ 是开集，$[0,1-1/n)$（$n\geq2$）也开。这些区间随 $n$ 增大覆盖 $[0,1)$，再加单点便覆盖全段。任取有限多项，设所取区间的最大右端为 $b<1$，则 $(b+1)/2$ 没被这些项覆盖，也不是单点一，所以无有限子覆盖。这证明闭区间在更细的拓扑下并不紧。但定理 33.1 与推论 33.1 均对任意子集成立，因此该闭区间仍 Lindelöf 且正规。

</div>

## 第三十四章

<div data-mb-solution="ch34-ex01-answer" data-mb-for="ch34-ex01">

若 $s=x+y>0$，取 $[x,x+1)\times[y,y+1)$ 即可，任一点的两坐标和不小于 $s$，不能在 $D$ 上。若 $s<0$，令 $\varepsilon=-s/3>0$，取 $[x,x+\varepsilon)\times[y,y+\varepsilon)$；其中任意点的坐标和严格小于 $s+2\varepsilon=s/3<0$，也不能在 $D$ 上。故对所有不属于 $D$ 的点都找到不交 $D$ 的基本开邻域，直接证其闭。

</div>

<div data-mb-solution="ch34-ex02-answer" data-mb-for="ch34-ex02">

考虑 $\iota:\mathbb R_\ell\to\Delta$，$\iota(x)=(x,x)$。基本矩形 $[a,b)\times[c,d)$ 与 $\Delta$ 的原像是两半开区间之交，仍为下限开集。反过来第一坐标投影限制在 $\Delta$ 上是 $\iota$ 的连续逆，故 $\Delta$ 同胚于下限直线，不离散。具体地，$(x,x)$ 附近任一右上角局部矩形都含一些 $(x+\varepsilon,x+\varepsilon)$。反对角线若使第一坐标增加，第二坐标必须减少，因而右上角矩形只能含本点，没有这样的邻近反对角线点。

</div>

<div data-mb-solution="ch34-ex03-answer" data-mb-for="ch34-ex03">

任一非空基本矩形的两个半开因子各含有理数，故其中有一对有理坐标，$\mathbb Q^2$ 稠密且可数。若两个连续函数在该集上一致，则它们的相等点集是连续映射 $(f,g)$ 到 $[0,1]^2$ 的闭对角线的原像，因而闭；该闭集包含整个稠密集，所以只能是 $P$。对一般连续实函数，同一道理用 $\mathbb R^2$ 的闭对角线仍成立，因此限制映射 $C(P,\mathbb R)\to\mathbb R^{\mathbb Q^2}$ 为单射。后者基数是 $\mathfrak c^{\aleph_0}=\mathfrak c$，即所求上界。

</div>

<div data-mb-solution="ch34-ex04-answer" data-mb-for="ch34-ex04">

由命题 34.1，$D$ 闭且离散。任一 $A\subseteq D$ 本身在 $D$ 中闭，又由于 $D$ 在 $P$ 中闭，故 $A$ 在 $P$ 中闭；$D\setminus A$ 同样闭。若 $P$ 正规 Hausdorff，Urysohn 引理给 $f_A:P\to[0,1]$ 使前集取一、后集取零。对不同 $A,B$，至少有一个点在其对称差中，所以 $f_A\ne f_B$。由 $|D|=\mathfrak c$ 得到至少 $2^{\mathfrak c}$ 个连续函数，而练习 34.3 的上界为 $\mathfrak c$，与 Cantor 定理矛盾。故假设的正规性不成立。

</div>

<div data-mb-solution="ch34-ex05-answer" data-mb-for="ch34-ex05">

覆盖为
$$
\{P\setminus D\}\cup\{[x,x+1)\times[-x,-x+1):x\in\mathbb R\}.
$$
每个矩形按命题 34.1 的证明恰含唯一反对角线点 $(x,-x)$。因此删去索引为 $x_0$ 的矩形就失去 $(x_0,-x_0)$，其他矩形及补集均不能补上该点。任何子覆盖必须保留所有这些矩形，数目至少连续统，不可能可数。另一方面两个因子都是同一个下限实数轴，各自按定理 33.1 甚至遗传 Lindelöf。这证明 Lindelöf 性没有被任意有限积保持的结论。

</div>

## 第三十五章

<div data-mb-solution="ch35-ex01-answer" data-mb-for="ch35-ex01">

第一集合不含第一坐标为 $a$ 的点，而投影上确界为 $a$，所以其最小上界是 $a^-$。第二集合已经有最大元素 $a^-$，上确界仍是 $a^-$。若再加入 $a^+$，最大元素改为 $a^+$，故上确界也随之改变。三个集合的投影上确界完全相同，却能在字典序中给不同的上端读数，正是保留两枚分裂点的作用。

</div>

<div data-mb-solution="ch35-ex02-answer" data-mb-for="ch35-ex02">

由 $a^-$ 与 $a^+$ 直接相邻，有 $L_a=\{p:p<a^+\}$、$R_a=\{p:p>a^-\}$，为两个互补的开射线，故都开闭。自然投影下 $[0,a]$ 的原像为所有第一坐标不大于 $a$ 的点，即 $L_a\cup\{a^+\}$；虽然 $a^-$ 已在 $L_a$ 内，$a^+$ 不在其中。任何只依赖第一坐标的集合对同一投影的两点都作相同选择，不能把这一对分开。因此 $L_a$ 所表达的开闭切口没有被普通区间的投影闭初段完整保留。

</div>

<div data-mb-solution="ch35-ex03-answer" data-mb-for="ch35-ex03">

当 $x_n<x$ 严格增加且趋于 $x$ 时，任给 $x^-$ 的邻域，它含有某个 $(a^+,x^+)$，其中 $a<x$。充分大的 $n$ 满足 $a<x_n<x$，两种标签点都落在这个区间中，所以两列都趋 $x^-$。若 $x_n>x$ 严格递减趋 $x$，任给 $x^+$ 的邻域，取其中的 $(x^-,b^-)$（$x<b$），充分晚的 $n$ 有 $x<x_n<b$，于是两列都趋 $x^+$。若某情形在端点无法选所述单调列，则相应假设已排除这一端点。两种极限的投影相同，但在双箭头区间上是不同点。

</div>

<div data-mb-solution="ch35-ex04-answer" data-mb-for="ch35-ex04">

若每个右孤立点 $x$ 有 $b_x>x$ 使 $[x,b_x)\cap A=\{x\}$，对另一右孤立点 $y>x$ 必有 $y\geq b_x$，故 $(x,b_x)$ 与 $(y,b_y)$ 不相交。因为每个区间含有理数，从每个区间挑一个有理数得到右孤立点集到 $\mathbb Q$ 的单射。作为例子取 $A=\{1/n:n=1,2,\ldots\}$，对 $n\geq2$ 可在 $1/n$ 右侧、$1/(n-1)$ 之前选一个区间只遇到 $1/n$，对 $n=1$ 由右端相对区间同样孤立。但普通实数拓扑下零是这组点的外部极限点，且零不属于 $A$。

</div>

<div data-mb-solution="ch35-ex05-answer" data-mb-for="ch35-ex05">

可取 $a_n=x(1-1/(n+1))$ 与 $b_n=x+(1-x)/(n+1)$，分别严格递增至 $x$ 和递减至 $x$。则 $(a_n^+,x^+)$ 组成 $x^-$ 的邻域基，$(x^-,b_n^-)$ 组成 $x^+$ 的邻域基。$0^-$ 是最小点且有直接后继 $0^+$，初始开射线 $\{p:p<0^+\}$ 恰是其单点；$1^+$ 同理为孤立点。所以各点都有可数邻域基。然而若 $\mathcal B$ 是全局基，对每个 $x$ 要从中取 $B_x$ 使 $x^-\in B_x\subseteq L_x$。当 $x<y$，$B_x$ 不含 $y^-$、$B_y$ 却含有它，所以至少有连续统多不同基元。逐点第一可数不能拼成全局第二可数。

</div>

## 第三十六章

<div data-mb-solution="ch36-ex01-answer" data-mb-for="ch36-ex01">

对互异且有界的实数列 $x_n$，单调子列定理给一条严格递增或严格递减子列，单调性和实数完备性使它收敛到 $x\in[0,1]$。若增加，练习 35.3 说明 $x_n^-$ 与 $x_n^+$ 在这条子列上都趋向 $x^-$；若减小，则都趋向 $x^+$。于是连续性使两列函数值趋于同一个实数，其差绝对值趋零；与下界 $1/5$ 矛盾。因此不可能有无穷多个这样大的相邻跳跃。

</div>

<div data-mb-solution="ch36-ex02-answer" data-mb-for="ch36-ex02">

自然投影同时将 $x^-$、$x^+$ 映成 $x$，故 $J_\pi=\varnothing$。将 $[0,1]\cap\mathbb Q$ 无重复地枚举为 $q_1,q_2,\ldots$，定义 $f(p)=\sum_{n\geq1}2^{-n}\mathbf1_{R_{q_n}}(p)$。各开闭集特征函数连续且级数一致收敛，所以 $f$ 连续。对于有理位置 $q_n$，两侧函数值相差 $2^{-n}>0$；对于任何无理位置，两侧每一项都相等，和也相等。故跳跃集恰为有理点集，不会因为它稠密就自动出现无理点的跳跃。

</div>

<div data-mb-solution="ch36-ex03-answer" data-mb-for="ch36-ex03">

由定理 36.1，每个 $f_n$ 的非零跳跃位置 $J_{f_n}$ 至多可数。令 $A=\bigcup_n J_{f_n}$，仍可数。因为 $[0,1]$ 不可数，取 $a\notin A$；则 $f_n(a^-)=f_n(a^+)$ 对所有 $n$ 成立。于是两枚不同的相邻点在所给积映射中拥有完全相同的坐标，映射不单射。这个结论不取决于该数列函数的选择方式。

</div>

<div data-mb-solution="ch36-ex04-answer" data-mb-for="ch36-ex04">

当 $a\notin A$，目标点 $z$ 的纤维为 $\{a^-,a^+\}$，其下、上端分别为 $a^-,a^+$。因此目标开射线 $y<z$ 的原像是源空间 $\{p:p<a^-\}$，而 $y>z$ 的原像为 $\{p:p>a^+\}$，既不含 $a^-$，也不含 $a^+$，符合压缩。若 $a\in A$ 且 $z=(a,1)$，其纤维仅为 $a^+$，两射线原像分别是 $\{p:p<a^+\}$ 与 $\{p:p>a^+\}$。此时左射线恰保留 $a^-$。四份原像都是序拓扑中的开射线，从而检验了商映射在这些不同纤维处的连续性。

</div>

<div data-mb-solution="ch36-ex05-answer" data-mb-for="ch36-ex05">

定义 $F(p)=\pi(p)+\sum_n w_n h_{a_n}(p)$，其中可和正权重使第二项一致收敛，$F$ 连续。它对同一投影 $x$ 的两点之差恰为 $w_n$ 若 $x=a_n$，否则是零。因此它通过压缩映射分解成一个 $K_A$ 上的连续函数。若两个不同目标点有不同第一坐标 $x<y$，每个 $h_{a_n}$ 都随字典序非递减，而第一项增加 $y-x>0$，故它们的像严格有序。若第一坐标相同却为两枚不同目标点，此坐标一定在 $A$ 内，差是正权重。故此连续函数单射，从紧 Hausdorff 的 $K_A$ 到实数轴的像是同胚。在每个保留分裂位置 $a_n$，两个相邻像之差为 $w_n$，而两源点之间无其余点；严格保序性保证实数像中的开区间 $\bigl(F(a_n^-),F(a_n^+)\bigr)$ 不含任何像点，正形成长度 $w_n$ 的间隙。

</div>

## 第三十七章

<div data-mb-solution="ch37-ex01-answer" data-mb-for="ch37-ex01">

每个 $1/n$ 都有足够短的小开区间使它成为唯一落在 $F$ 内的点，故在第一步删除。零的任何邻域都含无穷多个 $1/n$，因此保留。于是
$$
F^{(0)}=F,\qquad F^{(1)}=\{0\},\qquad F^{(2)}=\varnothing .
$$
空集的导集仍为空，所以第两个阶段是首次稳定阶段，完美核为空；全部点都属于被删除的可数部分。

</div>

<div data-mb-solution="ch37-ex02-answer" data-mb-for="ch37-ex02">

设 $C$ 为中间三分之一 Cantor 集，即第 $k$ 轮保留下来的有限闭区间之并 $C_k$ 的交。给 $x\in C$ 和任意 $\varepsilon>0$，选 $k$ 使 $3^{-k}<\varepsilon$。第 $k$ 轮有一条长度 $3^{-k}$ 的保留闭区间含 $x$，它的两个端点都永远在以后各轮保留，故属于 $C$。任选其中一个不同于 $x$ 的端点 $y$，则 $0<|x-y|\leq3^{-k}<\varepsilon$，所以 $x$ 非孤立。因 $C$ 闭，每个导集点仍属 $C$，故 $C'=C$。这只使用保留区间的构造，不依赖其分形维数。

</div>

<div data-mb-solution="ch37-ex03-answer" data-mb-for="ch37-ex03">

设 $Y\subseteq X$ 为任意子空间，$D$ 是它的孤立点集，$\mathcal B$ 为 $X$ 的可数基。对每个 $x\in D$，有环境开集 $U$ 满足 $U\cap Y=\{x\}$，所以可取 $B_x\in\mathcal B$ 使 $x\in B_x\subseteq U$，得到 $B_x\cap Y=\{x\}$。对不同孤立点 $x,y$，$B_x$ 不可能等于 $B_y$，否则交 $Y$ 后会同时等于两个不同单点。于是 $x\mapsto B_x$ 单射入可数基，$D$ 至多可数。这里使用相对拓扑的基本邻域定义，完全不要求 $Y$ 为闭集。

</div>

<div data-mb-solution="ch37-ex04-answer" data-mb-for="ch37-ex04">

$F$ 在实轴上闭，因为额外的 $1+1/n$ 只有极限点一，已在闭区间内。每个 $1+1/n$ 在 $F$ 中孤立；闭区间内包括两个端点的每一点都非孤立。因此 $F'=[0,1]$，而闭区间再次取导集仍是自身。故完美核为 $[0,1]$，被删部分恰是 $\{1+1/n:n\geq1\}$，第一阶段就稳定。取非空子空间 $[0,1]$，它没有孤立点，故 $F$ 不是散射空间。

</div>

<div data-mb-solution="ch37-ex05-answer" data-mb-for="ch37-ex05">

对任意有理数 $q$，序列 $q+1/n$ 由不同于 $q$ 的有理数构成并趋 $q$，所以 $\mathbb Q$ 的每一点在自身空间里非孤立。以它为原闭集（环境也为 $\mathbb Q$）时，$\mathbb Q'=\mathbb Q$，从第零阶段便稳定，完美核是自身。然而通常度量下 $\mathbb Q$ 不完备，例如收敛到无理数 $\sqrt2$ 的有理 Cauchy 列在 $\mathbb Q$ 中没有极限；若改环境为完备的 $\mathbb R$，$\mathbb Q$ 又不是闭集。因此都不满足命题 37.1 的假设，且 Cantor 二进制空间不可数，不可能单射入可数的 $\mathbb Q$。

</div>

## 第三十八章

<div data-mb-solution="ch38-ex01-answer" data-mb-for="ch38-ex01">

第一次删除去掉零与所有后继序数，余下非零极限序数正是
$$
K_2'=\{\omega,\omega\cdot2,\omega\cdot3,\ldots,\omega^2\}.
$$
这对应正左 $\omega$ 倍数中指标 $1,2,3,\ldots,\omega$ 的闭段。各有限指标为孤立，仅无穷指标为极限，所以第二导集是 $\{\omega^2\}$。再删一次得到空集。前三次正是上述三步，首次空的高度为三，即定理 38.1 的 $2+1$。

</div>

<div data-mb-solution="ch38-ex02-answer" data-mb-for="ch38-ex02">

$\xi$ 的 Cantor 标准形最后指数为一，故按 (38.5) 它留在第一导集，但不留在第二导集，在第二次删点时消失。$\eta=\omega^3\cdot2$ 的最后指数为三，所以直到第三导集仍留存，才在第四次删点时消失。虽然两点的最高指数均为三，删除排名却分别是一和三。两点都小于 $\omega^4$，确实是题设闭段中的点。

</div>

<div data-mb-solution="ch38-ex03-answer" data-mb-for="ch38-ex03">

每个有限 $n$ 都有 $\ell(\omega^\omega)=\omega\geq n$，故末端点 $\omega^\omega$ 一直留在各有限导集里。对任意 $0<\xi<\omega^\omega$，其 Cantor 标准形的全部指数都为有限序数，因而 $\ell(\xi)$ 也是某个有限序数。取 $n>\ell(\xi)$，该点在第 $n$ 个导集已不存在；零也在第一步消失。所以全部有限导集的交恰为 $\{\omega^\omega\}$，即第 $\omega$ 个导集。随后一个点的导集为空，首次空的高度为 $\omega+1$，在每个有限整数之后，不能用有限阶删除过程代替。

</div>

<div data-mb-solution="ch38-ex04-answer" data-mb-for="ch38-ex04">

第一个点的最后指数为零（有限常数项五），故依据 (38.2) 不是正左 $\omega$ 倍数。第二个点最后指数为一，可以提取左 $\omega$ 得
$$
\omega^2+\omega\cdot3=\omega\,(\omega+3).
$$
所以它的正左 $\omega$ 商为 $\omega+3$。但最后指数一小于二，由同一判据，它不是正左 $\omega^2$ 倍数。这里公共因子必须放在左边；序数乘法并不服从交换律，不能按普通整数的除法任意改换两因子。

</div>

<div data-mb-solution="ch38-ex05-answer" data-mb-for="ch38-ex05">

$\alpha$ 可数时，超限归纳表明 $\omega^\alpha$ 可数：后继阶段是可数个较短序数段的拼接，极限阶段是可数族可数序数的上确界。因此 $[0,\omega^\alpha]$ 的所有顺序区间端点只有可数多个，其拓扑基可数。命题 31.1 给紧 Hausdorff，因此按 Urysohn 度量化定理为紧度量空间。定理 38.1 给它的导集到 $\alpha+1$ 时首次空，此时也首次稳定；若更早稳定就永不能再次删点。这说明它散射，并且高度为 $\alpha+1$。

对于不可数指数，已不能保证端点集合可数；例如 $\alpha=\omega_1$ 时，$\omega^{\omega_1}$ 至少是不可数序数，并且闭段包含第三十一章的 $[0,\omega_1]$ 作为子空间（自然嵌入）。后者在 $\omega_1$ 处不第一可数，若整个空间第二可数，其子空间必第二可数、从而第一可数，矛盾。因此序数闭段的紧性仍在，但不能从上述可数性证明推出可度量化。

</div>

## 第三十九章

<div data-mb-solution="ch39-ex01-answer" data-mb-for="ch39-ex01">

由于 $2^n-1$ 与 $-1$ 模 $2^n$ 同余，在第 $n$ 层的圆坐标是 $e^{2\pi\mathrm i(2^n-1)/2^n}=e^{-2\pi\mathrm i/2^n}$，并且第零坐标为一。相邻坐标满足 $z_{n+1}^2=z_n$，故确是纤维点。这个点等于 $\iota(-1)$，对应 $\mathbb Z_2$ 中通过所有剩余类嵌入的普通整数 $-1$；虽然它用无穷个一数位表示，却仍然是普通整数，而不是新的非整分支标记。

</div>

<div data-mb-solution="ch39-ex02-answer" data-mb-for="ch39-ex02">

每个坐标 $t\mapsto e^{2\pi\mathrm i t/p^n}$ 连续，所以按积拓扑定义 $\iota$ 连续。若 $\iota(s)=\iota(t)$，有 $(s-t)/p^n\in\mathbb Z$ 对每个 $n$ 成立，只有 $s=t$ 可能，故单射。对给定非空有限坐标基本邻域，选其中一点 $z$，记限制的最大指标为 $n$，取任意 $t$ 满足 $e^{2\pi\mathrm i t/p^n}=z_n$；由逐层取幂关系，$\iota(t)$ 所有较早的受限坐标也一致，因此落在该邻域。再取 $t_k=p^k$，对于固定 $n$，只要 $k\geq n$，第 $n$ 坐标就等于一，所以 $\iota(t_k)\to\iota(0)$。可是 $t_k$ 在实轴趋无穷，并不趋零，故 $\iota^{-1}$ 在其像上不连续。

</div>

<div data-mb-solution="ch39-ex03-answer" data-mb-for="ch39-ex03">

若替代升角 $\widetilde\theta=\theta+m$，则同一个 $z$ 在原图的纤维读数为 $f=\iota(-\theta(\pi_0z))z$，在新图为
$$
\widetilde f=\iota(-\widetilde\theta(\pi_0z))z
=\iota(-m)f.
$$
由于 $m$ 是整数，其 $\iota$ 像的第零坐标为一，$\iota(-m)\in F$，故这只是纤维群中的固定平移。按 $\mathbb Z_p$ 剩余类识别，对应将每一层加上 $-m$ 的剩余类。第一圆弧坐标 $\pi_0z$ 完全未变。

</div>

<div data-mb-solution="ch39-ex04-answer" data-mb-for="ch39-ex04">

普通非负整数的二进制数位只有有限多个非零项，所以在 $\mathbb Z_2$ 中其高位最终全零。若普通整数为负数 $-m$（$m>0$），对充分大的 $n$，其模 $2^n$ 的代表是 $2^n-m=(2^n-1)-(m-1)$。因此代表的二进制高位（超过 $m-1$ 的有限位数）全为一，兼容到无限层后数位最终全一。交替零一的数位序列既不最终全零，也不最终全一，不可能来自普通整数。定理 39.2 说明纤维中属于单位分支的点恰是 $\iota(\mathbb Z)$，故该纤维点不在单位分支。

</div>

<div data-mb-solution="ch39-ex05-answer" data-mb-for="ch39-ex05">

在任意局部图 $I\times F$ 中，若一个子集连通，则其第二坐标投影连通。由于 $F$ 全不连通，第二投影必仅为一个点。然而任何非空相对开集都含某个积基集 $J\times U$，其中 $J$ 为圆弧上的非空开集、$U$ 为 $F$ 中非空开集。$F$ 无孤立点，所以 $U$ 有至少两个点，第二投影也多于一点。故局部图没有非空且连通的开子集。每点都有这样的开局部图；如果空间在该点局部连通，则能在此图内找到更小的连通开邻域，矛盾。这否定局部连通，却不否定定理 39.1 已经证明的全局连通。

</div>

## 第四十章

<div data-mb-solution="ch40-ex01-answer" data-mb-for="ch40-ex01">

在 $p=2$ 时，$\pi_3^6$ 的分数为 $6/2^3=3/4$，而 $\pi_2^3$ 的分数为 $3/2^2=3/4$，所以同伦。其实由 $\pi_2=\pi_3^2$，这两个映射完全相同。另一方面 $\pi_0$ 代表 $1/2^0=1$，与 $3/4$ 不等，所以不同伦。不能直接比较层号不同的两个整数绕数，必须先换到同一层或同一分数单位。

</div>

<div data-mb-solution="ch40-ex02-answer" data-mb-for="ch40-ex02">

各 $\pi_j^{d_j}$ 分别代表 $d_j/p^j$，逐点相乘对应度数相加。因此所求分数为
$$
\sum_{j=0}^k \frac{d_j}{p^j}=\frac{\sum_{j=0}^k d_jp^{k-j}}{p^k}.
$$
也可以将每个 $\pi_j$ 改写成 $\pi_k$ 的 $p^{k-j}$ 次幂，直接在第 $k$ 层求普通整数度数。给定例子为 $2-1/3+4/9=19/9$。负的指数对应圆周逆元，所以度数也按负数计入。

</div>

<div data-mb-solution="ch40-ex03-answer" data-mb-for="ch40-ex03">

设 $f,g$ 圆周值且 $\|f-g\|_\infty<1$。对任意点与 $s\in[0,1]$，有 $|f+s(g-f)|\geq1-s|g-f|>0$，所以
$$
H_s=\frac{f+s(g-f)}{|f+s(g-f)|}
$$
给连续圆周值同伦。若只对原同伦的时间两端分别近似，只能断言各端点与各自近似同伦；没有给出一条有限层路径把两个端点近似相连。而普通圆映射之间的度数比较正需这样一条同伦（或另外证明度数相等）。定理 40.1 在整个参数区间一致近似原同伦，把两端包含在同一有限层的圆周值同伦中，才合法使用了度数不变量。

</div>

<div data-mb-solution="ch40-ex04-answer" data-mb-for="ch40-ex04">

设 $\gamma$ 是从点 $a$ 出发且回到 $a$ 的闭路径。它的像在分支 $C=a\,\iota(\mathbb R)$ 内。对标准一维单纯形即区间，命题 40.2 给唯一连续实参数 $t(s)$，使 $\gamma(s)=a\,\iota(t(s))$。因两端都为 $a$ 且 $\iota$ 单射，$t(0)=t(1)=0$。令 $H(s,u)=a\,\iota((1-u)t(s))$，这是保持两端为 $a$ 的连续同伦，从原闭路径收缩成常值路径。因此每个以 $a$ 为基点的闭路径类都平凡，基本群为平凡群。这里不需要实线参数化在整个分支上有连续逆，只需要沿该路径的实升角连续。

</div>

<div data-mb-solution="ch40-ex05-answer" data-mb-for="ch40-ex05">

普通连通分支只衡量空间能否分成不交开集；零阶奇异同调则用奇异一单纯形的边界辨别哪些点能经道路联系。这里道路分支有连续统多个，故由定理 40.2，
$$
H_0^{\rm sing}(\Sigma_p;\mathbb Z)
=\bigoplus_{C\in\mathcal P}\mathbb Z
$$
（直和表达的是每个零链仅含有限多个点），不是只有一份 $\mathbb Z$。另一方面 $\pi_0$ 在 (40.1) 中代表 $1$，给非零的圆周映射同伦类。正次数奇异同调仍为零，因为每个单纯形只能落在一个道路分支，且这些单纯形都能提升到可缩的实线。圆周值函数可同时反映所有分支之间的局部靠近和有限层粘合，不能仅由这种道路内的奇异链关系描述，故两种读数并不矛盾。

</div>

## 第四十一章

<div data-mb-solution="ch41-ex01-answer" data-mb-for="ch41-ex01">

同时在两圆上的点满足 $x^2+y^2=2r_n x$ 及 $x^2+y^2=2r_mx$。相减得到 $2(r_n-r_m)x=0$，由 $n\ne m$ 得 $x=0$，再代任一式得 $y=0$。所以交集仅为 $o$。在第 $n$ 圆上，参数式给距离平方
$$
|c_n(t)|^2=r_n^2[(1-\cos2\pi t)^2+\sin^2 2\pi t]
=4r_n^2\sin^2(\pi t).
$$
最大距离为 $2r_n=2/n$，在 $t=1/2$ 处取得。这份一致的直径上界将控制无穷多个小圆的共同极限。

</div>

<div data-mb-solution="ch41-ex02-answer" data-mb-for="ch41-ex02">

令 $W=C_1\cup\cdots\cup C_k$，定义 $R:E\to W$ 在 $W$ 上为恒等、其余圆上恒为 $o$。非原点附近是单一圆的开弧，所以在那里映射是恒等限制或常值限制，连续。在原点有 $|R(x)|\leq |x|$，故也连续，并确为退缩。对前 $k$ 圆中任一原环，$R$ 保留此环；再将其他保留圆压回基点，就得到原圆的一周，绕数非零，故原环在 $E$ 中不可缩。对第 $k+1$ 圆，$R$ 却把它整个映到一点，所得像的零同伦不能推出原环零同伦。事实上专门用 $\rho_{k+1}$ 才可检测这一圈。

</div>

<div data-mb-solution="ch41-ex03-answer" data-mb-for="ch41-ex03">

在第 $n$ 时间段重标参数为 $s\in[0,1]$，用 $c_n((-1)^n n!\,s)$。因圈数是整数，每段始末都返回 $o$，相邻段在接点处连续。接近时间一时，进入的段号 $n$ 越来越大。给 $\varepsilon>0$，选 $N$ 使所有 $n\geq N$ 有 $2/n<\varepsilon$，则时间进入第 $N$ 段后整个像始终距 $o$ 小于 $\varepsilon$，与圈数的阶乘增长无关，故在一处连续。复合 $\rho_j$ 后，所有其他段恒为 $o$，第 $j$ 段正好走 $(-1)^j j!$ 圈，因而绕数为该整数。

</div>

<div data-mb-solution="ch41-ex04-answer" data-mb-for="ch41-ex04">

记第一、二圆的正向一周为 $u,v$。交换子闭环 $uvu^{-1}v^{-1}$ 在第一圆的绕数是 $1-1=0$，第二圆同样为零，其他圆压缩为常路径也为零。但是退缩到前两圆所成的楔和后，仍然得到两个自由生成元的词 $uvu^{-1}v^{-1}$。有限两圆楔和的基本群为秩二自由群，所写词约化后仍有四个字母，非空，故代表非平凡元素。如果原环可缩，其退缩像也必可缩，矛盾。所以该元素在 $w$ 的核中却不等于单位元；这证明的是基本群绕数映射的非单射。

</div>

<div data-mb-solution="ch41-ex05-answer" data-mb-for="ch41-ex05">

任意含 $o$ 的相对开集 $U$ 都包含某个足够小的 $E\cap B_\varepsilon(o)$。取 $n$ 使 $2/n<\varepsilon$，则完整 $C_n$ 落在 $U$ 内。其一周环仍不能在 $E$ 内缩掉，因为 $\rho_n$ 把它保留为一个度数一的圆环。若存在单连通的普通覆盖空间，取 $o$ 的一份均匀覆盖邻域并在其中选上述小环。将它沿覆盖片同胚逆映射提升，得到覆盖空间的闭环；单连通性使之零同伦，覆盖投影又将此零同伦送到原空间。这样原小环可缩，与退缩检查矛盾，故普通万有覆盖不存在。

</div>

## 第四十二章

<div data-mb-solution="ch42-ex01-answer" data-mb-for="ch42-ex01">

选 $f(o)$ 邻近的一条真开圆弧 $I$。由 $f$ 连续，有 $E$ 中 $o$ 的开邻域被送入 $I$，可再取其中半径 $\varepsilon$ 的相对开球。因 $C_n$ 上所有点到 $o$ 的距离至多 $2/n$，充分大的 $n$ 使整个圆都在该球中，于是 $f(C_n)\subset I$ 对所有这些 $n$ 同时成立。真开圆弧可缩，故每个圆到该弧的映射复合弧到圆的一次包含总是零同伦，其圆周度数也必为零。

</div>

<div data-mb-solution="ch42-ex02-answer" data-mb-for="ch42-ex02">

在第一圆定义 $f(c_1(t))=e^{2\pi\mathrm i(2t)}$，在第二圆定义 $f(c_2(t))=e^{-2\pi\mathrm i(3t)}$，其他圆恒为一。因为整数指数保持参数一周期，定义在每个圆上良好，且所有规定在公共点都取一。对第一、二圆，函数在 $o$ 连续，故可选两份环境小半径确保在这两个圆的该邻域内函数值足够接近一；取其较小半径即可同时控制前两圆。其余圆本来全为一，所以公共点连续。非原点连续性由单圆局部弧得到。各圆的度数正是二、负三与其余零。

</div>

<div data-mb-solution="ch42-ex03-answer" data-mb-for="ch42-ex03">

由 (42.4) 计算得
$$
\operatorname{wind}(f\circ\gamma)=2\cdot 1^2-3\cdot2^2=-10 .
$$
所有 $n\geq3$ 处的 $d_n(f)$ 均为零，因此它们在有限支撑的配对和中没有贡献。更直接说，练习 42.2 的函数就是两个有限退缩读数的乘积；沿闭道路作复合后，两项分别有绕数二和负十二，乘积绕数为和。无需把无穷多段时间上的绕行次数作一个可能发散的级数。

</div>

<div data-mb-solution="ch42-ex04-answer" data-mb-for="ch42-ex04">

令 $h=f/g$。它的每圆度数均零，所以由定理 42.1 给连续实角提升 $\theta$。给定一个 $\theta_0$ 满足 $e^{2\pi\mathrm i\theta_0}=h(o)=f(o)/g(o)$，使提升在 $o$ 处取 $\theta_0$。同伦
$$
H(x,s)=g(x)e^{2\pi\mathrm i(1-s)\theta(x)}
$$
在 $s=0$ 时为 $f$、$s=1$ 时为 $g$。公共点的值沿圆周弧按 $g(o)e^{2\pi\mathrm i(1-s)\theta_0}$ 变化，从 $f(o)$ 逐步到 $g(o)$。普通同伦不要求固定基点值，因此这份变化不影响同伦存在性。

</div>

<div data-mb-solution="ch42-ex05-answer" data-mb-for="ch42-ex05">

绕数映射是从基本群到 Abel 群 $\prod_n\mathbb Z$ 的群同态，因此通过基本群的 Abel 化得到一个仍满的同态。由道路连通空间的一阶 Hurewicz 结论，该 Abel 化等于奇异 $H_1(E;\mathbb Z)$。因整数无限序列的基数为连续统，这给出 $H_1$ 基数至少连续统；它又是基数为连续统的基本群的商，故基数恰为连续统。然而只得到这个满射并未证明其核为零，也未确定核的群结构；不能据此断言同调群与直积同构。相比之下，(42.3) 已完整分类圆周值函数的同伦群：有限支撑的整数直和是可数无限群，与不可数的无限直积本身不同。

</div>

## 第四十三章

<div data-mb-solution="ch43-ex01-answer" data-mb-for="ch43-ex01">

取充分大的正整数 $n$。当 $y=0$ 时可用 $x_n=(2\pi n)^{-1}$，当 $y=1/2$ 时可用 $x_n=(\pi/6+2\pi n)^{-1}$，当 $y=-1$ 时可用 $x_n=(3\pi/2+2\pi n)^{-1}$。对应的正弦分别恒等于零、二分之一、负一。三种第一坐标均为正，最终小于等于一且趋零，所以 $(x_n,y)$ 分别是图像点并趋于 $(0,y)$。

</div>

<div data-mb-solution="ch43-ex02-answer" data-mb-for="ch43-ex02">

记第一坐标为 $a(t)$，在达到某个正坐标的时间之前取它为零的最后时刻 $t_0$（零集闭，故有最后点）。在该时刻之后直到指定正坐标的时间，$a$ 始终为正。不论第一坐标有多少次来回折返，对任意足够近的时刻 $t_0+\delta$ 都仍有 $a(t_0+\delta)>0$。在零和这一值之间，可找到足够小的 $u=(\pi/2+2\pi m)^{-1}$ 和 $v=(3\pi/2+2\pi l)^{-1}$。介值定理保证 $a$ 在 $[t_0,t_0+\delta]$ 中各取到一次。此时第二坐标分别为 $1,-1$，因点仍在图像。取 $\delta\to0$ 便得到两列时刻趋向 $t_0$，高度却分别恒为这两个不同值，违反连续性。证明只利用介值性质，不要求第一坐标任何单调性。

</div>

<div data-mb-solution="ch43-ex03-answer" data-mb-for="ch43-ex03">

$G$ 与 $(0,1]$ 同胚，所以连通；由闭包连通性，$S=\overline G$ 仍连通，恰有一个连通分支。定理 43.1 已证明在 $S$ 中没有道路连接 $G$ 和 $V$，而两者自身均道路连通，所以恰有两个道路分支。整数零阶奇异同调由点的自由 Abel 群对奇异一链的边界取商得到；每条道路的边界识别其两端点，但跨道路分支没有这种识别。因此 $H_0(S;\mathbb Z)\cong\mathbb Z^2$。闭包连通的论证只排除把全空间分成两个非空开部分，并未构造从一点到另一点的路径，因而不强制道路分支的计数为一。

</div>

<div data-mb-solution="ch43-ex04-answer" data-mb-for="ch43-ex04">

例如取 $U=S\cap\{x<1/2,\ |y|<1/2\}$，这是 $(0,0)$ 的相对开邻域。如果有含 $(0,0)$ 的连通邻域 $W\subseteq U$，因 $G$ 稠密，$W$ 含一个第一坐标 $b>0$ 的图像点。因此 $W$ 的第一坐标投影必须包含 $[0,b]$。现在取足够大的 $n$，使 $x_*=(\pi/2+2\pi n)^{-1}<b$，其对应图像高度为一，不属于 $U$，而 $x_*>0$ 的位置没有竖段上的另一个点可补上。这与投影必含 $x_*$ 矛盾。

对 $(0,1)$ 可改用 $y>1/2$ 的高度带（例如同时取 $y<3/2$ 使其明确是开区间），在 $(0,b)$ 内选正弦高度为负一的第一坐标，得到同一个投影矛盾。

</div>

<div data-mb-solution="ch43-ex05-answer" data-mb-for="ch43-ex05">

取 $p_n=((2\pi n)^{-1},0)$，正弦高度恒零，故 $p_n\in G$ 且 $p_n\to(0,0)\in V$。但是定理 43.1 证明任何图像点都不能沿 $S$ 内的道路到达任何竖段点，因此这整列的点均与极限不在同一条道路分支。$G$ 同胚于一个普通实区间，处处局部道路连通；其闭包 $S$ 在新增的每个竖段点均不局部连通，更不局部道路连通。这说明取闭包可保留连通性却失去局部道路连通性，也可以失去道路连通性本身。

</div>

## 第四十四章

<div data-mb-solution="ch44-ex01-answer" data-mb-for="ch44-ex01">

所求同伦为
$$
H((x,y),t)=
\begin{cases}
(x,(1-2t)y),&0\leq t\leq1/2,\\
((2-2t)x,0),&1/2\leq t\leq1 .
\end{cases}
$$
第一段当 $y>0$ 时始终沿同一竖齿向下；若点在底边则不动。第二段完全落在底边，向原点移动。两段都连续，且在 $t=1/2$ 都等于 $(x,0)$，故按闭子集上的粘合引理，它们的合成连续。$t=0$ 得恒等映射，$t=1$ 得常值原点，从而是一份收缩同伦。

</div>

<div data-mb-solution="ch44-ex02-answer" data-mb-for="ch44-ex02">

对 $(0,1/2)$，取相对开矩形限制 $x<\varepsilon$、$1/4<y<3/4$。它与底边不相交，第一坐标只取 $D$ 中的值，所以其中任一连通子集的第一投影必为单点。若一个连通子集还是 $(0,1/2)$ 的邻域，必须含充分大的 $(1/n,1/2)$，投影与只取零矛盾。对 $(0,0)$，取限制 $x<\varepsilon$、$y<\varepsilon$ 的相对开矩形，其中各点可在同一竖齿沿高度连续降为零，再沿底边的区间走到原点，全程在矩形中。这些矩形随 $\varepsilon$ 缩小构成邻域基，且都道路连通。差别在于低高度矩形有底边把各条竖齿接在一起。

</div>

<div data-mb-solution="ch44-ex03-answer" data-mb-for="ch44-ex03">

$C_+\subseteq C$，后者在平面中闭。每个被删去的 $(0,y)$（$y>0$）是 $C_+$ 中 $(1/n,y)$ 的极限，故闭包恰为 $C$。由于它缺少这些极限点，不是平面中的闭集；如果紧，在 Hausdorff 的平面中就应闭，矛盾。收缩同伦的第一步不改变正高度点的第一坐标，故仍停留在 $C_+$；第二步都在底边，所以它仍可缩。正高度点只在孤立的某条竖齿上，有小线段邻域；底边点的小矩形邻域仍道路连通。因此 $C_+$ 局部道路连通。闭包 $C$ 恢复紧性，保留可缩与道路连通，但在新增竖段上失去局部连通和局部道路连通。

</div>

<div data-mb-solution="ch44-ex04-answer" data-mb-for="ch44-ex04">

设 $q:Y\to Z$ 是商映射，$Y$ 局部道路连通。取 $Z$ 的开集 $U$ 与其中任一道路分支 $B$。$q^{-1}(U)$ 在 $Y$ 中开；其任一道路分支 $A$ 也是开集，因为每个点都有落在 $q^{-1}(U)$ 中的道路连通开邻域，该邻域必留在 $A$ 内。若这个 $A$ 遇到 $q^{-1}(B)$，则它的连续像道路连通且在 $U$ 中，与 $B$ 相交，故完全落在 $B$ 中。因此 $q^{-1}(B)$ 是遇到它的这些开道路分支之并，故开。由商定义，$B$ 必开。这对任意开集及其道路分支成立，故 $Z$ 局部道路连通。

</div>

<div data-mb-solution="ch44-ex05-answer" data-mb-for="ch44-ex05">

若有连续满射 $f:[0,1]\to C$，由于源空间紧而目标 Hausdorff，它是闭映射且满，因而是商映射。源空间 $[0,1]$ 局部连通，定理 44.2 迫使目标 $C$ 也局部连通。但定理 44.1 已证明在 $(0,1/2)$ 等处局部连通失败，所以满射不存在。可缩性要求的是一份定义在 $C\times[0,1]$ 上、把每个初始点变形到同一点的同伦，并不要求能从一个区间参数化空间中的全部点。两种输入空间与性质完全不同，因此不存在区间满射与 $C$ 可缩并不矛盾。

</div>

## 第四十五章

<div data-mb-solution="ch45-ex01-answer" data-mb-for="ch45-ex01">

**解 45.1。** 对固定坐标 $n$，$2^{-m}e_m$ 的第 $n$ 坐标从 $m>n$ 起为零，故逐坐标趋于零，在积拓扑中收敛。然而取
$$
U=\prod_{n\geq1}(-2^{-n-1},2^{-n-1}),
$$
每个 $2^{-m}e_m$ 的第 $m$ 坐标等于 $2^{-m}>2^{-m-1}$，故没有一项落在 $U$ 内，盒拓扑收敛不成立。对另一点列 $2^{-m}e_2$，只有第二坐标可能非零且趋于零；其余坐标一直为零。因此对任意盒邻域，仅需等待第二坐标进入指定的开区间。两种拓扑下均收敛到零。

</div>

<div data-mb-solution="ch45-ex02-answer" data-mb-for="ch45-ex02">

**解 45.2。** 取开盒
$$
W=\prod_{n\geq1}(-1/(2n),1/(2n)).
$$
对任意 $m\geq1$，向量 $(3/(4m))e_m$ 的所有坐标绝对值都小于 $1/m$，所以属于 $B_m$，但其第 $m$ 坐标严格大于 $1/(2m)$，不在 $W$。因此这些 $B_m$ 虽然构成一致最大误差控制下的局部基，却不是盒拓扑局部基。命题 45.1 进一步证明任何可数局部基都不存在，而非仅这一具体选择失败。

</div>

<div data-mb-solution="ch45-ex03-answer" data-mb-for="ch45-ex03">

**解 45.3。** 在实数盒空间中，集合 $\{0,1\}^{\mathbb N}$ 的补集内任一点都有一坐标不是零或一。只限制该坐标到 $\mathbb R\setminus\{0,1\}$，所得开盒与原集合不交，故原集合闭。对 $x$ 在原集合中，在各坐标选 $(x_n-1/3,x_n+1/3)$，该盒与原集合交只有 $x$。故子空间离散，同时包含无限多个不同的 $e_n$。

在 $[0,1]$ 的盒积中，仍可取上述各区间与 $[0,1]$ 的交，得到同样的闭性和离散性证明。若此盒积紧，则此闭离散子集也紧。但所有单点组成的开覆盖无有限子覆盖，矛盾。

</div>

<div data-mb-solution="ch45-ex04-answer" data-mb-for="ch45-ex04">

**解 45.4。** 对固定 $n$，当 $m\geq n$ 时，$x_n^{(m)}=2^{-n}=x_n$，因此积拓扑下收敛。若盒拓扑下收敛到某点 $y$，通过每个连续坐标投影得 $y_n=x_n$，从而 $y=x$。然而每一项 $x^{(m)}$ 都在全部 $n>m$ 的无穷多个坐标与 $x$ 不同，违背定理 45.1 的固定有限误差坐标条件。因此它不在盒拓扑中收敛到任何点。也可以直接取盒宽度 $\varepsilon_n=2^{-n-1}$；每项都在至少第 $m+1$ 坐标超出其对应的盒宽度。

</div>

<div data-mb-solution="ch45-ex05-answer" data-mb-for="ch45-ex05">

**解 45.5。** 令 $I=(0,\infty)^{\mathbb N}$，定义 $\varepsilon\preceq\delta$ 当且仅当对每个 $n$ 有 $\delta_n\leq\varepsilon_n$，即指标越晚，盒越窄。任意两个指标有共同上界，其第 $n$ 坐标取两者第 $n$ 坐标的较小值。因此这是有向集。

以 $z^{(\varepsilon)}_n=\varepsilon_n/2$ 定义网。每个坐标均非零，所以每项支集都是 $\mathbb N$。给定零点开盒 $B(0;\eta)$，取起始指标 $\eta$；当 $\eta\preceq\varepsilon$ 时，
$$
0<z_n^{(\varepsilon)}=\varepsilon_n/2
\leq\eta_n/2<\eta_n,\qquad n\geq1.
$$
于是所有足够晚的网项都进入该开盒。由于中心开盒构成局部基，该网收敛到零。这里不能将有向集直接替换成一个递增自然数指标；定理 45.2 已经说明从 $A$ 内出发的点列不可能趋于零。

</div>

## 第四十六章

<div data-mb-solution="ch46-ex01-answer" data-mb-for="ch46-ex01">

**解 46.1。** 各差值绝对值为
$$
|x_n-y_n|=\frac{1}{n(n+1)}.
$$
取 $\varepsilon_n=1/(n^2(n+1))$，得比值 $|x_n-y_n|/\varepsilon_n=n$。令
$$
C=\left\{z:\sup_{n\geq1}n^2(n+1)|z_n-1/n|<\infty\right\}.
$$
它为引理 46.1 的有界相对误差集，故开且闭。$x$ 的上确界为零，故属于 $C$；$y$ 的上确界为无穷，故不属于。

</div>

<div data-mb-solution="ch46-ex02-answer" data-mb-for="ch46-ex02">

**解 46.2。** 令 $h(a,b)=ae_1+be_2$，这是双射到 $L$。任一盒 $\prod_n U_n$ 若有 $n\geq3$ 使 $0\notin U_n$，其原像为空；否则原像为 $U_1\times U_2$，在普通平面中开。因此 $h$ 连续。逆映射是限制在 $L$ 上的第一、二坐标投影组成的映射，而盒拓扑中坐标投影连续，两个坐标的普通积映射也连续。于是双射为同胚。由于普通平面中任两点之间的直线段给出连续道路，普通平面连通，从而 $L$ 连通。

</div>

<div data-mb-solution="ch46-ex03-answer" data-mb-for="ch46-ex03">

**解 46.3。** 对 $y\notin E_x$，无穷多个坐标满足 $y_n\ne x_n$。在每个这些坐标上，以 $y_n$ 为中心选择半径 $|y_n-x_n|/2$ 的开区间；其他坐标取任意含相应 $y_n$ 的非空开区间。所得盒邻域的任一点仍在全部这些无穷坐标与 $x$ 不同，所以它与 $E_x$ 不交。这直接证明补集开、$E_x$ 闭。

对任意 $y\in E_x$，每个开盒 $B(y;\varepsilon)$ 借由在每一坐标选取既落在相应开区间又不等于 $x_n$ 的实数，可以得到在所有坐标都与 $x$ 不同的新点。故不存在包含于 $E_x$ 的非空开邻域，$E_x$ 无内点。

</div>

<div data-mb-solution="ch46-ex04-answer" data-mb-for="ch46-ex04">

**解 46.4。** 当 $t=3$ 时只有第 $3$ 坐标等于 $1$，故 $\gamma(3)=e_3$。当 $t=13/4=3+1/4$ 时第 $3$ 坐标也已减到零，其他坐标仍为零，故 $\gamma(13/4)=0$。当 $t=7/2$ 时距最近的正整数为 $1/2$，所有坐标都为零。$t=15/4=4-1/4$ 时第 $4$ 坐标恰好等于零，其他仍为零，因此这两个时刻的向量也都为零。

任意紧时间区间 $[a,b]$ 内若第 $n$ 坐标有非零值，则 $a-1/4<n<b+1/4$。这个有界区间只包含有限多个正整数，因而所有其余坐标在该时间区间始终为零。若要求对整个时间轴仅用一个固定有限集，则 $\gamma(0)=0$ 而每个正整数时刻 $\gamma(n)=e_n$，故该有限集必须包含每个正整数，矛盾。

</div>

<div data-mb-solution="ch46-ex05-answer" data-mb-for="ch46-ex05">

**解 46.5。** 对每个 $t\in K$，若任何邻域及任何有限集合 $F_t$ 都不能保证 $f_n(s)=f_n(t)$ 在其余坐标上成立，则可用度量球半径 $1/k$ 递归取 $s_k$ 及互异的 $n_k$，满足 $d(s_k,t)<1/k$、$f_{n_k}(s_k)\ne f_{n_k}(t)$。连续性使 $f(s_k)\to f(t)$，但由定理 45.1 不可能有这样的无穷互异差异坐标。因此有含 $t$ 的开邻域 $U_t$ 及有限集 $F_t$，使其余坐标在该邻域与 $f(t)$ 相同。

紧性给出有限子覆盖 $U_{t_1},\ldots,U_{t_r}$，令 $F=\bigcup_{j=1}^{r}F_{t_j}$。对每个 $n\notin F$，$f_n$ 在每个覆盖邻域上常值，故局部常值。连通性使局部常值实函数在全空间常值，因为任意一个被取到的值的原像非空且开，而其补集亦开，不可能同时非空。这证明 $f_n(q)=f_n(p)$。

若没有连通性，到最后一步只能得到这些坐标函数局部常值，不能由此使全部参数共享同一值。取离散两点空间 $K=\{p,q\}$，它紧且可度量，定义 $f(p)=0$、$f(q)=(1,1,\ldots)$。离散域上任意映射连续，但两个像在每个坐标均不同，因此没有所需固定有限集。

</div>

## 第四十七章

<div data-mb-solution="ch47-ex01-answer" data-mb-for="ch47-ex01">

**解 47.1。** 原坐标区间交为 $(0,2)$。第一个基本邻域排除上层 $(0,1)$，但该点的第一坐标本来就不在交中。第二个基本邻域排除 $(1,1)$，因此真正从重叠的双层区间中删去的是 $(1,1)$，交集等于
$$
((0,2)\times\{0,1\})\setminus\{(1,1)\}.
$$
取 $W=(1/4,3/4)$，则 $N(1/2,W)$ 含 $(1/2,0)$，并排除自己的上层中心点，且所有坐标都在 $(0,2)$ 内、第一坐标不等于 $1$，所以包含于此交集。

</div>

<div data-mb-solution="ch47-ex02-answer" data-mb-for="ch47-ex02">

**解 47.2。** 由定理 47.1 知 $D(X)$ 紧 Hausdorff。任意闭集 $C\subseteq D(X)$ 是紧空间的闭子空间，因此紧。$\pi$ 连续，故 $\pi(C)$ 紧；Hausdorff 空间 $X$ 中的紧子集闭，因此 $\pi$ 是闭映射。令 $i(x)=(x,0)$，命题 47.1 说明它为到下层的同胚，而下层到复制空间的包含映射连续，所以 $i:X\to D(X)$ 连续。恒有 $\pi\circ i=\operatorname{id}_X$，即 $i$ 是连续右逆。

</div>

<div data-mb-solution="ch47-ex03-answer" data-mb-for="ch47-ex03">

**解 47.3。** 稠密集必须与每个非空开集相交，故必包含所有开单点 $\{(x,1)\}$ 中的点。因此映射 $x\mapsto(x,1)$ 将 $[0,1]$ 单射进任何稠密集，特别地稠密集不可数。

若 $D([0,1])$ 可度量，因为复制空间紧，给定每个半径 $1/m$，可从所有此半径的开球中取有限子覆盖。每个 $m$ 保留有限个球心，所有这些球心的并可数。任给点 $z$ 和开邻域，选充分小的半径 $1/m$，使覆盖中含 $z$ 的球的球心落在该邻域内，于是所有球心形成稠密集。这与刚才不可数的结论矛盾，故不存在兼容度量。

</div>

<div data-mb-solution="ch47-ex04-answer" data-mb-for="ch47-ex04">

**解 47.4。** 原空间中，每个 $1/n$ 为孤立点，而零为唯一非孤立点。因此按命题 47.2 后的判据，复制空间的第一导集恰为 $\{(0,0)\}$。这个集合为单点，在自己的子空间中孤立，故第二导集为空，之后各层仍空。

对于任意包含 $(0,0)$ 的基本邻域 $N(0,U)$，$U$ 是原空间中零的开邻域，因而包含充分大 $n$ 的 $1/n$。这些第一坐标不为零，所以对应的上下两层点都在该基本邻域内。故两个点列都收敛到 $(0,0)$。它们不收敛到 $(0,1)$，因为该点的开单点不包含任一项；Hausdorff 性也排除了第二个不同极限。

</div>

<div data-mb-solution="ch47-ex05-answer" data-mb-for="ch47-ex05">

**解 47.5。** 每个 $x\in[0,1]$ 的任意相对开邻域都包含一个不等于 $x$ 且在 $(0,1)$ 内的有理数，故 $A'=[0,1]$。由式 (47.3)，
$$
\overline{A_1}=A_1\cup X_0.
$$
所有 $A_1$ 中的点都为开单点，所以属于该闭包的内部。对任一下层点 $(x,0)$，每个基本邻域都包含某个第一坐标不等于 $x$ 的无理数对应的上层点，该点既不在 $A_1$，也不在下层。因此下层无点属于闭包内部。最终
$$
\operatorname{int}(\overline{A_1})=A_1,\qquad
\partial A_1=X_0.
$$
最后一个等式使用的是 $A_1$ 自身就开，故边界等于其闭包减去其内部，恰为整条下层。

</div>

## 第四十八章

<div data-mb-solution="ch48-ex01-answer" data-mb-for="ch48-ex01">

**解 48.1。** $g(x)=x$ 在原区间连续。任给 $\varepsilon>0$，$|b(1/n)|\geq\varepsilon$ 只能在满足 $n\leq1/\varepsilon$ 的正整数中出现，故相应点集有限；其他点的差为零。因此 $b\in c_0(X)$，定理 48.1 保证 $f$ 连续。所求数值为
$$
f(0,0)=0,\qquad f(0,1)=0,\qquad f(1/3,1)=2/3.
$$
下层的取值均在 $[0,1]$ 中；上层若第一坐标等于 $1/n$，取值 $2/n\leq2$，其他点的取值仍在 $[0,1]$ 中。在 $(1,1)$ 处取得最大值 $2$，故 $\|f\|_\infty=2$。

</div>

<div data-mb-solution="ch48-ex02-answer" data-mb-for="ch48-ex02">

**解 48.2。** 修改后的函数在 $(0,0)$ 取值 $0$。若它连续，则某个基本邻域 $N(0,U)$ 的全体点取值绝对值应小于 $1/2$。然而 $U$ 包含充分大的 $n$ 对应的 $1/n$，而对应上层点不等于被排除的 $(0,1)$，故在此邻域内。该点的函数值等于 $1+1/n>1/2$，矛盾。因此函数在 $(0,0)$ 不连续。按照定理 48.1，取阈值 $\varepsilon=1$ 时差值超限集为无穷集合 $\{1/n:n\geq1\}$，故 $b\notin c_0(X)$，同样判定函数不连续。

</div>

<div data-mb-solution="ch48-ex03-answer" data-mb-for="ch48-ex03">

**解 48.3。** 所有下层值均为 $-2$；上层在 $p$ 处为 $-2+3=1$，在 $q$ 处为 $-2-1=-3$，其余为 $-2$。所以
$$
\|f\|_\infty=3,\quad
\|g\|_\infty=2,\quad\|b\|_\infty=3,\quad
\max(\|g\|_\infty,\|b\|_\infty)=3.
$$
此例恰好相等，且满足 $3/2\leq3\leq6$。但是这种相等不是一般恒等式：令 $g\equiv2$，$b$ 仅在 $p$ 处等于 $2$、其余为零，两者的乘积范数为 $2$，而在 $(p,1)$ 处 $f=4$，故 $\|f\|_\infty=4$。因此分解是有界线性同构，不能直接视为采用上述乘积范数的等距同构。

</div>

<div data-mb-solution="ch48-ex04-answer" data-mb-for="ch48-ex04">

**解 48.4。** 首个集合为有限个上层单点的并；这些单点均开且闭，所以是开闭集。最后一个集合是首个集合的补集，同样开闭。

下层 $X_0$ 是上层开集的补集，所以闭。但任意下层基本邻域都含上层点，因为 $[0,1]$ 无孤立点，因此下层不可能包含某个自己的点的一整个开邻域，故不是开集。

无穷集合 $\{(1/n,1):n\geq1\}$ 为开单点的并，所以开。其闭包由式 (47.3) 再加入 $(0,0)$，原集合缺少此点，故不闭。四个结论也与定理 48.2 一致：原空间连通，因此开闭集只能是有限上层点集合，或者它们的补集。

</div>

<div data-mb-solution="ch48-ex05-answer" data-mb-for="ch48-ex05">

**解 48.5。** 原空间由两个不交的开闭区间构成，每个区间自身连通。故原空间的连通分支恰为 $[0,1]$ 和 $[2,3]$。由命题 48.2，复制空间的连通分支恰为这两个区间的下层复制，外加所有上层单点各自的分支。

原空间的开闭集只能为 $\varnothing,[0,1],[2,3],X$ 四种：一个开闭集若遇到某个连通区间，则必须包含整个该区间。因此复制空间的开闭集恰为 $(A\times\{0,1\})\triangle(F\times\{1\})$，其中 $A$ 是上述四种开闭集之一，而 $F\subseteq X$ 任取有限集。每个上层点孤立，故局部道路连通。原空间两个区间内部乃至端点均无孤立点，所以每个下层基本邻域都包含上层点，且被对应的开闭单点分成非空两部分，不能连通更不能道路连通。因此局部道路连通点恰为全部上层点。

</div>

## 第四十九章

<div data-mb-solution="ch49-ex01-answer" data-mb-for="ch49-ex01">

**解 49.1。** 两个中心边界位置的差的平方为 $4$。第二个半径为 $2$ 时，
$$
4rs=4\cdot\frac13\cdot2=\frac83<4.
$$
故不交。改为 $3$ 时，$4rs=4$，恰好外切，仍然不交。改为 $4$ 时，$4rs=16/3>4$，故相交。等号时两圆心距离恰等于两半径之和，闭圆盘在两圆心连线上有一个共同切点；该点距离每个圆心恰等于对应半径，而开圆盘要求严格小于半径，所以共同切点不属于任何一个开圆盘。两个相切邻域另外加入的边界点不同，也不导致相交。

</div>

<div data-mb-solution="ch49-ex02-answer" data-mb-for="ch49-ex02">

**解 49.2。** 在上半平面内部，公式为 $h(x,y)=\min(1,(x^2+y^2)/(4y))$。代入得
$$
h(0,1)=1/4,\quad h(1,1)=1/2,\quad
h(0,4)=1,\quad h(1,0)=1.
$$
最后一项使用另一边界点的定义。要使 $N(1,s)$ 与 $N(0,2)$ 不交，只需满足 $1\geq4\cdot2s=8s$。可取 $s=1/8$，二圆盘外切而不交；此邻域中的所有点都在 $N(0,2)$ 之外，因此函数值恒为 $1$。

</div>

<div data-mb-solution="ch49-ex03-answer" data-mb-for="ch49-ex03">

**解 49.3。** 对每个 $r>0$，因为 $y_n>0$，点 $(x_n,y_n)$ 属于 $N(a,r)$ 恰当且仅当
$$
(x_n-a)^2+y_n^2<2ry_n
\quad\Longleftrightarrow\quad
\frac{(x_n-a)^2+y_n^2}{2y_n}<r.
$$
这些 $N(a,r)$ 构成该点的局部基，所以点列收敛恰当且仅当该非负比值趋于零。例取 $x_n=a+1/n,y_n=1/n^2$，则在欧氏拓扑趋于 $(a,0)$，但比值为
$$
\frac{1/n^2+1/n^4}{2/n^2}=\frac12+\frac{1}{2n^2}\longrightarrow\frac12.
$$
因此它不趋于 Moore 平面的边界点 $(a,0)$。

</div>

<div data-mb-solution="ch49-ex04-answer" data-mb-for="ch49-ex04">

**解 49.4。** 取 $D=\mathbb Q\times(\mathbb Q\cap(0,\infty))$，它可数。每个 Moore 拓扑中的非空开集必含非空欧氏开圆盘，因为其任一点的一个基邻域或者就是圆盘，或者包含一个相切圆盘。这样的圆盘含有双有理坐标点，所以 $D$ 稠密。

边界 $L$ 的诱导拓扑离散，且它包含不可数个点。若整空间第二可数，则 $L$ 继承第二可数性；但离散空间任一基必须为每个单点开集包含该单点，故无法只用可数基。又 $L$ 是整个平面的闭子空间。如果平面 Lindelöf，$L$ 也 Lindelöf；所有单点构成的开覆盖却无法用可数多个覆盖所有边界点，矛盾。这明确给出可分不能推出 Lindelöf 性的例子。

</div>

<div data-mb-solution="ch49-ex05-answer" data-mb-for="ch49-ex05">

**解 49.5。** 令 $\gamma(t)=(t/2,t/2)$。对于 $0<t\leq1$，有
$$
(t/2)^2+(t/2)^2=t^2/2<t=2\cdot1\cdot(t/2),
$$
所以 $\gamma(t)\in D(0,1)$；$\gamma(0)=(0,0)$ 属于所给邻域。内点处该参数化欧氏连续，也在 Moore 拓扑下连续。对任意 $s>0$，上式换成 $t^2/2<st$，即 $t<2s$，就有 $\gamma(t)\in D(0,s)$。故只需 $0\leq t<\min(1,2s)$ 便保证进入 $N(0,s)$。由于这些切圆邻域构成起点的基本邻域，$\gamma$ 在起点也连续。

</div>

## 第五十章

<div data-mb-solution="ch50-ex01-answer" data-mb-for="ch50-ex01">

**解 50.1。** 有理数 $q$ 的局部基仍由普通开区间组成，所以对每个普通开区间含 $q$，点列最终进入该区间，正是两种拓扑中共同的收敛条件。若目标点是无理数 $p$，其单点本身就是开邻域，因此收敛必迫使点列最终恒为 $p$。反过来任何最终恒为该点的点列均收敛到它。因此结论成立。特别是实数点列趋近无理极限但始终不等于该点，不能在 Michael 拓扑中具有此极限。

</div>

<div data-mb-solution="ch50-ex02-answer" data-mb-for="ch50-ex02">

**解 50.2。** 按加细的定义，$\mathcal W$ 的每个成员 $W$ 包含于某个 $I_q$，因此包含于原覆盖成员 $C_q$。每个剩余单点的点也必被原覆盖的某个成员覆盖，故新的单点集合包含于此成员。

若 $x$ 有理，则 $x\in G$；原度量拓扑中的局部有限性给出一个 $G$ 中的开邻域只遇到有限个 $W$，且它不遇到剩余点。因为 $G$ 普通开，这个邻域也在 $M$ 开。若 $x\in G$ 为无理数，同样的邻域仍然有效（也可以在必要时进一步使用其单点）。若 $x\notin G$，它必是无理数，故 $\{x\}$ 是开邻域；它只遇到新覆盖中的其同名单点，不与任何 $W\subseteq G$ 相交。这样新覆盖处处局部有限。

</div>

<div data-mb-solution="ch50-ex03-answer" data-mb-for="ch50-ex03">

**解 50.3。** 给定闭集 $F$ 和 $x\notin F$。若 $x$ 无理，单点 $\{x\}$ 是开集；因 $M$ 为 Hausdorff，它还为闭集。令 $h(x)=0$、$h(z)=1$ 对 $z\ne x$，两种取值的原像都开，因此该函数连续，且对 $F$ 上各点取值为 $1$。

若 $x$ 有理，$M\setminus F$ 是含 $x$ 的开集，因此存在 $r>0$ 使 $(x-r,x+r)\subseteq M\setminus F$。令
$$
h(z)=\min(1,|z-x|/r).
$$
此函数在通常实数轴上连续，所以在更强的 $M$ 拓扑中也连续。它在 $x$ 处为零，而 $F$ 的点不在该普通区间内，故在 $F$ 上恒为 $1$。两种情形均得到所需的点与闭集连续分离函数。

</div>

<div data-mb-solution="ch50-ex04-answer" data-mb-for="ch50-ex04">

**解 50.4。** $K=K_0+t$ 是通常实数轴中的紧 Cantor 集的平移，故在普通子空间拓扑中紧。在 $M$ 中，$K$ 全部由无理数构成，并具有离散子空间拓扑。它不可数，开覆盖 $\{\{k\}:k\in K\}$ 没有可数子覆盖，更没有有限子覆盖，所以既不 Lindelöf 也不紧。若从普通拓扑的 $K$ 到 $M$ 拓扑的 $K$ 的集合恒等映射为连续，则后一空间是前一紧空间的连续像，必紧，矛盾。因此该限制映射不连续。

</div>

<div data-mb-solution="ch50-ex05-answer" data-mb-for="ch50-ex05">

**解 50.5。** 在 $M\times P_{\rm dis}$ 中，每一层 $M\times\{p\}$ 都开且闭，同胚于正规空间 $M$。任意两个不交闭集分别在每一层中的交仍是不交闭集，可在每个同胚层内选不交的开邻域。把分别属于两个闭集的开邻域按所有层取并，得到整空间中的开、不交的邻域，因为不同层本身不交。所以这个拓扑直和正规。

对题设具体闭集，$A=\{(p,p):p\in P\}$ 中的每个点都是开单点（两坐标此时都孤立），故 $A$ 开。它还闭：对每一层 $M\times\{p\}$，其补集部分为 $(M\setminus\{p\})\times\{p\}$，开，因为 $M$ 是 $T_1$ 空间；所有层的补集部分之并仍开。于是取开邻域 $U=A$ 与 $V=(M\times P_{\rm dis})\setminus A$ 即可，且 $B=\mathbb Q\times P_{\rm dis}\subseteq V$。这说明积非正规的结论确实要求第二因子采用普通无理数子空间拓扑，而不是离散拓扑。

</div>

## 第五十一章

<div data-mb-solution="ch51-ex01-answer" data-mb-for="ch51-ex01">

**解 51.1。** 对每个 $n$，$N_{C_n}$ 等于 $\{p\}\cup(D\setminus C_n)$。一个属于 $D$ 的点在每个 $N_{C_n}$ 中，当且仅当它不属于任何 $C_n$，所以
$$
\bigcap_{n\geq1}N_{C_n}
=\{p\}\cup\left(D\setminus\bigcup_{n\geq1}C_n\right)
=N_{\bigcup_n C_n}.
$$
可数个可数集合的并至多可数，所以右侧确为基本邻域。然而 $\bigcap_{d\in D}N_{\{d\}}=\{p\}$，因为每个 $d$ 在其对应的邻域中被排除。任何含 $p$ 的开集都必须包含某个 $N_C$，而由于 $D$ 不可数，此邻域还含有 $D$ 中的点。因此 $\{p\}$ 不开。可数交与不可数交的区别由此显现。

</div>

<div data-mb-solution="ch51-ex02-answer" data-mb-for="ch51-ex02">

**解 51.2。** 对 $d\in D\setminus A$，单点为开邻域，与 $A$ 不交，所以这样的点不在 $\overline A$。所有 $A$ 中的点当然属于闭包，因此仅需判断 $p$ 是否在闭包。如果 $A$ 至多可数，则 $N_A$ 为 $p$ 的开邻域且与 $A$ 不交，故 $p\notin\overline A$，于是 $\overline A=A$。若 $A$ 不可数，对任意可数 $C$，$A\setminus C$ 非空，因而 $N_C$ 与 $A$ 相交。由于这些邻域构成 $p$ 的局部基，$p\in\overline A$，最终 $\overline A=A\cup\{p\}$。

</div>

<div data-mb-solution="ch51-ex03-answer" data-mb-for="ch51-ex03">

**解 51.3。** 开覆盖由一个 $N_C$ 及所有 $\{d_n\}$ 组成。只有 $N_C$ 包含 $p$，因此不能省略它。每个 $d_n$ 被 $N_C$ 排除，又不属于其他单点 $\{d_m\}$（$m\ne n$），所以对应的单点覆盖也不能省略。故任何子覆盖仍需全部这些成员，特别地没有有限子覆盖。

对任意开覆盖，选一个成员 $U$ 包含 $p$，再取基本邻域 $N_C\subseteq U$。为每个 $d\in C$ 选一个原覆盖中含它的成员，其单点 $\{d\}$ 位于这个成员内。于是 $N_C$ 和全部 $\{d\}$（$d\in C$）构成原覆盖的开加细，覆盖全空间，且两两不交。每个点所属的加细成员本身为一个仅遇到该成员的开邻域，因此这一开加细局部有限。

</div>

<div data-mb-solution="ch51-ex04-answer" data-mb-for="ch51-ex04">

**解 51.4。** 至多可数子集按包含关系构成有向集，因为任意两个都有共同上界，即它们的并。每个这样的 $C$ 不能等于不可数的 $D$，所以能选择 $x_C\in D\setminus C$。给定 $p$ 的任意基本邻域 $N_{C_0}$，当 $C\supseteq C_0$ 时，$x_C\notin C$ 蕴含 $x_C\notin C_0$，即 $x_C\in N_{C_0}$。因此网最终进入每个基本邻域，也就趋于 $p$。

任何点列 $(x_n)$ 来自 $D$ 时，其值域 $C=\{x_n:n\geq1\}$ 至多可数。取 $p$ 的开邻域 $N_C$，它不包含任何一项，因此点列不能收敛到 $p$。

</div>

<div data-mb-solution="ch51-ex05-answer" data-mb-for="ch51-ex05">

**解 51.5。** $f$ 与 $f(p)=0$ 不同的点只有可数个 $d_n$，因此由式 (51.3) 判据它连续。直接看也一样：在 $p$ 的基本邻域 $N_{\{d_n:n\geq1\}}$ 上函数恒为零，其他点孤立。因 $f(d_n)=n$，函数值无上界。

对 $g$，差异点集为整个不可数的 $D$，不满足该判据。也可以直接取实数开区间 $(-1/2,1/2)$，其原像恰为 $\{p\}$，而此集合不在 Fortissimo 拓扑中开。因此 $g$ 不连续。

</div>

## 第五十二章

<div data-mb-solution="ch52-ex01-answer" data-mb-for="ch52-ex01">

**解 52.1。** 若 $z$ 属于两个柱集，则对每个 $i\in J\cap L$ 都有 $x_i=z_i=y_i$，故两个给定坐标条件在重叠指标上相容。在 $J\cup L$ 的每个坐标上，$z$ 都记录该坐标所需的值。如果 $w$ 同时属于原两个柱集，则它在 $J$ 上取到 $x$ 的值也就是 $z$ 的值，在 $L$ 上取到 $y$ 的值也就是 $z$ 的值，所以属于 $C(z,J\cup L)$。反过来属于这个柱集的任何点，在 $J,L$ 上分别满足原来的要求，故在两个柱集的交中。由双向包含得
$$
C(x,J)\cap C(y,L)=C(z,J\cup L).
$$

</div>

<div data-mb-solution="ch52-ex02-answer" data-mb-for="ch52-ex02">

**解 52.2。** 当 $I=\mathbb N$ 时，固定整个指标集仍符合可数限制，故 $C(x,\mathbb N)=\{x\}$ 开，空间离散。通常积拓扑中对于任意有限 $F$，当 $n$ 大于 $F$ 中所有下标时，$e_n$ 在 $F$ 上全取零。因此它最终进入零点的每个有限柱邻域，故收敛到零向量。新拓扑离散，任意收敛点列都最终恒等于极限。但 $e_n$ 两两不同，没有最终恒定的一段，所以在新拓扑中不收敛到任何点。

</div>

<div data-mb-solution="ch52-ex03-answer" data-mb-for="ch52-ex03">

**解 52.3。** 假设点 $x$ 有可数局部基 $U_1,U_2,\ldots$。对每个 $U_n$ 取含 $x$ 的柱集 $C(x,J_n)\subseteq U_n$，其中 $J_n$ 至多可数。令 $J=\bigcup_nJ_n$，仍可数；由于 $I$ 不可数，存在 $i_*\in I\setminus J$。定义 $y$ 在 $i_*$ 上取 $1-x_{i_*}$，其他坐标完全等于 $x$。则 $y$ 属于每个 $C(x,J_n)$，从而属于每个 $U_n$；但 $y\notin C(x,\{i_*\})$，这是包含 $x$ 的开邻域。于是每个 $U_n$ 都不能包含于此邻域，和局部基条件矛盾。因此无可数局部基。

</div>

<div data-mb-solution="ch52-ex04-answer" data-mb-for="ch52-ex04">

**解 52.4。** 任给 $a\in\{0,1\}^J$，令 $x$ 在 $J$ 上取值 $a$，在 $I\setminus J$ 上统一取零，便有 $r_J(x)=a$。故限制映射满。因目标空间离散，要验证连续性只需检查所有单点原像。该原像为
$$
r_J^{-1}(\{a\})=\{x:x|_J=a\},
$$
是固定可数坐标的开柱集。任意开集为单点并，其原像仍开，故映射连续。目标底集为不可数二值序列集，离散拓扑下的所有单点组成开覆盖，没有可数子覆盖。若定义域 $Z_\delta$ 为 Lindelöf，则连续满像也 Lindelöf，与此矛盾。因此定义域不是 Lindelöf 空间。

</div>

<div data-mb-solution="ch52-ex05-answer" data-mb-for="ch52-ex05">

**解 52.5。** 记 $a_0$ 为全零二值序列。由 $x$ 全零可知 $f(x)=x_{k_{a_0}}=0$。新拓扑下的柱集 $C(x,J\cup\{k_{a_0}\})$ 固定了可数个坐标。在该柱集内任一点 $y$ 都有 $y|_J=a_0$ 和 $y_{k_{a_0}}=0$，故 $f(y)=0$，函数在 $x$ 的此邻域中恒定。

在通常拓扑中，任意基本邻域只固定有限坐标 $F$ 为零。所有满足 $a|_{F\cap J}=0$ 的二值序列仍有不可数多个，而 $F$ 中对应的 $k_a$ 指标只能有限多个，故可取满足这些限制且 $k_a\notin F$ 的序列 $a$。令 $y$ 在 $J$ 上取 $a$，令其第 $k_a$ 坐标为 $1$，其余 $K$ 坐标为零。则 $y$ 在所有 $F$ 坐标仍为零，故在原有限柱邻域内；但是 $f(y)=y_{k_a}=1$。因此普通拓扑下没有 $x$ 的任何邻域包含于 $f^{-1}((-1/2,1/2))$，$f$ 在该点不连续。

</div>

## 第五十三章

<div data-mb-solution="ch53-ex01-answer" data-mb-for="ch53-ex01">

**解 53.1。** 网格点 $(n,m)$ 同时在两个邻域中，当且仅当 $n$ 同时不属于 $F$ 和 $G$、且 $m$ 同时不小于 $a(n)$ 和 $b(n)$。所以
$$
N(F,a)\cap N(G,b)=N(F\cup G,\max(a,b)),
$$
其中 $(\max(a,b))(n)=\max(a(n),b(n))$。两集合也都包含 $p$，故上述公式在所有点上成立。基本邻域的补集只含网格点，每个网格点都是开单点，任何这类单点的并都开，所以基本邻域为闭集。

</div>

<div data-mb-solution="ch53-ex02-answer" data-mb-for="ch53-ex02">

**解 53.2。** 对 $A$，第 $n$ 行只包括正整数 $m\leq n$，故每行有限，无无穷行。因此 $p\notin\overline A$。对 $B$，每条偶数行包含所有正整数列，故有无穷多条无穷行，因此 $p\in\overline B$。对 $C$，第 $1$ 行包含所有列，其余每行只包含该行的对角点，故只有一条无穷行，因此 $p\notin\overline C$。三项均直接应用定理 53.2；其他网格点全部孤立，所以 $A,C$ 闭，而 $\overline B=B\cup\{p\}$。

</div>

<div data-mb-solution="ch53-ex03-answer" data-mb-for="ch53-ex03">

**解 53.3。** 取 $F=\varnothing$，每行规定阈值 $a(n)=n^2+1$，则
$$
N(F,a)=\{p\}\cup\{(n,m):m\geq n^2+1\}.
$$
因为每个点列值 $(k,k^2)$ 的列数小于本行阈值，所以全部被排除。点列不能收敛到 $p$。对 $(1,k)$，直接选择 $F=\{1\}$，其余行阈值任取为 $1$。所得基本邻域不含第一行任何点，因而它也不收敛到 $p$。

</div>

<div data-mb-solution="ch53-ex04-answer" data-mb-for="ch53-ex04">

**解 53.4。** 第一行 $R=\{(1,m):m\geq1\}$ 只有一条无穷行，故由定理 53.2 其闭包不含 $p$，它是闭集。网格点孤立，故它诱导拓扑离散。开覆盖 $\{\{(1,m)\}:m\geq1\}$ 为可数覆盖，无有限子覆盖，因此 $R$ 不可数紧。若 $X$ 可数紧，则闭子集 $R$ 可数紧：对闭子集的任何相对可数开覆盖提升为原空间的开覆盖，再加入其开补集，即从原空间的可数紧性取得有限子覆盖。这与 $R$ 的结论矛盾。所以 $X$ 不可数紧。

Lindelöf 性只要求任意开覆盖存在可数子覆盖，而可数紧性要求每个可数开覆盖存在有限子覆盖。第一行的单点覆盖自身已经可数，符合 Lindelöf 条件，只是不可能有限化；因此两条结论相容。

</div>

<div data-mb-solution="ch53-ex05-answer" data-mb-for="ch53-ex05">

**解 53.5。** 固定 $\varepsilon>0$，若 $n>2/\varepsilon$，则 $1/n<\varepsilon/2$；进一步若 $m>2/\varepsilon$，同样 $1/m<\varepsilon/2$，故
$$
f(n,m)=1/n+1/m<\varepsilon.
$$
因此在所有 $n>2/\varepsilon$ 的行中，超限点只能来自有限个 $m$。于是至多有限多条行可含无穷超限点，命题 53.2 保证 $f$ 连续。

对 $g$ 取 $\varepsilon=1/2$。若 $m\geq n$，则 $2m\geq m+n$，即
$$
g(n,m)=\frac{m}{m+n}\geq1/2.
$$
每一行中都有无穷多个这样的 $m$，所以 $F_{1/2}=\mathbb N$ 为无穷，违反连续性判据。因此 $g$ 在 $p$ 不连续。

</div>

## 第五十四章

<div data-mb-solution="ch54-ex01-answer" data-mb-for="ch54-ex01">

**解 54.1。** 集合 $A=\{(1,m):m\geq1\}$ 只有一条无穷行。在 Arens–Fort 空间中，由定理 53.2，闭包不含 $p$，故 $\overline A=A$。在序列扇中，由定理 54.1，闭包含 $p$，故 $\overline A=A\cup\{p\}$。

任一序列扇基本邻域 $U_a$ 等于 Arens–Fort 的基本邻域 $N(\varnothing,a)$，因此从 Arens–Fort 空间到序列扇的集合恒等映射连续：任何序列扇开集都是 Arens–Fort 开集。反方向不连续，因为 $N(\{1\},a)$ 在 Arens–Fort 中开却不是序列扇中的开集：它包含 $p$，而不保有第一行任何尾部，故不可能包含 $p$ 的序列扇基本邻域。

</div>

<div data-mb-solution="ch54-ex02-answer" data-mb-for="ch54-ex02">

**解 54.2。** 点列 $(1,k)$ 始终在同一行，列数趋于无穷，故由命题 54.2 收敛到 $p$。点列 $(k,k^2)$ 每项换一条新行，虽然列数趋于无穷，但是不能最终只涉及固定有限条行，所以不收敛；具体可取 $a(n)=n^2+1$，从而 $U_a$ 排除每一项。对 $(1+(k\bmod2),k)$，其行号只在 $1,2$ 间变化，列数 $k$ 越来越大，所以仍收敛到 $p$。例如对任意 $U_a$，取 $k\geq\max(a(1),a(2))$ 后，全部项都在邻域内。

</div>

<div data-mb-solution="ch54-ex03-answer" data-mb-for="ch54-ex03">

**解 54.3。** 每个 $R_i$ 为一个收敛序列及其极限所组成的紧空间；因为开覆盖中任取包含极限点的一个成员，就已经覆盖该行全部充分大的列数，只需另覆盖有限个剩余点。因此 $R_1,R_2$ 紧，其有限并紧。

记 $K=\{p\}\cup\{(n,1):n\geq1\}$。补集只由孤立网格点构成，因此开，$K$ 闭。不过它在 $K$ 的子空间中包含一个无穷闭离散集 $B=\{(n,1):n\geq1\}$：每行恰有一个点，由式 (54.2) 知 $p\notin\overline B$，所以 $B$ 在整个序列扇中闭。若 $K$ 紧则 $B$ 紧，矛盾。也可以直接给 $K$ 的开覆盖：取 $U_a\cap K=\{p\}$，其中 $a(n)=2$，再把其余所有单点加进去，得无有限子覆盖的开覆盖。

</div>

<div data-mb-solution="ch54-ex04-answer" data-mb-for="ch54-ex04">

**解 54.4。** 按照 $A$ 的定义，先选择 $m=a(1)=3$，再选择 $n=b(3)=7$。于是 $((1,3),(3,7))$ 属于 $A$，第一坐标的列数达到 $a(1)$，第二坐标的列数达到 $b(3)$，所以位于指定积邻域内。对于任意来自 $A$ 的点列，可写为 $((1,m_k),(m_k,n_k))$。若第一坐标趋于 $p$，根据命题 54.2 有 $m_k\to\infty$。若第二坐标也趋于 $p$，则同一命题要求作为行号的 $m_k$ 最终来自固定有限集合。有限集合有界，故此要求与 $m_k\to\infty$ 矛盾。

</div>

<div data-mb-solution="ch54-ex05-answer" data-mb-for="ch54-ex05">

**解 54.5。** 令 $B=\{((1,m),p):m\geq1\}$。固定 $m$ 让 $n\to\infty$，说明 $B\subseteq\operatorname{seqcl}(A)$。反过来考虑任意来自 $A$ 的收敛点列 $((1,m_k),(m_k,n_k))$。

若第一坐标的极限为孤立点，第一坐标最终恒等于该点，故其必为 $(1,m)$ 且 $m_k$ 最终等于 $m$。此时第二坐标若收敛到孤立点，最终只能等于某个 $(m,n)$，极限在 $A$ 中；若收敛到 $p$，极限在 $B$ 中。若第一坐标趋于 $p$，则 $m_k\to\infty$，第二坐标不可能趋于某孤立点，因为孤立点收敛需要最终恒定的行号；也不能趋于 $p$，因为命题 54.2 要求最终有限的行号集合。这排除了所有其他可能的极限。故 $\operatorname{seqcl}(A)=A\cup B$。

因为 $B$ 的第二坐标恒为 $p$、第一坐标都在第 $1$ 行，$\operatorname{seqcl}(B)=B\cup\{(p,p)\}$。对两个任意集合，来自其有限并的收敛点列必有无穷多项来自至少一个集合，取相应子列可知其极限属于该集合的序列闭包。因此
$$
\operatorname{seqcl}(A\cup B)
=\operatorname{seqcl}(A)\cup\operatorname{seqcl}(B)
=A\cup B\cup\{(p,p)\}.
$$
二次序列闭包恰好多出所求目标点，没有其他新增点。

</div>

## 第五十五章

<div data-mb-solution="ch55-ex01-answer" data-mb-for="ch55-ex01">

**解 55.1。** 定义 $y_i=x_i$ 对 $i\in F$ 成立，其余全部取零。此时
$$
\operatorname{supp}(y)=\{i\in\{0,1,\sqrt2\}:x_i=1\}
$$
含至多三个指标，所以是有限支集点，而且显然 $y\in C(x,F)$。对任意有限 $F\subseteq I$，同样让 $y$ 在 $F$ 上取 $x$ 的相应坐标、其他全零，便得到支集包含于 $F$ 的点，仍在指定柱集内。因此有限支集点遇到全体有限柱邻域，证明它在整个普通二值积中稠密。

</div>

<div data-mb-solution="ch55-ex02-answer" data-mb-for="ch55-ex02">

**解 55.2。** 令 $J=\bigcup_{n\geq1}\operatorname{supp}(x^{(n)})$，这是可数个有限集的并，至多可数。由 $I$ 不可数，取 $i_*\in I\setminus J$。于是每一项的第 $i_*$ 坐标都为零。记全一点为 $u$，取普通柱邻域
$$
U=C(u,\{i_*\})=\{z:z_{i_*}=1\}.
$$
它包含 $u$，却与整个点列值集合不交，因此 $u$ 不在该值集合的闭包中。尤其，这个点列不可能收敛到 $u$。

</div>

<div data-mb-solution="ch55-ex03-answer" data-mb-for="ch55-ex03">

**解 55.3。** 级数为非负项且被 $\sum_{n\geq1}2^{-n}=1$ 控制，因此收敛。对称性和三角不等式逐项成立；若 $x\ne y$，至少一项 $2^{-n}|x_n-y_n|$ 非零，所以距离正，得一个度量。

给定含 $x$ 的有限柱邻域 $C(x,F)$，若 $F$ 非空，取 $r=\min_{n\in F}2^{-n}>0$，则 $d(x,y)<r$ 蕴含 $y_n=x_n$ 对每个 $n\in F$ 成立，因为否则对应的单项贡献至少为 $r$。所以度量球包含于柱邻域；若 $F$ 为空则邻域是整个空间，任取正半径即可。反过来给定 $x$ 的度量球 $B_d(x,\varepsilon)$，取 $N$ 使 $2^{-N}<\varepsilon$。若 $y$ 在前 $N$ 个坐标与 $x$ 相同，则
$$
d(x,y)\leq\sum_{n>N}2^{-n}=2^{-N}<\varepsilon.
$$
因此有限柱邻域包含于度量球。二种拓扑相同。度量空间第一可数，命题 55.1 说明其可数紧度。

</div>

<div data-mb-solution="ch55-ex04-answer" data-mb-for="ch55-ex04">

**解 55.4。** 定义 $h_x(z)_i$ 为 $z_i+x_i$ 的模二余数，该映射的逆为自身，且将有限柱集 $C(z,F)$ 映成 $C(h_x(z),F)$，因此为同胚。因为 $x_i=1-v_i$，全一点 $u$ 的像满足 $h_x(u)_i=v_i$，即 $h_x(u)=v$。取 $A_v=h_x(A)$，其中 $A$ 为有限支集集合。由同胚保持闭包，$u\in\overline A$ 蕴含 $v\in\overline{A_v}$。

若 $B\subseteq A_v$ 且 $|B|<|I|$，令 $D=h_x^{-1}(B)\subseteq A$。双射保证 $|D|=|B|<|I|$，由定理 55.1 的下界证明知 $u\notin\overline D$。再次应用同胚保持闭包可得 $v\notin\overline B$。故每个目标点都具有相同的闭包见证下界。

</div>

<div data-mb-solution="ch55-ex05-answer" data-mb-for="ch55-ex05">

**解 55.5。** 记 $S$ 为所有可数支集向量的集合。若 $x^{(n)}\in S$ 在普通积拓扑趋于 $x$，令 $J=\bigcup_{n\geq1}\operatorname{supp}(x^{(n)})$。该集合为可数个可数集合的并，因此至多可数。在每个 $i\notin J$ 的坐标上，所有 $x_i^{(n)}$ 都为零；逐坐标收敛使 $x_i=0$，故 $\operatorname{supp}(x)\subseteq J$，所以 $x\in S$。这证明序列闭性。

$S$ 包含稠密的有限支集集合 $A$，所以自身稠密；但由于 $I$ 不可数，全一点 $u$ 的支集为不可数的 $I$，故 $u\notin S$。因此 $S$ 序列闭却非闭，直接违反序列空间的定义。故通常二值积在不可数指标下不是序列空间。

</div>

## 第五十六章

<div data-mb-solution="ch56-ex01-answer" data-mb-for="ch56-ex01">

**解 56.1。** 定义 $y_i=x_i$ 对 $i=0,1,2$ 成立，其余实数指标处统一取零。这样支集包含于 $\{0,1,2\}$，故为有限支集点。在所指定坐标上有 $|y_i-x_i|=0<1/10$，满足要求。

对整个原积任意非空基础开集，只在某个有限 $F\subseteq\mathbb R$ 上限制坐标。如果 $z$ 为其中任意一点，按同样方法在 $F$ 上复制 $z$，其余置零，则新点仍满足全部有限坐标条件，且支集有限。因基础开集均遇到有限支集点，有限支集点在原积稠密，在 $\Sigma$ 子空间中也稠密。

</div>

<div data-mb-solution="ch56-ex02-answer" data-mb-for="ch56-ex02">

**解 56.2。** $F_n=\bigcup_{0\leq j<n}E_{j,n}$ 由 $n$ 个有限集组成，故有限。对每个 $j<n$，因 $E_{j,n}\subseteq E_{j,n+1}$，所以
$$
F_n\subseteq \bigcup_{0\leq j<n}E_{j,n+1}
\subseteq\bigcup_{0\leq j<n+1}E_{j,n+1}=F_{n+1}.
$$
若 $i$ 属于某个已经选出的 $y^{(j)}$ 的支集，则因 $E_{j,k}$ 的并为该支集，有 $N$ 使 $i\in E_{j,N}$。从 $n\geq\max(N,j+1)$ 起，$E_{j,N}\subseteq E_{j,n}\subseteq F_n$，所以 $i$ 始终在 $F_n$ 中。目标点支集的情形同样使用 $j=0$。这正是构造中所有后来出现的坐标也最终得到检测的原因。

</div>

<div data-mb-solution="ch56-ex03-answer" data-mb-for="ch56-ex03">

**解 56.3。** 各二值因子均度量化，由定理 56.1，$\Sigma$ 为 Fréchet–Urysohn 空间。于是任意 $x\in\overline A^\Sigma$ 都能由来自 $A$ 的点列逼近，取该点列的值域即得可数闭包见证，所以可数紧度。

反设基点零向量有可数局部基 $U_n$，在每个 $U_n$ 中选一个包含零、只要求有限坐标集合 $F_n$ 的基本柱邻域（截取到 $\Sigma$）。令 $F=\bigcup_n F_n$ 可数，由 $I$ 不可数，取 $i_*\in I\setminus F$。向量 $e_{i_*}$ 只在这一坐标为一，为有限支集点，且与零在每个 $F_n$ 上取值相同，故属于每个 $U_n$。但仅要求第 $i_*$ 坐标为零的柱邻域包含零、不包含 $e_{i_*}$。没有任何 $U_n$ 能包含于此邻域，矛盾。因此没有可数局部基。

</div>

<div data-mb-solution="ch56-ex04-answer" data-mb-for="ch56-ex04">

**解 56.4。** 记 $B=\{e_n:n\geq1\}$。对每个有限坐标集 $F$，互异指标 $i_n$ 从充分大的 $n$ 起都不在 $F$ 中。因此 $e_n$ 最终在 $F$ 上全为零，证明 $e_n\to0$ 在普通积以及 $\Sigma$ 中成立。所以 $B\cup\{0\}$ 包含于 $\Sigma$ 中的闭包。

反过来任意不同于零且不在 $B$ 的二值向量，有两种可能：其某个取一坐标不在 $\{i_n:n\geq1\}$ 中，或者它至少在两个不同坐标取一。第一种情况下仅限制该坐标为一就得到避开整个 $B$ 的开邻域；第二种情况下同时限制这两个坐标为一也得到避开 $B$ 的开邻域，因为每个 $e_n$ 的支集只有一个元素。因此这些点都不在闭包，得到
$$
\overline B^\Sigma=B\cup\{0\}.
$$
此集合为收敛点列加上其极限构成的紧空间：对任意开覆盖，选一个含零的成员便覆盖充分晚的所有项，其余有限项可有限补齐。也可直接应用定理 56.2 得知这类可数闭包紧度量。

</div>

<div data-mb-solution="ch56-ex05-answer" data-mb-for="ch56-ex05">

**解 56.5。** 任意 $\Sigma$ 中的点列 $(x^{(n)})$ 的支集并
$$
J=\bigcup_{n\geq1}\{i:x_i^{(n)}\ne0\}
$$
至多可数，且每项在 $I\setminus J$ 上均为零，所以全部项都属于式 (56.3) 的 $K_J$。这个子空间同胚于可数个 $[0,1]$ 的积，因而紧且可度量。

令 $u_i=1$ 对每个 $i\in I$ 成立。其支集为整个不可数 $I$，因此 $u\notin\Sigma$。任给 $u$ 的有限坐标邻域，令相应有限坐标取一，其他坐标为零，便得到属于 $\Sigma$ 的一个点落在邻域中。所以 $u\in\overline\Sigma^X$，而 $\Sigma$ 不是原乘积中的闭集。因为原积 Hausdorff，若 $\Sigma$ 紧则应为闭子集，矛盾。故 $\Sigma$ 不紧，尽管上述任何点列都在某个紧度量子空间内。

</div>

## 第五十七章

<div data-mb-solution="ch57-ex01-answer" data-mb-for="ch57-ex01">

**解 57.1。** 已知 Fortissimo 空间每个紧子集都有限，而且该空间 Hausdorff，所以每个紧子空间都为有限离散空间。任意从离散空间到实数轴的映射连续，故 $f$ 的每个紧子空间限制都连续。

但是
$$
f^{-1}((-1/2,1/2))=\{p\}.
$$
这个集合在 Fortissimo 空间中不是开集，因为任何包含特殊点 $p$ 的开邻域都还包含许多其他点。因此 $f$ 本身不连续。这给出一个非 $k$ 空间，其中所有紧探测都无法辨别指定函数的不连续性。

</div>

<div data-mb-solution="ch57-ex02-answer" data-mb-for="ch57-ex02">

**解 57.2。** 设 $A$ 在 $X$ 中不闭，选 $x\in\overline A\setminus A$。由第一可数性，有可数局部基 $U_n$；改取 $V_n=\bigcap_{j=1}^nU_j$，即可得到递减的局部基。每个 $V_n$ 与 $A$ 相交，故选取 $x_n\in V_n\cap A$。任意 $x$ 的开邻域包含某个 $V_N$，而当 $n\geq N$ 时，$x_n\in V_n\subseteq V_N$，所以 $x_n\to x$。

令 $K=\{x\}\cup\{x_n:n\geq1\}$。对其任意开覆盖，取一个包含 $x$ 的成员，覆盖充分晚的所有 $x_n$，然后以有限个成员覆盖其余点。故 $K$ 紧。可是 $A\cap K$ 包含所有 $x_n$ 而不含极限 $x$，在 $K$ 中非闭。这证明只要 $A$ 非闭就有紧子空间见证非闭性，反过来正是 $k$ 空间的条件。

</div>

<div data-mb-solution="ch57-ex03-answer" data-mb-for="ch57-ex03">

**解 57.3。** 对 $kX$ 中任意开集 $U$，按定义 $U\cap K$ 在原空间的紧子空间 $K$ 中开。它正是包含映射 $K\hookrightarrow kX$ 下的原像，故映射连续。作为到其像的单射，它的逆也连续：$kX\to X$ 为连续恒等映射，将其限制到此像便得到逆映射。因此是同胚到其像，且原来的 $K$ 仍紧。

反过来 $kX$ 的任意紧子集通过恒等映射 $kX\to X$ 连续映入原空间，所以在原空间也紧。因两类紧集完全一样、每个上的诱导拓扑一样，再次作 $k$ 化仍以同一批紧子集及其已有拓扑检验开集，因此 $k(kX)$ 与 $kX$ 的开集相同。

</div>

<div data-mb-solution="ch57-ex04-answer" data-mb-for="ch57-ex04">

**解 57.4。** 设 $A\subseteq Y$，且对所有紧子集 $L\subseteq Y$ 有 $A\cap L$ 在 $L$ 中闭。任取 $X$ 的紧子集 $K$，由 $q$ 连续知 $q(K)$ 在 $Y$ 中紧。于是 $A\cap q(K)$ 在 $q(K)$ 中闭。限制映射 $q|_K:K\to q(K)$ 连续，故
$$
q^{-1}(A)\cap K=(q|_K)^{-1}(A\cap q(K))
$$
在 $K$ 中闭。因为 $X$ 是 $k$ 空间，$q^{-1}(A)$ 闭。商映射意味着集合在 $Y$ 闭恰当且仅当其原像闭，故 $A$ 闭。由于这对所有满足紧探测条件的集合成立，$Y$ 为 $k$ 空间。

</div>

<div data-mb-solution="ch57-ex05-answer" data-mb-for="ch57-ex05">

**解 57.5。** 对任意紧子集 $K\subseteq X$，因 $X$ Hausdorff，$K$ 也是紧 Hausdorff 空间，且包含映射 $a:K\to X$ 连续。按题设，复合 $f\circ a=f|_K$ 连续。所有紧子集上的限制都连续，而 $X$ 是 $k$ 空间，故由命题 57.1 整个 $f:X\to Y$ 连续。因此只需用原空间内的紧子集包含映射进行测试，不必选任意其他紧参数空间。这一判据中目标空间的 $k$ 性质并非必要，只要目标有拓扑即可。

</div>

## 第五十八章

<div data-mb-solution="ch58-ex01-answer" data-mb-for="ch58-ex01">

**解 58.1。** $T=[0,1]$ 为紧 Hausdorff 空间，因而局部紧 Hausdorff。由定理 58.1，普通积 $X\times T$ 已是 $k$ 空间，所以
$$
X\times_k T=k(X\times T)=X\times T
$$
作为拓扑空间相同。若同伦 $H:X\times T\to Z$ 连续，则也可将其视为 $X\times_kT$ 上的连续映射。应用定理 58.4 得到连续映射
$$
x\longmapsto (t\longmapsto H(x,t))
\quad\text{从 } X\text{ 到 }C_k(T,Z).
$$
这使每个原空间点对应一条在 $Z$ 中的连续参数道路，且对应关系在紧生成函数空间中连续。

</div>

<div data-mb-solution="ch58-ex02-answer" data-mb-for="ch58-ex02">

**解 58.2。** 对 $n\ne m$，向量 $re_n-re_m$ 只有两坐标分别为 $r,-r$，所以
$$
\|re_n-re_m\|_2^2=r^2+r^2=2r^2.
$$
当 $r>0$ 时，任两项距离恒为 $\sqrt2\,r>0$。给定任意含零的开球 $B(0,R)$，取 $0<r<R$，则无限多个 $re_n$ 都落在球中。若存在紧集 $K$ 包含此球，这一点列就位于紧度量空间 $K$ 中，应存在收敛子列；但任何子列均不是 Cauchy 点列，因为任两项距离固定为正，矛盾。

因此任给有限多个紧开子基限制中的紧集取并 $K$，都存在足够靠近零且不属于 $K$ 的 $y$。若 $K$ 非空，$y$ 到闭集 $K$ 距离为正，而距离函数 $w\mapsto\operatorname{dist}(w,K)$ 由三角不等式为 $1$ Lipschitz。乘以 $2/\operatorname{dist}(y,K)$ 得到连续函数，在所有受限紧集上为零、在 $y$ 处却取值 $2$，这就是求值反例。

</div>

<div data-mb-solution="ch58-ex03-answer" data-mb-for="ch58-ex03">

**解 58.3。** 记限制映射 $r(f)=f|_D$。给定 $C(D,Z)$ 的普通紧开子基集 $[K,U]$，其中 $K\subseteq D$ 紧。由于 $D$ 到 $Y$ 的包含映射连续，$K$ 作为 $Y$ 的子集也紧。因此
$$
r^{-1}([K,U])=\{f:f(K)\subseteq U\}
$$
为普通紧开 $C(Y,Z)$ 的子基集，并且 $k$ 化不取消任何原有开集，所以在 $C_k(Y,Z)$ 中也开。任意子基集的原像开即得 $r$ 连续。此时定义域 $C_k(Y,Z)$ 为 $k$ 空间，目标普通 $C(D,Z)$ 为 Hausdorff 空间，因为 $Z$ Hausdorff。应用命题 57.2 可将目标作紧生成化而不改变此映射的连续性，故 $r:C_k(Y,Z)\to C_k(D,Z)$ 连续。

</div>

<div data-mb-solution="ch58-ex04-answer" data-mb-for="ch58-ex04">

**解 58.4。** 固定 $v$，Cauchy–Schwarz 不等式给出
$$
|\langle y-z,v\rangle|\leq\|y-z\|_2\|v\|_2.
$$
因此 $y\mapsto\langle y,v\rangle$ 连续，实数乘法也连续，故由普通积拓扑可知 $F(t,y)=t\langle y,v\rangle$ 在 $[0,1]\times\ell^2$ 上连续。也可具体估计
$$
|F(t,y)-F(s,z)|
\leq |t|\,\|y-z\|_2\|v\|_2
+|t-s|\,|\langle z,v\rangle|,
$$
在固定 $(s,z)$ 处右端随 $(t,y)\to(s,z)$ 趋零。

因 $[0,1]$ 局部紧 Hausdorff，$\ell^2$ 为度量空间亦是 $k$ 空间，交换积因子应用定理 58.1，可知普通积已为 $k$ 积。因此指数律定理 58.4 适用，将 $F$ 转换为连续的参数映射 $t\mapsto(y\mapsto t\langle y,v\rangle)$，目标为 $C_k(\ell^2,\mathbb R)$。

</div>

<div data-mb-solution="ch58-ex05-answer" data-mb-for="ch58-ex05">

**解 58.5。** 任给 $X$ 的紧子集 $C$，因为 $K$ 紧，有限积 $C\times K$ 紧。由题设紧子空间条件，$A\cap(C\times K)$ 在此积中闭，所以也是紧空间的闭子集而紧。将它连续投影到 $C$，所得集合仍紧，且恰为
$$
C\cap P_K=\pi_1(A\cap(C\times K)).
$$
由于 $C$ 继承 $X$ 的 Hausdorff 性，紧子集在其中闭。此结论对所有紧 $C$ 成立，利用 $X$ 的 $k$ 性质得 $P_K$ 闭。

紧性用于保证积紧、闭子集仍紧以及投影像紧；Hausdorff 性用于从投影像紧推出它在 $C$ 中闭。这里证明单个 $P_K$ 的闭性只需 $K$ 紧，$Y$ 的局部紧性主要是在定理 58.1 的整体证明中为不在闭集纤维的输入点找到一个足够小的紧邻域。

</div>

## 第五十九章

<div data-mb-solution="ch59-ex01-answer" data-mb-for="ch59-ex01">

**解 59.1。** 三个新集合为
$$
V_1=C_1,\qquad V_2=C_2\setminus C_1,\qquad
V_3=C_3\setminus(C_1\cup C_2).
$$
它们是开闭集之间作有限并、补、交所得，故仍开闭。$V_2,V_3$ 都排除了 $C_1$，故与 $V_1$ 不交；$V_3$ 又排除了 $C_2$，而 $V_2\subseteq C_2$，故后二者也不交。任一点属于原覆盖至少一个成员，选包含该点的最小下标 $j$，它恰属于 $V_j$。这证明新覆盖的并与旧覆盖的并相同。

若 $C_j$ 只开不闭，差集可能不开，因为前面集合的补集不一定开。例如在 $[0,1]$ 中，$C_1=[0,1/2)$、$C_2=(1/4,1]$ 都相对开，$C_2\setminus C_1=[1/2,1]$ 却不相对开。开闭性保证了差集步骤不会破坏开性。

</div>

<div data-mb-solution="ch59-ex02-answer" data-mb-for="ch59-ex02">

**解 59.2。** 普通积拓扑下的有限柱集为 $C(x,F)=\{z:z_i=x_i\text{ 对所有 }i\in F\}$。若 $z$ 不在其中，至少有一个 $i\in F$ 使 $z_i=1-x_i$，故
$$
\{0,1\}^I\setminus C(x,F)
=\bigcup_{i\in F}\{z:z_i=1-x_i\}.
$$
右侧每个单坐标柱集均开，所以有限柱集补集开，原柱集也闭。普通积拓扑由这些柱集组成基，因此该空间有开闭基。各二值因子紧 Hausdorff，由 Tychonoff 定理其积紧 Hausdorff，故可应用定理 59.1，得到其覆盖维数为零。即使指标集不可数，论证也不改变。

</div>

<div data-mb-solution="ch59-ex03-answer" data-mb-for="ch59-ex03">

**解 59.3。** $N=4$ 时 $h=1/4$、半径 $3h/4=3/16$，依次得到
$$
\begin{aligned}
V_0&=[0,3/16),&
V_1&=(1/16,7/16),\\
V_2&=(5/16,11/16),&
V_3&=(9/16,15/16),\\
V_4&=(13/16,1].
\end{aligned}
$$
其中端点零和一是相对内部。点 $1/4=4/16$ 仅在 $V_1$；点 $3/8=6/16$ 同时在 $V_1,V_2$；点 $7/8=14/16$ 同时在 $V_3,V_4$。非相邻成员不交，因为其中心距离至少 $8/16$、两半径之和仅 $6/16$，从而任意点不可能在三个成员中。给出的后两个点说明重数恰为二。

</div>

<div data-mb-solution="ch59-ex04-answer" data-mb-for="ch59-ex04">

**解 59.4。** 中心依次为 $[0],[1/4],[1/2],[3/4]$。点 $[15/16]$ 到四个中心的圆周距离分别为
$$
1/16,\quad 5/16,\quad 7/16,\quad 3/16.
$$
因此只有到零中心的距离严格小于 $3/16$；到 $[3/4]$ 的距离恰等于半径，不在相应开球中。这也说明需要使用循环距离而非实区间距离，因为 $[15/16]$ 与 $[0]$ 跨过坐标切口后其实非常接近。

不相邻的中心只能是一对相对的点，距离均为 $1/2=8/16$，大于两半径之和 $6/16$。若两个开球有公共点，由三角不等式中心距离必严格小于 $6/16$，矛盾。因此任意两不相邻中心的球不交。

</div>

<div data-mb-solution="ch59-ex05-answer" data-mb-for="ch59-ex05">

**解 59.5。** 不交拓扑和中每个 $X_i$ 都是开闭子空间，因此若整体维数不超过有限 $n$，由命题 59.2 可知 $\dim X_i\leq n$ 对两个分量均成立。故整体维数不能小于任一分量，若任一分量为无穷，整体也必为无穷。

若两个分量维数均有限，令 $n=\max(\dim X_1,\dim X_2)$。给定 $X$ 的有限开覆盖 $\mathcal U$，分别将每个覆盖成员与 $X_1,X_2$ 相交，得到两份相对有限开覆盖。各自取得重数不超过 $n+1$ 的有限开加细。因为 $X_i$ 为整体开子空间，这些相对开集在全空间也开。合并两份加细即得覆盖 $X$、加细 $\mathcal U$ 的有限开覆盖，且点只属于自己所在分量的成员，重数不超过 $n+1$。因此 $\dim X\leq n$，结合下界得所求。

</div>

## 第六十章

<div data-mb-solution="ch60-ex01-answer" data-mb-for="ch60-ex01">

**解 60.1。** 三个覆盖成员均非空，因此神经复形含三个顶点 $\{1\},\{2\},\{3\}$。两两交集为
$$
U_1\cap U_2=(0.2,0.4),\quad
U_2\cap U_3=(0.6,0.8),\quad
U_1\cap U_3=\varnothing.
$$
故含两条边 $\{1,2\},\{2,3\}$，不存在 $\{1,3\}$，也不可能有三个集合的公共交，因此无二维单纯形。神经复形单纯维数为 $1$。原覆盖中有点同时属于相邻的两个成员，但没有三重交，故覆盖重数恰为 $2$，与最大单纯形顶点数一致。

</div>

<div data-mb-solution="ch60-ex02-answer" data-mb-for="ch60-ex02">

**解 60.2。** 在 $x=0.3$ 处，$U_1$ 补集为 $[0.4,1]$，距离 $0.1$；$U_2$ 补集为 $[0,0.2]\cup[0.8,1]$，距离 $\min(0.1,0.5)=0.1$；$x$ 本身在 $U_3$ 外，第三距离为零。因此
$$
(\psi_1,\psi_2,\psi_3)=(0.1,0.1,0),\qquad
(\phi_1,\phi_2,\phi_3)=(1/2,1/2,0).
$$
这个点落在连接顶点 $1,2$ 的边的中点。在 $x=0.5$ 处，点在 $U_1,U_3$ 外，第一、三距离均为零；到 $U_2$ 补集距离为 $\min(0.3,0.3)=0.3$。归一化后为
$$
(\phi_1,\phi_2,\phi_3)=(0,1,0),
$$
正是第二个顶点。两个取值均属于练习 60.1 计算的神经复形。

</div>

<div data-mb-solution="ch60-ex03-answer" data-mb-for="ch60-ex03">

**解 60.3。** 三个顶点的重心为 $b=(2/3,2/3)$，原点到重心的距离等于
$$
\|b\|_2=\sqrt{(2/3)^2+(2/3)^2}=\frac{2\sqrt2}{3}.
$$
原三角形直径为最长边的长度，即 $(2,0)$ 与 $(0,2)$ 之间的距离 $2\sqrt2$。对于 $n=2$，式 (60.3) 的上界为
$$
\frac23\mu(L)=\frac23\cdot2\sqrt2=\frac{4\sqrt2}{3},
$$
它确实不小于这两个新顶点的实际距离 $2\sqrt2/3$。这里原点对应一顶点面、整个三角形为三顶点面，两面嵌套，所以它们的重心可以同时出现在某个细分单纯形中。

</div>

<div data-mb-solution="ch60-ex04-answer" data-mb-for="ch60-ex04">

**解 60.4。** 由重心细分的收缩上界，$m$ 次细分后的单纯形网格大小至多为 $3(2/3)^m$，而其开星覆盖网格大小至多二倍，即 $6(2/3)^m$。因此只需
$$
6(2/3)^m<1/10.
$$
取 $m=11$，得
$$
6(2/3)^{11}=\frac{12288}{177147}.
$$
因 $122880<177147$，该分数小于 $1/10$，所以十一轮足够。若只用这一统一估计，十轮上界为 $6144/59049>1/10$，不能从该不等式保证符合要求。实际复形也可能更快收缩，十一轮仅为统一充分条件。

</div>

<div data-mb-solution="ch60-ex05-answer" data-mb-for="ch60-ex05">

**解 60.5。** 若 $\dim X=0$，定理 60.1 给出对任意 $\varepsilon>0$ 的连续映射 $f:X\to|L|$，其中 $L$ 的单纯维数至多零，且非空纤维直径小于 $\varepsilon$。有限零维单纯复形仅有有限个顶点，故几何实现为有限离散空间。

反过来若对于每个 $\varepsilon>0$ 都有这样的连续映射到有限离散空间，取任意 $x\in X$ 及含 $x$ 的开邻域 $U$。因 $X$ 度量化，存在 $r>0$ 使 $B(x,r)\subseteq U$。选择 $\varepsilon<r$ 的小纤维映射 $f$，取 $V=f^{-1}(\{f(x)\})$。因为目标离散，单点开且闭，所以 $V$ 开且闭；它包含 $x$，而任意 $z\in V$ 满足 $d(x,z)\leq\operatorname{diam}(V)<\varepsilon<r$，故 $V\subseteq U$。因此所有含点的开邻域内都能找到更小的开闭邻域，得到开闭集基。对非空紧度量空间由定理 59.1 可进一步得到覆盖维数为零。

</div>

## 第六十一章

<div data-mb-solution="ch61-ex01-answer" data-mb-for="ch61-ex01">

**解 61.1。** 相邻标号依次为 $(0,1),(1,1),(1,0),(0,0),(0,1),(1,1)$，其中第一、第三、第五段的两端标号不同，故有三个全标号段。

一般记从左到右顶点的标号为 $a_0,\ldots,a_m$，其中 $a_0=0,a_m=1$。在模二意义下，
$$
\sum_{j=1}^m(a_j-a_{j-1})\equiv a_m-a_0\equiv1\pmod2.
$$
每个差在两相邻标号相同时为零，否则为 $1$ 或 $-1$，两者模二皆等于一。故总和模二等于全标号段数模二，说明其数量为奇数。

</div>

<div data-mb-solution="ch61-ex02-answer" data-mb-for="ch61-ex02">

**解 61.2。** 标号 $(0,1,2)$ 的三角形恰有一条连接零、一的好边；标号 $(0,0,1)$ 的三角形有两条连接不同的零标号顶点与同一个一标号顶点的好边；标号 $(0,2,2)$ 没有标号一的顶点，因此无好边。

这三个数量分别为 $1,2,0$，对应一般证明中的分类：全标号单纯形删除最后一个标号的顶点得到唯一好面；若含全体低标号但缺最后标号，则恰有一个低标号重复，删除其任一出现对应顶点得到两个好面；若缺任一低标号，则无法构成好面。对总数取模二时，正好只剩第一种贡献。

</div>

<div data-mb-solution="ch61-ex03-answer" data-mb-for="ch61-ex03">

**解 61.3。** 因 $x_0+x_1+x_2=1$ 且各项非负，不可能三坐标同时为零，所以分母正。各 $g_i$ 连续、非负且和为一，故映到 $\Delta^2$。若 $x_i=0$ 则 $g_i(x)=0$，于是保面。

若 $g(x)=(1/3,1/3,1/3)$，便有
$$
x_0^2=x_1^2=x_2^2.
$$
由于所有 $x_i\geq0$，得到 $x_0=x_1=x_2$。再利用坐标和为一，三者均等于 $1/3$。代入原式，每个输出坐标确实等于 $(1/9)/(3/9)=1/3$。所以重心具有唯一原像，即重心自身，符合推论 61.1。

</div>

<div data-mb-solution="ch61-ex04-answer" data-mb-for="ch61-ex04">

**解 61.4。** 不动点满足
$$
(x_0,x_1,x_2)=(x_2,x_0,x_1),
$$
因此三坐标相等，由坐标之和为一可得唯一不动点 $(1/3,1/3,1/3)$。代入原映射确为不动点。此映射一般不保面，例如原顶点 $(1,0,0)$ 被送到 $(0,1,0)$，不是原来的零维面。Brouwer 定理只需要连续自映射，不附加保面要求；其证明使用的是原坐标与像坐标的差来选标号，而不是直接按像坐标的最大值选择标号，所以仍覆盖此例。

</div>

<div data-mb-solution="ch61-ex05-answer" data-mb-for="ch61-ex05">

**解 61.5。** 将 $r$ 与边界包含到整个单纯形的映射复合，视为连续 $g:\Delta^n\to\Delta^n$。若 $x_i=0$，则 $x$ 属于边界，故 $g(x)=r(x)=x$，从而 $g_i(x)=0$。所以 $g$ 保面。由推论 61.1，存在 $x\in\Delta^n$ 使
$$
g(x)=(1/(n+1),\ldots,1/(n+1)).
$$
这个点所有坐标均正，位于单纯形内部而不在边界。但 $r$ 的值域包含于边界，故 $g$ 不可能取到该点，矛盾。因此不存在这样的连续退缩。

</div>

## 第六十二章

<div data-mb-solution="ch62-ex01-answer" data-mb-for="ch62-ex01">

**解 62.1。** 设加细为 $\{V_j\}_{j=1}^r$，并选择 $\alpha(j)\in\{0,1,2\}$ 使 $V_j\subseteq U_{\alpha(j)}$。按距离归一化构造连续权重 $\phi_j$，非负、和为一，且正权重只在 $V_j$ 中出现。定义
$$
g_i(x)=\sum_{\alpha(j)=i}\phi_j(x),\qquad
g=(g_0,g_1,g_2).
$$
若 $x_i=0$，则不属于 $U_i$，所以所有分配到 $i$ 的成员都不含 $x$，对应权重为零，因而 $g_i(x)=0$。这说明 $g$ 保面。又因加细重数至多二，任一点至多两个权重为正，归并后至多两个 $g_i(x)$ 为正，所以总有一个坐标为零，$g(x)$ 位于边界。可是第六十一章推论 61.1 要求它命中 $(1/3,1/3,1/3)$，这是内部点，矛盾。因此这种重数至多二的加细不存在。

</div>

<div data-mb-solution="ch62-ex02-answer" data-mb-for="ch62-ex02">

**解 62.2。** 第一种顺序给出
$$
T_{12}=\{(x_1,x_2):0\leq x_1\leq x_2\leq1\},
$$
顶点为 $(0,0),(0,1),(1,1)$。第二种顺序给出
$$
T_{21}=\{(x_1,x_2):0\leq x_2\leq x_1\leq1\},
$$
顶点为 $(0,0),(1,0),(1,1)$。同时属于两个区域须满足 $x_1=x_2$，所以交集是连接 $(0,0)$ 与 $(1,1)$ 的对角线，恰为两个三角形的公共边。任意正方形内的点都满足两个顺序之一，因此二者构成有限三角剖分。该复形最大单纯形为二维三角形，故按定理 62.2，正方形覆盖维数为二。

</div>

<div data-mb-solution="ch62-ex03-answer" data-mb-for="ch62-ex03">

**解 62.3。** 三个坐标的递增顺序为第 $1$、第 $3$、第 $2$，即 $\pi=(1,3,2)$。按公式计算得
$$
\lambda_0=1/4,\quad
\lambda_1=1/2-1/4=1/4,\quad
\lambda_2=3/4-1/2=1/4,\quad
\lambda_3=1-3/4=1/4.
$$
各 $\lambda_j$ 非负且和为一。恢复公式为 $x_{\pi(k)}=\sum_{j=0}^{k-1}\lambda_j$，所以
$$
x_1=\lambda_0=1/4,\quad
x_3=\lambda_0+\lambda_1=1/2,\quad
x_2=\lambda_0+\lambda_1+\lambda_2=3/4.
$$
按自然顺序排列确为原给定向量。此例实际上是对应三维单纯形的重心，因为四个重心权重均相等。

</div>

<div data-mb-solution="ch62-ex04-answer" data-mb-for="ch62-ex04">

**解 62.4。** $u$ 的各坐标和为零、欧氏范数为一，唯一负坐标为第零坐标，故
$$
t_*(u)=\frac{1/3}{1/\sqrt2}=\frac{\sqrt2}{3}.
$$
边界点为
$$
x=b+t_*u=(1/3,1/3,1/3)+(-1/3,1/3,0)
=(0,2/3,1/3).
$$
确有第一坐标为零且其余非负，坐标和为一。因此属于单纯形边界。又 $x-b=(-1/3,1/3,0)$ 的欧氏范数为 $\sqrt2/3$，所以
$$
R(x)=\frac{x-b}{\|x-b\|_2}=(-1/\sqrt2,1/\sqrt2,0)=u.
$$
这核对了径向归一化与射线求交的互逆关系。

</div>

<div data-mb-solution="ch62-ex05-answer" data-mb-for="ch62-ex05">

**解 62.5。** 因 $(1,1)$ 的最大范数为一，欧氏范数为 $\sqrt2$，故
$$
H(1,1)=(1/\sqrt2,1/\sqrt2).
$$
这是单位圆边界点。对 $(1/2,0)$，两种范数都为 $1/2$，故 $H(1/2,0)=(1/2,0)$。在第一点像 $y=(1/\sqrt2,1/\sqrt2)$ 上，$\|y\|_2=1$、$\|y\|_\infty=1/\sqrt2$，逆映射为
$$
H^{-1}(y)=\sqrt2\,y=(1,1).
$$
一般情况下，同样的径向同胚给出闭 $n$ 球和闭 $n$ 立方体的同胚，后者覆盖维数为 $n$，故二维闭球覆盖维数为二，三维闭球为三。同胚必须保持覆盖维数，所以二者不可能同胚。

</div>

## 第六十三章

<div data-mb-solution="ch63-ex01-answer" data-mb-for="ch63-ex01">

**解 63.1。** 相对于第一点 $(0,0)$，其余两点的差向量为 $(1,0)$、$(0,1)$，它们线性无关，故三点仿射无关。加入 $(1,1)$ 后，任意两点仍不同；检查任意三点，它们均为正方形的三个顶点形成的非退化三角形：以每个三点组合的适当顶点作为原点，两差向量不成比例。这些三点都仿射无关，因此四点处于平面一般位置。

但四点整体存在非平凡关系
$$
(0,0)+(1,1)-(1,0)-(0,1)=0,
$$
系数和为零且并非全零，故四点整体仿射相关。这与平面一般位置并不矛盾，因为其定义仅要求每组至多三个点仿射无关。

</div>

<div data-mb-solution="ch63-ex02-answer" data-mb-for="ch63-ex02">

**解 63.2。** 第一线段可写为 $(t,t)$（$0\leq t\leq1$），第二线段可写为 $(1-s,s)$（$0\leq s\leq1$）。若两者相等，则 $t=s$ 且 $t=1-s$，从而 $s=t=1/2$。故交点恰为 $(1/2,1/2)$。这给出关系
$$
\frac12(0,0)+\frac12(1,1)
-\frac12(1,0)-\frac12(0,1)=0.
$$
其系数和为零且非全零，因此四顶点整体仿射相关。引理 63.1 要求两组的并仿射无关，这个条件在本例失败，所以不违反引理。这里两组各有两个点，联合共四点，已经超过平面中一般位置能够保证仿射无关的三点上限。

</div>

<div data-mb-solution="ch63-ex03-answer" data-mb-for="ch63-ex03">

**解 63.3。** 相对 $p_1=0$ 的三个差向量正是 $\mathbb R^3$ 的标准坐标基，因此线性无关，四点仿射无关。

第一条线段中的点为
$$
(t,0,0)\quad(0\leq t\leq1),
$$
第二条线段中的点为
$$
(0,s,1-s)\quad(0\leq s\leq1).
$$
如果有公共点，则需 $t=0,s=0,1-s=0$，后两条件不可同时成立，故无公共点。也可以直接应用引理 63.1：两条线段所用下标不交，而联合四点仿射无关，因此凸包不交。这说明提升到三维后可以统一用四点仿射无关保证两组二点凸包分离。

</div>

<div data-mb-solution="ch63-ex04-answer" data-mb-for="ch63-ex04">

**解 63.4。** 加权组合等于
$$
\tfrac14(0,0)+\tfrac14(2,0)+\tfrac12(0,2)
=(1/2,1).
$$
设新点为 $p'_j$，满足 $\|p'_j-p_j\|_2<1/10$。相同权重组合后的变化为
$$
\left\|\sum_{j=1}^3\phi_jp'_j-\sum_{j=1}^3\phi_jp_j\right\|_2
\leq\sum_{j=1}^3\phi_j\|p'_j-p_j\|_2
<\frac1{10}\sum_{j=1}^3\phi_j=\frac1{10}.
$$
这里使用各权重非负及其和为一。这正是定理 63.1 中将各顶点的误差预算传递给加权组合函数所用的估计。

</div>

<div data-mb-solution="ch63-ex05-answer" data-mb-for="ch63-ex05">

**解 63.5。** 给定 $\varepsilon,\eta>0$，因 $X$ 紧，$f$ 一致连续。取一个有限开覆盖，使每个成员直径小于 $\varepsilon$ 且函数振荡小于 $\eta/3$。例如选择足够小的球覆盖再取有限子覆盖。由于 $X$ 零维，由定理 59.1 的证明，可取两两不交的有限开闭加细 $C_1,\ldots,C_r$，每个非空成员保持上述直径和振荡上界。

对每个 $C_j$ 选一个必须落在其内的点 $x_j$，再选互异实数 $p_j$ 使 $|p_j-f(x_j)|<\eta/3$：按有限顺序递归，每步只是从一个非空实开区间排除以前已选的有限实数，总可做到。定义 $g|_{C_j}=p_j$，因为每个分割成员开，函数在每一点局部常值，所以连续。若 $x\in C_j$，有
$$
|g(x)-f(x)|\leq|p_j-f(x_j)|+|f(x_j)-f(x)|<2\eta/3.
$$
取上确界得 $\|g-f\|_\infty\leq2\eta/3<\eta$。互异常值使各非空纤维恰为各分割成员，因此纤维直径也小于 $\varepsilon$。

</div>

## 第六十四章

<div data-mb-solution="ch64-ex01-answer" data-mb-for="ch64-ex01">

**解 64.1。** 对任意 $s,t\in[0,1]$，
$$
|f(s)-f(t)|=2|s-t|.
$$
若 $|s-t|\geq1/4$，其像距离至少 $1/2$，并在例如 $s=0,t=1/4$ 时取得。因此最小值为 $\delta=1/2$。按命题 64.1，若 $\|g-f\|_\infty<\delta/3=1/6$，对所有距离至少 $1/4$ 的点，有
$$
|g(s)-g(t)|\geq |f(s)-f(t)|-2\|g-f\|_\infty
>1/2-1/3=1/6.
$$
于是像不同，固定尺度上的分离得以保持。实际上此例取严格小于 $1/4$ 的一致误差也足够，但 $1/6$ 是一般证明提供的方便充分界。

</div>

<div data-mb-solution="ch64-ex02-answer" data-mb-for="ch64-ex02">

**解 64.2。** 若 $f$ 单射，则不同点的像不同，当然对每个 $k$ 都分开距离至少 $1/k$ 的点，因此 $f\in G_{1/k}$ 对所有 $k$ 成立。反过来若属于所有 $G_{1/k}$，给定 $x\ne y$，有 $d(x,y)>0$，选充分大的整数 $k$ 使 $1/k\leq d(x,y)$。由 $f\in G_{1/k}$ 得 $f(x)\ne f(y)$。故 $f$ 单射，两条件等价。

因为 $X$ 紧且欧氏目标 Hausdorff，任意连续单射作为到其像的双射是闭映射：原空间中闭集紧，其连续像紧且在 Hausdorff 目标中闭，故在像的子空间中也闭。这使双射的逆连续，因此是拓扑嵌入。

</div>

<div data-mb-solution="ch64-ex03-answer" data-mb-for="ch64-ex03">

**解 64.3。** 令 $\mathcal C=C(X,\mathbb R^{2n+1})$ 采用一致度量，已知它完备。每个 $G_{1/k}$ 由命题 64.1 开；定理 63.1 说明任意 $f$ 的任何正半径一致开球都遇到 $G_{1/k}$，故它稠密。因而由 Baire 定理，
$$
G=\bigcap_{k\geq1}G_{1/k}
$$
在 $\mathcal C$ 中稠密。给定 $f$ 和 $\eta>0$，其一致开球非空，必遇到 $G$。选择其中的 $e$，便有 $\|e-f\|_\infty<\eta$，且它属于所有 $G_{1/k}$，由练习 64.2 知 $e$ 为拓扑嵌入。

分别存在映射只表示每个 $G_{1/k}$ 非空，并不保证它们有公共成员；Baire 论证利用开且稠密以及完整函数空间完备性，得到公共成员甚至在任意开球中存在。这才是同时满足所有尺度分离条件的依据。

</div>

<div data-mb-solution="ch64-ex04-answer" data-mb-for="ch64-ex04">

**解 64.4。** 令 $k=4$，前三个坐标贡献相同。第四坐标在一个序列中为一、另一个为零，对两编码值之差产生绝对值 $2/3^4=2/81$ 的主项。之后所有坐标最多以相反符号抵消
$$
\sum_{j>4}\frac{2}{3^j}
=\frac{1}{3^4}=\frac1{81}.
$$
因此编码总体距离至少为 $2/81-1/81=1/81>0$。任意不同二值序列都有首个不同下标 $k$，同一计算给距离至少 $3^{-k}>0$，所以受限于数字零、二的这一种编码不会出现两个不同二值序列映成同一实数的歧义。普通三进制展开可能存在不同数字串表示同一实数，但上述严格分离已经排除了本编码族内部的这种情况。

</div>

<div data-mb-solution="ch64-ex05-answer" data-mb-for="ch64-ex05">

**解 64.5。** 假设存在同胚 $h:U\to V$。因为 $U$ 是非空开集，它含有某个非退化三维闭立方体 $Q$。其覆盖维数等于三。由同胚限制得到 $Q$ 与 $h(Q)$ 同胚，故
$$
\dim h(Q)=3.
$$
但 $h(Q)$ 为 $\mathbb R^2$ 中紧集，所以有界并闭，可以放在某个二维闭立方体 $R$ 中。$h(Q)$ 作为 $R$ 的闭子集，由闭子空间的维数单调性得
$$
\dim h(Q)\leq\dim R=2,
$$
与等于三矛盾。因此不存在所设同胚。证明使用的正是紧对象的维数计算与拓扑不变量性质，没有借用欧氏开集之间的不变域定理。

</div>

## 第六十五章

<div data-mb-solution="ch65-ex01-answer" data-mb-for="ch65-ex01">

**解 65.1。** 用下标 $0,1,2$ 表示第一因子三个顶点，用 $0,1$ 表示第二因子两个顶点。可取链
$$
(0,0)<(0,1)<(1,1)<(2,1).
$$
其第一坐标投影是全部三个顶点，第二坐标投影是全部两个顶点，均为原复形的单纯形，所以这是乘积复形中的一个四顶点单纯形。任意严格递增链中，第一坐标至多真正增加两次，第二坐标至多增加一次；每走一步必须至少有一项增加。因此链长减一至多为 $2+1=3$，即链长至多为四，不可能有五个顶点的链。

</div>

<div data-mb-solution="ch65-ex02-answer" data-mb-for="ch65-ex02">

**解 65.2。** 对第一组权重取区间 $I_1=[0,1/3)$，$I_2=[1/3,1)$；对第二组权重取 $J_1=[0,1/2)$、$J_2=[1/2,1)$。逐项求交叠区间长度得到
$$
(\lambda_{ij})=
\begin{pmatrix}
1/3&0\\
1/6&1/2
\end{pmatrix}.
$$
行和为 $1/3,1/6+1/2=2/3$，列和为 $1/3+1/6=1/2,1/2$，符合所给边缘权重。正系数的下标为 $(1,1),(2,1),(2,2)$，按乘积偏序依次增加，构成一条链。它们对应乘积复形中的一个三顶点二维单纯形。

</div>

<div data-mb-solution="ch65-ex03-answer" data-mb-for="ch65-ex03">

**解 65.3。** 两组累积和分别为 $A_1=1/4,A_2=1$ 及 $B_1=3/4,B_2=1$，所以
$$
(F_{ij})=
\begin{pmatrix}
1/4&1/4\\
3/4&1
\end{pmatrix}.
$$
规定第零行和第零列的累积值为零。利用差分公式可得
$$
\begin{aligned}
\lambda_{11}&=1/4,\\
\lambda_{12}&=F_{12}-F_{11}=0,\\
\lambda_{21}&=F_{21}-F_{11}=1/2,\\
\lambda_{22}&=F_{22}-F_{12}-F_{21}+F_{11}=1/4.
\end{aligned}
$$
故恢复矩阵为 $\begin{pmatrix}1/4&0\\1/2&1/4\end{pmatrix}$。其行列边缘分别为 $(1/4,3/4)$、$(3/4,1/4)$，与原数据一致。正下标形成 $(1,1)<(2,1)<(2,2)$ 的链。

</div>

<div data-mb-solution="ch65-ex04-answer" data-mb-for="ch65-ex04">

**解 65.4。** 对 $(a,b),(a',b')\in A\times B$，有
$$
d_{\max}((a,b),(a',b'))
=\max(d_A(a,a'),d_B(b,b'))
\leq\max(\operatorname{diam}A,\operatorname{diam}B).
$$
取上确界得积直径不超过右侧。反过来固定一个 $b_0\in B$，让 $a,a'$ 在 $A$ 变化，则
$$
d_{\max}((a,b_0),(a',b_0))=d_A(a,a').
$$
取上确界知积直径至少为 $\operatorname{diam}A$；固定一个 $a_0\in A$ 同理至少为 $\operatorname{diam}B$。因此实际上等于两者最大值。这证明也允许因子直径为无穷。

若两个非空纤维直径都严格小于 $\varepsilon$，则它们积的直径为这两个数的最大值，仍严格小于 $\varepsilon$。空纤维无需检验，故此条件在积映射中保持。

</div>

<div data-mb-solution="ch65-ex05-answer" data-mb-for="ch65-ex05">

**解 65.5。** 三分 Cantor 集非空紧度量且零维，普通圆周非空紧度量且维数为一。由定理 65.2，
$$
\dim(C\times S^1)\leq0+1=1.
$$
反过来固定一个 $c\in C$，子空间 $\{c\}\times S^1$ 为积空间的闭子空间，因为 $\{c\}$ 在度量空间 $C$ 中闭。它同胚于 $S^1$，维数为一，给出 $\dim(C\times S^1)\geq1$。合并即得精确值一。一般的积上界并不自动提供下界之和，但这里零维因子不贡献正的上界，只需用另一因子的闭副本即可达到所得上界。

</div>

## 第六十六章

<div data-mb-solution="ch66-ex01-answer" data-mb-for="ch66-ex01">

**解 66.1。** 在圆周连接映射平方系统中，兼容坐标满足 $x_2=x_3^2$、$x_1=x_2^2=x_3^4$。因此 $\pi_1=\pi_3^4$ 的含义是 $\pi_1(x)=(\pi_3(x))^4$，而 $\pi_2=\pi_3^2$ 表示 $\pi_2(x)=(\pi_3(x))^2$。

若用 $P_r:S^1\to S^1$ 记 $P_r(z)=z^r$，则三个条件同时成立当且仅当第三级坐标属于
$$
O=P_4^{-1}(U)\cap P_2^{-1}(V)\cap W.
$$
由于幂映射连续，$O$ 为圆周开集。因此原三个坐标开条件的交恰为 $\pi_3^{-1}(O)$，即合并到同一阶段的一个开条件。

</div>

<div data-mb-solution="ch66-ex02-answer" data-mb-for="ch66-ex02">

**解 66.2。** 每个兼容条件为 $x_k=p_k(x_{k+1})=0$，故所有坐标都必须为零。全零序列满足全部条件，因此
$$
X=\{(0,0,\ldots)\},\qquad \pi_k(X)=\{0\}.
$$
任何阶段的整个空间 $[0,1]$ 远大于其投影像。逆极限上的有限坐标覆盖经过合并只能保证覆盖所有实际出现的阶段像点；对从未作为相容序列坐标出现的阶段点没有要求。所以引理 66.1 应首先在 $\pi_k(X)$ 上论证覆盖，而不能未经满射性或额外补充便把这些集合断言为整个阶段空间的覆盖。

</div>

<div data-mb-solution="ch66-ex03-answer" data-mb-for="ch66-ex03">

**解 66.3。** 对任一点 $x\in X$，定义下标集合
$$
J_x=\{j:x\in\pi_k^{-1}(V_j)\}.
$$
按原像定义，
$$
J_x=\{j:\pi_k(x)\in V_j\}.
$$
因此其基数恰等于阶段像点 $\pi_k(x)$ 所属于的覆盖成员数，不超过 $n+1$。这说明回拉覆盖的重数不超过原重数。

反过来 $\pi_k:X\to\pi_k(X)$ 按定义满射，所以每个阶段像点 $y$ 都至少有一个原像 $x$，而对应的上述成员下标集合完全相同。因此当原成员及回拉成员都按各自下标计数时，两边最大重数相等。若回拉后去掉重复成员而不用原下标计数，重数只能进一步下降。

</div>

<div data-mb-solution="ch66-ex04-answer" data-mb-for="ch66-ex04">

**解 66.4。** 有 $T(0)=1-|-1|=0$，故全零序列兼容。另有 $T(1/2)=1$，且当 $0\leq t\leq1/2$ 时 $T(t)=2t$。因此对 $k\geq1$，将 $y_k=2^{-(k-1)}$ 代入，得到
$$
T(y_{k+1})=T(2^{-k})=2\cdot2^{-k}=2^{-(k-1)}=y_k.
$$
所以 $y$ 也兼容，且 $y\ne x$，逆极限非退化。各阶段为连通闭区间，命题 66.2 得逆极限连通；各阶段覆盖维数为一，由定理 66.1 得逆极限维数至多一。因为它是非退化连通紧度量空间，不能零维，故其维数恰为一。

</div>

<div data-mb-solution="ch66-ex05-answer" data-mb-for="ch66-ex05">

**解 66.5。** 每个有限连通图的几何实现是有限单纯维数至多一的复形的几何实现；若有自环或多重边，可在各边插入适当内部顶点后再使用有限三角剖分。由定理 62.2，其覆盖维数至多一。因各图均连通且至少两点，也不能零维，故均为一维。

定理 66.1 给出逆极限维数至多一。由于各阶段连通，命题 66.2 给出逆极限连通。所有连接映射满射，所以任何阶段投影满射，由每阶段至少两点得逆极限也至少两点。非退化连通紧度量空间不可能零维，因此逆极限维数恰为一。

若不假设满射，维数上界与逆极限连通性仍成立，但是不能仅根据阶段非退化就推断极限非退化。练习 66.2 已经给出各阶段均为非退化连通一维区间，连接映射却为常零，逆极限退化成单点的例子。要恢复下界，只需额外证明逆极限非退化，而不是机械地照搬阶段的非退化性。

</div>

## 第六十七章

<div data-mb-solution="ch67-ex01-answer" data-mb-for="ch67-ex01">

**解 67.1。** 若 $A$ 至多可数，可以用其全部单点构成可数覆盖。每个单点直径均为零，所以对每个 $\delta>0$ 这些单点均符合直径小于 $\delta$ 的要求；对任意正指数 $s$，总代价为
$$
\sum_{a\in A}0^s=0.
$$
因此 $\mathcal H^s_\delta(A)=0$，取 $\delta\downarrow0$ 得 $\mathcal H^s(A)=0$。所有正 $s$ 都满足零量条件，所以它们的下确界为零，即 $\dim_H A=0$。

</div>

<div data-mb-solution="ch67-ex02-answer" data-mb-for="ch67-ex02">

**解 67.2。** 每个直径为 $d_j$ 的成员包含于一个边长不超过 $d_j$ 的轴对齐闭长方形，其面积不超过 $d_j^2$。这些长方形仍然覆盖边长为二、面积为四的正方形。由 Lebesgue 外测度次可加性，
$$
4\leq\sum_jd_j^2.
$$
若进一步各 $d_j<\delta$ 且 $0<s<2$，则 $d_j^2=d_j^{2-s}d_j^s\leq\delta^{2-s}d_j^s$。因此
$$
\sum_jd_j^s\geq4\delta^{s-2}.
$$
当 $\delta\downarrow0$ 时右侧趋于正无穷。这证明该正方形对于小于二维的正指数，其 Hausdorff 量实际为无穷。

</div>

<div data-mb-solution="ch67-ex03-answer" data-mb-for="ch67-ex03">

**解 67.3。** 不妨选择投影 $\pi(x_1,x_2,x_3)=(x_1,x_2)$；一般正交投影只差一个保持距离的正交变换。对任意 $x,y\in\mathbb R^3$，
$$
\|\pi(x)-\pi(y)\|_2^2
=(x_1-y_1)^2+(x_2-y_2)^2
\leq\|x-y\|_2^2,
$$
开平方得 $1$ Lipschitz 性。三维单位开球在此投影下像为二维单位开圆盘，因为任意二维范数小于一的点可在第三坐标填零得到球内原像。若原球的 $\mathcal H^2$ 为零，由定理 67.1 得开圆盘的 $\mathcal H^2$ 为零；然而开圆盘包含非空二维小正方形，引理 67.2 保证其量正，矛盾。因此三维单位开球的 $\mathcal H^2$ 不为零。

</div>

<div data-mb-solution="ch67-ex04-answer" data-mb-for="ch67-ex04">

**解 67.4。** 普通区间的 Hausdorff 维数为一。雪花指数 $\alpha=1/3$，所以由定理 67.2，
$$
\dim_H^{d_{1/3}}[0,1]=1/(1/3)=3.
$$
两种度量产生相同拓扑，覆盖维数不变，仍为一。将区间分成 $N$ 个等长闭区间，每个普通直径为 $1/N$，在雪花度量下直径为 $(1/N)^{1/3}$。对应指数为三时，总代价等于
$$
N\big((1/N)^{1/3}\big)^3=N(1/N)=1.
$$
这与指数三的临界尺度行为相符。

</div>

<div data-mb-solution="ch67-ex05-answer" data-mb-for="ch67-ex05">

**解 67.5。** 平方根雪花度量中的半径 $r$ 开球与普通度量中的半径 $r^2$ 开球相同，因此两拓扑相同，集合恒等映射及其逆均连续，即为同胚。若普通区间到雪花区间的恒等映射 Lipschitz，则应存在 $L<\infty$ 使
$$
\sqrt{|x-y|}\leq L|x-y|
$$
对每对点成立。令 $x=0,y=1/k^2$（$k\geq1$），则有 $1/k\leq L/k^2$，即 $k\leq L$ 对任意 $k$ 成立，矛盾。因此不是 Lipschitz 映射。

进一步，普通度量下 Hausdorff 维数为一，平方根雪花度量下为二。若存在任意其他双 Lipschitz 双射，对两个方向应用定理 67.1 都不会增加维数，迫使两空间 Hausdorff 维数相等，与一和二不同矛盾。所以不存在任何双 Lipschitz 双射。

</div>

## 第六十八章

<div data-mb-solution="ch68-ex01-answer" data-mb-for="ch68-ex01">

**解 68.1。** 三个坐标比值给出
$$
1-z_0/q_0=-1/2,\qquad
1-z_1/q_1=0,\qquad
1-z_2/q_2=1/2.
$$
故 $\rho(z)=1/2$。于是
$$
R_q(z)=q+2(z-q)
=2z-q
=(2/3,1/3,0).
$$
三个坐标均非负且总和为一，末坐标为零，说明输出属于 $\Delta^2$ 的边界。这里第三坐标对应实现最大值的约束，正是沿射线第一次变为零的坐标。

</div>

<div data-mb-solution="ch68-ex02-answer" data-mb-for="ch68-ex02">

**解 68.2。** 因 $z$ 位于真面，至少一个原单纯形坐标 $z_i=0$。由于所有 $z_j\geq0$，每项 $1-z_j/q_j\leq1$，而该零坐标给出等号，因此 $\rho(z)=1$。代入式 (68.1) 得 $R_q(z)=q+(z-q)=z$。

若 $z$ 位于内部且 $z\ne q$，两点坐标和为一迫使存在某坐标 $z_i<q_i$，故最大值 $\rho(z)>0$。又由 $\rho(z)\geq1-z_j/q_j$ 对所有 $j$ 成立，可得各输出坐标非负；坐标和仍然为一，故输出仍位于同一单纯形。在实现最大值的坐标处输出恰等于零，而输入点内部各坐标均正，因此至少失去一个正坐标。整个运算仅使用同一单纯形的顶点坐标，并不加入任何单纯形之外的顶点。

</div>

<div data-mb-solution="ch68-ex03-answer" data-mb-for="ch68-ex03">

**解 68.3。** 标准三维单纯形相对内部包含一个三维仿射超平面中的相对开球。将该开球正交投影到其仿射平移空间内的一个二维子空间，像含二维开球，投影为 $1$ Lipschitz。由引理 67.2 与定理 67.1，相对内部的 $\mathcal H^2$ 不可能为零。因此若 $E$ 包含全部相对内部，单调性将推出 $\mathcal H^2(E)>0$，与假设矛盾。故可选 $q$ 在相对内部但不属于 $E$。

由于 $E$ 紧且避开 $q$，引理 68.2 保证 $R_q|_E$ 为 Lipschitz 映射。于是
$$
\mathcal H^2(R_q(E))
\leq L^2\mathcal H^2(E)=0
$$
对某个有限正 Lipschitz 常数 $L$ 成立。因此推出后的像集不仅位于单纯形边界，还保持零 $\mathcal H^2$ 量。

</div>

<div data-mb-solution="ch68-ex04-answer" data-mb-for="ch68-ex04">

**解 68.4。** 因 $\dim_H X=3/2<2$，按 Hausdorff 维数定义及指数变化性，有 $\mathcal H^2(X)=0$。定理 68.1 取 $n=1$，得 $\dim X\leq1$。若 $X$ 连通且至少两个点，零维判据说明 $\dim X$ 不可能为零：否则取两个不同点 $x,y$，利用开闭集基，在开邻域 $X\setminus\{y\}$ 中找含 $x$ 的开闭集 $U$；则 $U$ 和其补集均非空且开，构成不交开分割，与连通性矛盾。因此 $\dim X\geq1$，与上界合并恰为一。

</div>

<div data-mb-solution="ch68-ex05-answer" data-mb-for="ch68-ex05">

**解 68.5。** 定理 68.1 取 $n=0$，由 $\mathcal H^1(X)=0$ 得 $\dim X\leq0$。因 $X$ 非空，其覆盖维数按定义至少为零，所以 $\dim X=0$。由定理 59.1，此时存在开闭集构成的拓扑基，即对每个 $x\in X$ 和包含它的开邻域 $U$，都能找到开闭集 $V$ 满足 $x\in V\subseteq U$。

若 $X$ 连通而含两个不同点 $x,y$，选 $U=X\setminus\{y\}$，它为含 $x$ 的开集。开闭基给出 $x\in V\subseteq U$，因此 $x\in V$ 而 $y\notin V$。$V$ 与补集都是非空的开集，且不交、覆盖 $X$，与连通性矛盾。所以非空的 $X$ 只能含一个点。

</div>

## 第六十九章

<div data-mb-solution="ch69-ex01-answer" data-mb-for="ch69-ex01">

**解 69.1。** 对第一组选点，凸包中的任一点写为
$$
t(1,0)+(1-t)(0,1)=(t,1-t),\qquad 0\leq t\leq1.
$$
其两坐标之和始终为一，不能同时为零，故凸包不含零。原点与这两个选点形成非退化三角形，确实满足仿射无关条件。

第二组选点的凸包为
$$
t(1,0)+(1-t)(-1,0)=(2t-1,0).
$$
当 $t=1/2$ 时恰得零向量，因此包含原点。此时两选点与原点同在 $x$ 轴，三个点仿射相关，违反引理 69.1 的假设。正是这个退化情形使正权重凸组合有可能穿过零。

</div>

<div data-mb-solution="ch69-ex02-answer" data-mb-for="ch69-ex02">

**解 69.2。** 权重由覆盖成员产生，$\phi_j(x)>0$ 必有 $x\in V_j$。由于每点至多在 $n+1$ 个覆盖成员内，正权重个数至多 $n+1$，因此 $g(x)$ 落入至多 $n+1$ 个新顶点的凸包。

要确保这个凸包避开零，足以使包含固定零向量和这些顶点的点组仿射无关，于是最多需要 $n+2$ 个点的仿射无关性。在 $\mathbb R^{n+1}$ 中，一组仿射无关点最多有 $(n+1)+1=n+2$ 个，正好容纳这个要求。固定原点后按一般位置逐点扰动即可让每个如此大小的子集都满足无关性。这解释了定理 69.1 的目标维数 $n+1$。

</div>

<div data-mb-solution="ch69-ex03-answer" data-mb-for="ch69-ex03">

**解 69.3。** 当 $\chi(x)>0$ 时，按引理 69.2 的截断函数定义有 $\|f(x)\|_2>1/2$。而 $h=\chi f+(1-\chi)g$ 满足
$$
\|h(x)-f(x)\|_2=(1-\chi(x))\|g(x)-f(x)\|_2<1/5.
$$
因此
$$
\|h(x)\|_2\geq\|f(x)\|_2-\|h(x)-f(x)\|_2
>1/2-1/5=3/10.
$$
当 $\chi(x)=0$ 时，$h(x)=g(x)$；由假设 $g$ 无零点，所以这里也不取零。因此相对扰动在所有点都保持非零。

</div>

<div data-mb-solution="ch69-ex04-answer" data-mb-for="ch69-ex04">

**解 69.4。** 取
$$
U(t)=(\cos(\pi t),\sin(\pi t)),\qquad 0\leq t\leq1.
$$
它连续，且范数恒为一。两端点值分别为 $(1,0)$ 和 $(-1,0)$，满足给定条件。普通闭区间的覆盖维数为一，所以定理 69.2 取 $n=k=1$ 也保证存在这样的圆周值延拓。

若直接线性插值，则欧氏值映射为 $f(t)=(1-2t,0)$。当 $t=1/2$ 时，$f(t)=0$，因此不能定义归一化 $f(t)/\|f(t)\|_2$。上述半圆路径选择了绕开零点的方式，实现连续延拓。

</div>

<div data-mb-solution="ch69-ex05-answer" data-mb-for="ch69-ex05">

**解 69.5。** $[0,1]$ 维数为一，因此定理 69.2 用于 $S^1$ 时满足 $k=1\geq n=1$，端点闭集上的任意连续映射确实可以延拓。若 $u$ 取值于 $S^0=\{-1,1\}$，并在两端分别取 $-1,1$，假设存在连续延拓 $U:[0,1]\to S^0$。因为闭区间连通，其连续像也连通；但该像同时包含两个离散点，只能等于整个不连通的 $S^0$，矛盾。因此不存在延拓。这时目标球面的维数为零，低于源的覆盖维数一，不满足定理的 $k\geq n$ 条件，故没有反驳定理。

</div>

## 第七十章

<div data-mb-solution="ch70-ex01-answer" data-mb-for="ch70-ex01">

**解 70.1。** 令 $A=\{x:\|f(x)\|_2\geq1/10\}$。若该集非空，先将 $f/\|f\|_2$ 在 $A$ 上的球面值延拓为 $U:X\to S^n$；若为空，任选球面常值函数。定义
$$
g(x)=\max(1/10,\|f(x)\|_2)U(x).
$$
则对每一点，$\|g(x)\|_2\geq1/10$。在 $A$ 上延拓方向与原方向相同，且模未改变，因此 $g(x)=f(x)$。在 $X\setminus A$ 上，$\|g(x)\|_2=1/10$、$\|f(x)\|_2<1/10$，故两者之差范数小于 $1/5$。因此一致误差至多 $1/5$，例如严格小于 $21/100$。若利用差函数在紧空间中取得最大值，因每点差值均严格小于 $1/5$，也可得到严格小于 $1/5$ 的一致误差界。

</div>

<div data-mb-solution="ch70-ex02-answer" data-mb-for="ch70-ex02">

**解 70.2。** 写 $f=(a,b)$，其中 $a:X\to\mathbb R^2$ 为前两个坐标，$b:X\to\mathbb R^2$ 为后两个坐标。由 $E_1(X)$ 和命题 70.1，对每个 $\varepsilon>0$ 可选连续映射 $\widetilde a:X\to\mathbb R^2$，满足 $\widetilde a$ 无零点且 $\|\widetilde a-a\|_\infty<\varepsilon$。令 $\widetilde f=(\widetilde a,b)$，则整体四维向量处处非零，且
$$
\|\widetilde f-f\|_\infty=\|\widetilde a-a\|_\infty<\varepsilon.
$$
因此每个 $\mathbb R^4$ 值映射都可以被无零点映射一致逼近。任给闭集上的 $S^3$ 值连续映射，先逐坐标用 Tietze 延拓到 $\mathbb R^4$，再用上面得到的逼近性及引理 69.2 保持闭子集值进行无零点扰动，最后归一化得到 $S^3$ 值连续延拓。故 $E_3(X)$ 成立。

</div>

<div data-mb-solution="ch70-ex03-answer" data-mb-for="ch70-ex03">

**解 70.3。** 若 $x\in X_\sigma\cap X_\tau$，则 $h(x)\in\sigma\cap\tau$。两个不同的最高维单纯形之交若非空，就是它们的公共真面，因此 $h(x)\in\partial\sigma\cap\partial\tau$。这意味着 $x\in A_\sigma\cap A_\tau$。按照延拓的定义，两份延拓在各自 $A_\sigma,A_\tau$ 上均保持原值 $h$，所以在交集上一致。

同样，若 $x\in X_\sigma\cap h^{-1}(\operatorname{sk}_{d-1}N)$，则 $h(x)$ 位于 $\sigma$ 的一个真面上，故 $x\in A_\sigma$。该份延拓在此点仍取原值 $h(x)$，和低维骨架原像上的保留映射一致。这些分块均闭，数量有限，且覆盖 $X$；结合已经验证的交集一致性，有限闭集拼接引理保证新映射连续。

</div>

<div data-mb-solution="ch70-ex04-answer" data-mb-for="ch70-ex04">

**解 70.4。** 在闭集 $A\cup B$ 上定义 $u(a)=1$ 对 $a\in A$ 成立、$u(b)=-1$ 对 $b\in B$ 成立。由于两集合互不相交且各自闭，它们在并集中互为开补集，所以 $u:A\cup B\to S^0=\{-1,1\}$ 连续。由 $E_0(X)$ 有连续延拓 $U:X\to S^0$。令
$$
C=U^{-1}(\{1\}).
$$
目标单点 $\{1\}$ 在离散空间 $S^0$ 中开且闭，故 $C$ 在 $X$ 中也开闭。它包含 $A$，并与 $B$ 不交。

特别地给定含 $x$ 的开邻域 $W$，令 $A=\{x\}$、$B=X\setminus W$，二者闭且不交。所得开闭集满足 $x\in C\subseteq W$。因此每个开邻域内都能找到这样的开闭邻域，得到开闭局部基，且由定理 59.1 对非空紧空间覆盖维数为零。

</div>

<div data-mb-solution="ch70-ex05-answer" data-mb-for="ch70-ex05">

**解 70.5。** 对每个 $i=0,1$，利用紧度量空间的正规性和 Urysohn 引理，取连续函数 $f_i:X\to[-1,1]$，使 $f_i|_{A_i}=-1$、$f_i|_{B_i}=1$。若某集合为空，该项限制自然无须检验。令 $f=(f_0,f_1):X\to\mathbb R^2$。由于 $\dim X\leq1$，定理 69.1 可选无零点连续映射 $g=(g_0,g_1)$，满足 $\|g-f\|_\infty<1/2$。因此在 $A_i$ 上 $g_i(x)<-1/2<0$，在 $B_i$ 上 $g_i(x)>1/2>0$。

令
$$
L_i=\{x:g_i(x)=0\},\qquad
U_i=\{x:g_i(x)<0\},\qquad V_i=\{x:g_i(x)>0\}.
$$
则 $L_i$ 闭，$U_i,V_i$ 开、不交且并为 $X\setminus L_i$，并且分别包含 $A_i,B_i$，所以 $L_i$ 分隔各自闭集对。若某点同时属于 $L_0,L_1$，则 $g(x)=(0,0)$，与无零点性矛盾。因此 $L_0\cap L_1=\varnothing$，证毕。

</div>

## 第七十一章

<div data-mb-solution="ch71-ex01-answer" data-mb-for="ch71-ex01">

**解 71.1。** 由于完整三角面存在，上闭链必须满足
$$
c(0,1)+c(1,2)=c(0,2),
$$
故 $c(0,2)=2-1=1$。取 $b(0)=0,b(1)=2,b(2)=1$，则三个正向边值由差分给出
$$
(\delta b)(0,1)=2,\quad
(\delta b)(1,2)=-1,\quad
(\delta b)(0,2)=1.
$$
反向边由反对称性确定，自边为零，故 $c=\delta b$。这里三角面正是强制第三边读数等于前两边读数之和的拓扑数据。

</div>

<div data-mb-solution="ch71-ex02-answer" data-mb-for="ch71-ex02">

**解 71.2。** 原边值总和为 $2-1+3-4=0$，由命题 71.2 知它是上边缘。可取 $b(0)=0$，递推得 $b(1)=2,b(2)=1,b(3)=4$。最后一边从顶点三指向顶点零，差值 $b(0)-b(3)=-4$，满足要求。

改成最后一边 $-3$ 时，总读数为 $2-1+3-3=1$，非零。若它是上边缘，循环边的差分必须望远镜相消为零，这与计算矛盾。所以修改后的赋值不是上边缘，它代表整数一的上同调类。

</div>

<div data-mb-solution="ch71-ex03-answer" data-mb-for="ch71-ex03">

**解 71.3。** 若 $p(a)=p(b)=i$，则拉回读数 $(p^*c)(a,b)=c(i,i)=0$，其中零来自定向一阶上链对自边的约定。

若精三角面的两个顶点映到同一点，不妨记 $p(a)=p(b)=i$、$p(d)=j$。则 $(p^*c)(a,b)=0$，$(p^*c)(b,d)=c(i,j)$，$(p^*c)(a,d)=c(i,j)$，于是
$$
(p^*c)(a,b)+(p^*c)(b,d)
=0+c(i,j)=(p^*c)(a,d).
$$
其他两个顶点重合的情形通过重新排序及反对称性具有相同结论，三顶点都映到同一个时则所有项为零。因此允许精神经的边或面在粗神经中退化，不会破坏上闭链条件。

</div>

<div data-mb-solution="ch71-ex04-answer" data-mb-for="ch71-ex04">

**解 71.4。** 按 $j=0,\ldots,16$ 依次计算，
$$
(r_j)=(0,0,1,1,1,1,2,2,2,2,3,3,3,3,4,4,4).
$$
模四取粗下标时，$4$ 等于 $0$。只有四个细边发生粗下标前进：$j=1\to2$、$5\to6$、$9\to10$、$13\to14$，它们分别对应粗循环中的边 $0\to1,1\to2,2\to3,3\to0$。其余细边两端映到同一粗顶点，故读数零。因此细环拉回读数之和恰为四条粗正向边的读数之和，即 $I_{16}(p^*c)=I_4(c)$，而不会因有十六条细边变成原和的四倍。

</div>

<div data-mb-solution="ch71-ex05-answer" data-mb-for="ch71-ex05">

**解 71.5。** 取全部单点构成的有限开覆盖 $\mathcal S=\{\{x\}:x\in X\}$。每一单点包含于任何给定覆盖的某个成员，所以 $\mathcal S$ 细化任意有限开覆盖。其神经只有顶点，没有不同顶点之间的边，故一阶上链群和一阶上同调群都是零。单元素覆盖族 $\{\mathcal S\}$ 因此余终，根据命题 71.1，整个直接极限群就是零群。这里使用的关键是单点覆盖能细化所有其他覆盖；如果任取的一份覆盖神经恰好无一阶上同调，却并非余终族，就不能仅据此确定全部 Čech 上同调群。

</div>

## 第七十二章

<div data-mb-solution="ch72-ex01-answer" data-mb-for="ch72-ex01">

**解 72.1。** 对任意非空有限下标组 $J$，原像的交为交集的原像：
$$
\bigcap_{j\in J}f^{-1}(U_j)
=f^{-1}\left(\bigcap_{j\in J}U_j\right).
$$
若 $f$ 满射，右边非空当且仅当括号内非空。因此两个覆盖的所有非空单纯形完全一致。

若不满射，取离散空间 $Y=\{a,b,c\}$、$X=\{a,c\}$，令 $f:X\hookrightarrow Y$ 为包含映射。目标覆盖取 $U_1=\{a,b\}$、$U_2=\{b,c\}$，二者交于 $\{b\}$，其神经包含连接两个顶点的边。拉回覆盖的成员成为 $\{a\}$、$\{c\}$，不交，故神经失去原来的那条边。这样就明确展示了缺失公共交点为何会改变原像覆盖的神经。

</div>

<div data-mb-solution="ch72-ex02-answer" data-mb-for="ch72-ex02">

**解 72.2。** 取 $N=\max(k,\ell)$（或任意更大的整数）。因逆极限上的投影满足 $\pi_k=p_k^N\circ\pi_N$、$\pi_\ell=p_\ell^N\circ\pi_N$，所以原像覆盖满足
$$
\pi_k^{-1}(\mathcal U)
=\pi_N^{-1}((p_k^N)^{-1}\mathcal U),\qquad
\pi_\ell^{-1}(\mathcal V)
=\pi_N^{-1}((p_\ell^N)^{-1}\mathcal V).
$$
在第 $N$ 阶段，两个连接映射的原像族均是覆盖。取全部非空的交集
$$
(p_k^N)^{-1}(U_i)\cap(p_\ell^N)^{-1}(V_j)
$$
便得第 $N$ 阶段的有限开共同细化。再按 $\pi_N$ 回拉到逆极限，就同时细化了所给两份阶段原像覆盖。满射性保证阶段覆盖神经按原下标回拉时没有额外丢失信息。

</div>

<div data-mb-solution="ch72-ex03-answer" data-mb-for="ch72-ex03">

**解 72.3。** 给定 $r_j=\lfloor j/4+1/2\rfloor$，有
$$
r_0=0,\qquad r_{48}=\lfloor12+1/2\rfloor=12.
$$
因此 $r_M-r_0=12$。相邻差只为零或一，所以正向前进步数恰为十二。粗边环有四条边，每前进四步完成一圈，因此总共绕三圈。每条不前进的细边映到粗顶点本身，贡献零；其他边依次经过全部粗正向边三遍。所以拉回后的总读数为 $3\cdot(-2)=-6$，与幂次三乘原整数读数一致。

</div>

<div data-mb-solution="ch72-ex04-answer" data-mb-for="ch72-ex04">

**解 72.4。** 直接极限中第 $k$ 阶段整数 $a$ 对应 $a/5^{k-1}$。因此三个代表依次为
$$
3/5,\qquad15/25=3/5,\qquad -25/125=-1/5.
$$
前两个代表相等。它们甚至已在第 $3$ 阶段相等，因为第 $2$ 阶段的 $3$ 乘五即得 $15$。所求第一与第三元素之和等于
$$
3/5-1/5=2/5.
$$
也可将二者共同提升到第 $4$ 阶段，第 $2$ 阶段的整数 $3$ 此时变为 $75$，加上第三个整数 $-25$ 得 $50$，按第 $4$ 阶段映为 $50/125=2/5$，与前面的分数计算相同。

</div>

<div data-mb-solution="ch72-ex05-answer" data-mb-for="ch72-ex05">

**解 72.5。** 每个非空有限离散阶段 $X_k$ 的单点覆盖为余终覆盖，其神经只有顶点、没有边，故由上一章练习 71.5 的论证，$\check H^1(X_k;\mathbb Z)=0$。有限阶段紧 Hausdorff，且所有连接映射满射，定理 72.1 适用，得到
$$
\check H^1(X;\mathbb Z)
\cong\varinjlim_k\check H^1(X_k;\mathbb Z)
=\varinjlim_k0=0.
$$
即使逆极限的点集不可数或其协调序列非常多，也不必逐点分析。全部有限开覆盖读数都能通过阶段原像覆盖表示，而每个阶段上的一阶读数已经为零，所以直接极限仍然为零。

</div>

## 第七十三章

<div data-mb-solution="ch73-ex01-answer" data-mb-for="ch73-ex01">

**解 73.1。** 因 $P(a(x))=P(b(x))$，对任一点 $x\in U$ 都有 $b(x)-a(x)\in\mathbb Z$。对任意 $x,y\in U$，短值域条件给
$$
|(b(x)-a(x))-(b(y)-a(y))|
\leq |b(x)-b(y)|+|a(x)-a(y)|<1/2.
$$
左侧是一个整数的绝对值，因此只能等于零。故所有点的整数差一致，即使 $U$ 有多个不连通分支也不影响结果。这里常值性来自全值域振荡受到控制，而不是来自连通集上连续整数函数常值。如果 $U$ 为空，则没有重叠边需要确定差值。

</div>

<div data-mb-solution="ch73-ex02-answer" data-mb-for="ch73-ex02">

**解 73.2。** 定义
$$
H(x,t)=P((1-t)h(x)).
$$
实数乘法、函数 $h$ 和圆周商映射均连续，所以 $H$ 连续。在 $t=0$ 它等于 $f$，在 $t=1$ 它恒等于 $P(0)$，故 $f$ 零同伦。

因为 $h$ 是全局实提升，可以在有限开覆盖的各成员中限制 $h$，并让每个限制的振荡小于 $1/4$。任意两个这样的局部提升在重叠上都等于同一个 $h$，故 $c_f(i,j)=0$ 对所有边成立，得到 $\Theta(f)=0$。这也直接验证命题 73.2 的正向零类判据。

</div>

<div data-mb-solution="ch73-ex03-answer" data-mb-for="ch73-ex03">

**解 73.3。** 差映射为 $g(t)-f(t)=[-3t]$，因此全局实提升可取 $h(t)=-3t$。令同伦参数为 $s$，定义
$$
H(t,s)=[2t-3st].
$$
它作为连续实函数与圆周商映射的复合而连续。在 $s=0$ 处为 $[2t]=f(t)$，在 $s=1$ 处为 $[-t]=g(t)$，构成普通同伦。原两端点圆周值均为零，但此处没有要求同伦过程中一直固定两端值；例如 $H(1,s)=[-3s]$ 随参数变化。如果将两端识别成同一个点而改成圆周定义域，或要求保持端点固定的相对同伦，绕数会成为额外限制。本题使用的是普通闭区间及不固定边界的同伦，所以不构成阻碍。

</div>

<div data-mb-solution="ch73-ex04-answer" data-mb-for="ch73-ex04">

**解 73.4。** 三开集有共同交，因此三角关系成立：$c(1,3)=c(1,2)+c(2,3)=2-1=1$。反向上链值分别为 $c(2,1)=-2,c(3,1)=-1,c(3,2)=1$，自边为零。按公式得
$$
\begin{aligned}
a_1&=\tfrac14\cdot0+\tfrac12\cdot(-2)+\tfrac14\cdot(-1)=-5/4,\\
a_2&=\tfrac14\cdot2+\tfrac12\cdot0+\tfrac14\cdot1=3/4,\\
a_3&=\tfrac14\cdot1+\tfrac12\cdot(-1)+\tfrac14\cdot0=-1/4.
\end{aligned}
$$
于是
$$
a_2-a_1=2,\qquad a_3-a_2=-1,\qquad a_3-a_1=1.
$$
恰好得到原上链的三个整数读数。三份实值提升虽不同，但由于差为整数，它们在圆周上的类相同，均为 $[3/4]$。

</div>

<div data-mb-solution="ch73-ex05-answer" data-mb-for="ch73-ex05">

**解 73.5。** 在每个细覆盖成员 $V_j$ 上令 $h_j=a_{p(j)}-b(j)$。给定任意非空重叠 $V_j\cap V_k$，
$$
h_k-h_j=(a_{p(k)}-a_{p(j)})-(b(k)-b(j))=0.
$$
因此可定义 $h:X\to\mathbb R$，在每个 $V_j$ 上等于 $h_j$。重叠一致保证无歧义；各 $h_j$ 连续，且这些成员为开覆盖，所以拼接函数连续。由于 $b(j)$ 为整数，$P(h_j)=P(a_{p(j)})=f|_{V_j}$，故 $P(h)=f$。

最后用 $H(x,t)=P((1-t)h(x))$ 给出从 $f$ 到常值零的同伦。这直接证明零上同调类的圆周映射必零同伦，且指出负责消除各局部整数差的正是上边缘中的顶点整数修正。

</div>

## 第七十四章

<div data-mb-solution="ch74-ex01-answer" data-mb-for="ch74-ex01">

**解 74.1。** 沿三个圆各从公共点出发的参数 $c_j(t)$，定义
$$
f(c_1(t))=[2t],\qquad
f(c_2(t))=[-t],\qquad
f(c_3(t))=[0].
$$
在每一圆中参数 $t=0$ 与 $t=1$ 表示同一点 $o$，两端对应的圆周值分别为 $[0]=[2]=[-1]$，均为零。因各成员为闭的有限个圆，局部函数在公共点一致，故由有限闭集拼接得到连续全局函数。三个对应区间实提升 $2t,-t,0$ 的端点差为 $2,-1,0$，即所需度数。

</div>

<div data-mb-solution="ch74-ex02-answer" data-mb-for="ch74-ex02">

**解 74.2。** 因 $x$ 属于第四圆且不是公共点，在前三个有限阶段时第四圆被塌缩，故投影值为 $o$；从第四阶段起每个回缩都保持 $x$ 不变。因此前七个坐标为
$$
(o,o,o,x,x,x,x).
$$
对任意相容序列若 $x_4=x$，则 $p_4$ 只将新增第五圆送到 $o$，所以 $x\ne o$ 的唯一原像为 $x$ 自身。故 $x_5=x$。按同样理由递推得到所有 $x_{k}=x$ 对 $k\geq4$ 成立。前三个坐标则按兼容性被前几个连接映射完全确定。此例说明有限花束逆极限中不会额外产生从某个非公共点不断换到新圆的相容点。

</div>

<div data-mb-solution="ch74-ex03-answer" data-mb-for="ch74-ex03">

**解 74.3。** 第 $2$ 阶段向量 $(1,-2)$ 对应无限序列 $(1,-2,0,0,\ldots)$；第 $4$ 阶段向量 $(0,3,0,5)$ 对应 $(0,3,0,5,0,\ldots)$。它们之和逐坐标为
$$
(1,1,0,5,0,\ldots).
$$
这也可直接在第四阶段计算：先通过两次连接同态对第一向量补两个零，得 $(1,-2,0,0)$，再加上 $(0,3,0,5)$ 得 $(1,1,0,5)$。补零后与以上无限序列一致，因此直接极限运算和有限支撑整数序列的通常加法相容。

</div>

<div data-mb-solution="ch74-ex04-answer" data-mb-for="ch74-ex04">

**解 74.4。** 因 $b_1=1,b_2=4,b_3=9$，式 (74.5) 给
$$
\sum_{j=1}^{3}a_jb_j=2\cdot1-1\cdot4+4\cdot9
=2-4+36=34.
$$
对 $j>3$，虽然 $b_j=j^2$ 均为非零且无界，但 $a_j=0$，所以所有相应配对项都为零。这不是需要判别绝对收敛的真正无穷级数，而是有限和。因此即使闭道路绕行无限多个圆，给定的有限支撑 Čech 类仍只读取有限阶段的整数信息，读数定义无歧义。

</div>

<div data-mb-solution="ch74-ex05-answer" data-mb-for="ch74-ex05">

**解 74.5。** 取代表 $\alpha$ 的圆周值映射 $h:E\to S^1$，并令 $\eta$ 为目标圆周的奇异一阶上同调生成元。考虑第 $j$ 个圆的包含映射 $i_j:C_j\hookrightarrow E$。由上同调拉回与复合相容，
$$
i_j^*(h^*\eta)=(h\circ i_j)^*\eta.
$$
而 $h\circ i_j$ 的度数按题设为 $3$，故右侧为 $C_j$ 的一阶奇异上同调群中生成元的三倍，不等于零。若 $h^*\eta$ 在 $E$ 中本来是零类，其任何限制的拉回都必为零，与刚才计算矛盾。因此 $h^*\eta$ 非零。

任意非零有限支撑序列至少在某个坐标非零，同一限制论证可用于它，所以从 Čech 类到奇异一阶上同调的群同态核为零。这建立了单射，但没有说明每个奇异一阶上同调类都能由圆周函数拉回生成元得到；满射需要对所有目标类作进一步构造或代数分析，不能仅由核为零推出。

</div>

## 第七十五章

<div data-mb-solution="ch75-ex01-answer" data-mb-for="ch75-ex01">

**解 75.1。** 按交替边界公式，
$$
\partial[v_0,v_1,v_2]=[v_1,v_2]-[v_0,v_2]+[v_0,v_1].
$$
再对各条边求边界得
$$
\begin{aligned}
\partial^2[v_0,v_1,v_2]
&=[v_2]-[v_1]-[v_2]+[v_0]+[v_1]-[v_0]\\
&=0.
\end{aligned}
$$
每个原顶点恰出现两次，且符号相反，故相消。这是一般 $\partial^2=0$ 在二维上的具体表现：删除两个原顶点的两种顺序产生相同的最终面，但符号相反。

</div>

<div data-mb-solution="ch75-ex02-answer" data-mb-for="ch75-ex02">

**解 75.2。** 对零维链，棱柱公式只有一项
$$
D_0[v]=[p(v),q(v)].
$$
其边界为 $[q(v)]-[p(v)]$。因为 $\partial[v]=0$ 且 $D_{-1}=0$，所以
$$
(\partial D_0+D_{-1}\partial)[v]=[q(v)]-[p(v)]
=(q_\#-p_\#)[v].
$$
若 $p(v)=q(v)$，棱柱边退化为零，而两个顶点链的差也为零，所以仍然成立。

</div>

<div data-mb-solution="ch75-ex03-answer" data-mb-for="ch75-ex03">

**解 75.3。** 简记 $p(v_i)=p_i,q(v_i)=q_i$，则
$$
D_1[v_0,v_1]=[p_0,q_0,q_1]-[p_0,p_1,q_1].
$$
边界为
$$
\begin{aligned}
\partial D_1[v_0,v_1]
&=[q_0,q_1]-[p_0,q_1]+[p_0,q_0]\\
&\quad-[p_1,q_1]+[p_0,q_1]-[p_0,p_1]\\
&=[q_0,q_1]-[p_0,p_1]+[p_0,q_0]-[p_1,q_1].
\end{aligned}
$$
其中对角边 $[p_0,q_1]$ 已抵消。另一方面
$$
D_0\partial[v_0,v_1]=[p_1,q_1]-[p_0,q_0].
$$
相加后两条竖边也抵消，剩下 $[q_0,q_1]-[p_0,p_1]$，即 $(q_\#-p_\#)[v_0,v_1]$。若部分顶点重复，退化链的零约定及边的反对称性仍保持这份等式。

</div>

<div data-mb-solution="ch75-ex04-answer" data-mb-for="ch75-ex04">

**解 75.4。** 若 $\dim X\leq2$，定理 75.2 取 $r=3$，立即得 $\check H^3(X;\mathbb Z)=0$，与假设矛盾，所以 $\dim X\geq3$。

具体来看，假设维数不超过二，则任意 Čech 三阶类可先在某个有限覆盖 $\mathcal U$ 上表示。即使它的神经本来有任意多的高维单纯形，也可以利用维数条件得到重数最多三的有限开细化 $\mathcal V$。新神经没有三维单纯形，其三阶上链群为零。原三阶类拉回此细化必变为零，从而它在直接极限中本来就是零类。故整个消失证明并不限制最初代表所在的覆盖，只使用能够进一步细化的性质。

</div>

<div data-mb-solution="ch75-ex05-answer" data-mb-for="ch75-ex05">

**解 75.5。** 若 $X$ 为非空紧零维空间，$\dim X=0$。对任意正整数 $r$，定理 75.2 给出 $\check H^r(X;\mathbb Z)=0$。直接用其证明：每个有限开覆盖都有重数一的有限开细化，即一个无重叠的有限开闭分割；这个细化的神经只有离散顶点，不含任何正维单纯形。所以用任意系数群 $G$ 作对偶上链，所有正次上链群均为零。任意代表在此细化变为零，所以所有正次 Čech 群 $\check H^r(X;G)$ 也为零。特别是 $G$ 为有限循环群时，论证不改变。

</div>

## 第七十六章

<div data-mb-solution="ch76-ex01-answer" data-mb-for="ch76-ex01">

**解 76.1。** 对完整二维三角形，三个顶点的开星有公共点，即三角形重心，因此神经中不仅有三个顶点及三条边，还有填满这三条边的二维面。由命题 76.1，它与整个二维单纯形相同。因为完整三角形可缩，其奇异一阶上同调为零，利用定理 76.1 得 Čech 一阶上同调也为零。

对只含三条边的边界复形，相邻两个顶点的开星相交，因为相应边的内部有点的两个坐标都正；但不存在三个坐标同时为正的边界点，因此三重交为空。其神经只有三边环而无二维面。这个边界同胚于圆周，故奇异及 Čech 一阶上同调均为 $\mathbb Z$。神经中的二维面是否存在，正区别了完整三角形和其边界的绕圈类。

</div>

<div data-mb-solution="ch76-ex02-answer" data-mb-for="ch76-ex02">

**解 76.2。** 若 $x$ 在新顶点 $b$ 的开星中，则在包含它的新单纯形内，$b$ 的重心系数 $\lambda_b'(x)>0$。由于 $b=(v_0+v_1)/2$，把新顶点重心表达改写为旧顶点重心表达时，$b$ 的贡献分别为 $\lambda_b'(x)/2$ 到 $v_0,v_1$。其他新顶点的贡献均非负，所以原重心坐标满足
$$
\lambda_{v_0}(x)\geq\lambda_b'(x)/2>0,\qquad
\lambda_{v_1}(x)\geq\lambda_b'(x)/2>0.
$$
因此 $x$ 同时属于原来的两个开星。新开星包含于二者交，因而细化选择 $p(b)=v_0$ 或 $p(b)=v_1$ 均合法。由第七十五章定理 75.1，两种选择在上同调上给出同一个细化映射。

</div>

<div data-mb-solution="ch76-ex03-answer" data-mb-for="ch76-ex03">

**解 76.3。** 普通球面 $S^2$ 同胚于三维单纯形的边界，所以为有限多面体。其整数奇异二阶上同调群为 $\mathbb Z$，由标准球面的胞腔计算得到：有一个零维胞腔和一个二维胞腔，相应上链微分为零。因此定理 76.1 给 $\check H^2(S^2;\mathbb Z)\cong\mathbb Z$。

闭二球同胚于闭正方形，是可缩有限多面体，因此其正次数奇异上同调全部为零，尤其二阶群为零；比较定理得相应 Čech 群也为零。尽管高次群读数不同，第六十二章已经证明 $\dim S^2=2=\dim B^2$。因此覆盖维数可以相同而绝对上同调不同，同时高次绝对上同调全消失也不意味着覆盖维数为零。

</div>

<div data-mb-solution="ch76-ex04-answer" data-mb-for="ch76-ex04">

**解 76.4。** 对 $d=2$，阶段环面上整数上同调在零阶为 $\mathbb Z$，一阶为 $\mathbb Z^2$，二阶为 $\mathbb Z$，三阶为零。平方映射在一阶对两个基元各乘 $2$，在二阶对其杯积乘 $2^2=4$，零阶恒等。故直接极限给出
$$
\check H^0=\mathbb Z,\quad
\check H^1=\mathbb Z[1/2]^2,\quad
\check H^2=\mathbb Z[1/4]=\mathbb Z[1/2],\quad
\check H^3=0.
$$
最后一个局部化等式因为任意 $a/2^j$ 都可以扩大分母到一个偶数指数，如 $2\ell\geq j$ 时写作 $a2^{2\ell-j}/4^\ell$；反过来 $a/4^\ell=a/2^{2\ell}$ 显然属于 $\mathbb Z[1/2]$。所以乘四和乘二的直接极限使用相同的分母局部化群，虽然阶段映射并不相同。

</div>

<div data-mb-solution="ch76-ex05-answer" data-mb-for="ch76-ex05">

**解 76.5。** 三维环面的第 $1,2,3$ 阶整数上同调群分别为 $\mathbb Z^3,\mathbb Z^3,\mathbb Z$。对幂次 $q=3$ 的连接映射，拉回乘数分别为 $3,9,27$。因此满射逆极限相容性和式 (76.6) 给出
$$
\check H^1=\mathbb Z[1/3]^3,\quad
\check H^2=\mathbb Z[1/3]^3,\quad
\check H^3=\mathbb Z[1/3].
$$
其中 $\mathbb Z[1/3^r]=\mathbb Z[1/3]$ 对正整数 $r$ 成立，故三个次数采用同一分母局部化。

第三阶群非零，所以定理 75.2 的消失上界反面给出 $\dim X\geq3$。每个阶段三维环面覆盖维数为三，第六十六章的逆极限维数上界给 $\dim X\leq3$。两者结合即得 $\dim X=3$，不需要直接在极限空间中寻找普通三维球的闭嵌入。

</div>

## 第七十七章

<div data-mb-solution="ch77-ex01-answer" data-mb-for="ch77-ex01">

**解 77.1。** 令两个覆盖成员顶点分别为 $v_0,v_1$。二者相交于 $(2/5,3/5)$，故整个区间的神经 $N_X$ 含两顶点及一条边 $[v_0,v_1]$。限制到 $A=\{0,1\}$ 时，两成员分别只含一端点，交集为空，所以 $N_A$ 仅含两顶点。

相对零阶上链必须在这两个边界顶点上都取零，因此 $C^0(N_X,N_A)=0$。唯一一条边不属于 $N_A$，相对一阶上链可在其上任意取整数，所以 $C^1(N_X,N_A)\cong\mathbb Z$。二阶及以上无单纯形，所以所有高次相对上链群均为零。相对微分从零群到一阶群以及从一阶群到零群均为零，于是
$$
H^1(N_X,N_A;\mathbb Z)\cong\mathbb Z.
$$

</div>

<div data-mb-solution="ch77-ex02-answer" data-mb-for="ch77-ex02">

**解 77.2。** 设边的方向为 $v_0\to v_1$。边界上的零阶上链为 $c(v_0)=2,c(v_1)=-3$，因边界复形没有边，所以它是上闭链。整个边神经没有其他顶点，因此普通零阶延拓 $\widetilde c$ 正好使用这两个值。它的上边界在唯一有向边上的取值为
$$
(\delta\widetilde c)(v_0,v_1)
=\widetilde c(v_1)-\widetilde c(v_0)=-3-2=-5.
$$
由练习 77.1，相对一阶上同调为 $\mathbb Z$，并且没有非零相对上边缘，所以连接映射代表的类恰为整数 $-5$，非零。按命题 77.1，原边界零阶类不能来自整个边神经的零阶上同调。也可直接看出：边神经上的零阶上闭链要求边两端值相同，而给定两个值不同。

</div>

<div data-mb-solution="ch77-ex03-answer" data-mb-for="ch77-ex03">

**解 77.3。** 完整三角形的三个顶点和三条边均属于边界复形 $L$，所以相对零阶和一阶上链必须在所有这些基元素上取零，即
$$
C^0(K,L)=0,\qquad C^1(K,L)=0.
$$
唯一二维单纯形不属于 $L$，故 $C^2(K,L)\cong\mathbb Z$，更高次群为零。相对微分到二阶群及从二阶群出去都为零，故
$$
H^2(K,L;\mathbb Z)\cong\mathbb Z,
$$
其他次数的相对群为零。

绝对复形中虽然也只有一个二维基单纯形，但是绝对一阶上链群并不为零。例如只在一条按方向的边上赋值一、其他边为零的一阶上链，其上边界在二维单纯形上可取一（符号依方向而定），所以所有整数二维上链都是上边缘，绝对二阶群为零。相对条件迫使这一阶上链在边界上取零，因而不能再用它消去顶层二维类。这就是两群不同的原因。

</div>

<div data-mb-solution="ch77-ex04-answer" data-mb-for="ch77-ex04">

**解 77.4。** 设相对开覆盖为 $V_1,\ldots,V_r$。按子空间拓扑定义，对每个 $V_i$ 存在 $X$ 中的开集 $O_i$ 使 $O_i\cap A=V_i$。因为 $A$ 闭，其补集 $X\setminus A$ 也开。因此
$$
\mathcal U=\{O_1,\ldots,O_r,X\setminus A\}
$$
为 $X$ 的有限开覆盖：$A$ 中各点被 $O_i$ 覆盖，其他点被补集覆盖。限制到 $A$ 后，最后一个成员成为空集，其余成员恰为预先给定的 $V_i$。删除空集即得到所需覆盖。

闭性用于保证补集是开集，从而添加它不会破坏开覆盖条件。如果 $A$ 不闭，其补集未必开，不能直接进行这一步；这就是本章限定闭子空间的一个原因。

</div>

<div data-mb-solution="ch77-ex05-answer" data-mb-for="ch77-ex05">

**解 77.5。** 设所给 $Q$ 类由某个阶段 $i$ 中的元素 $q_i$ 表示。它在总极限的 $R$ 中为零，按有向直接极限的定义，存在足够后的阶段 $j$，使 $q_i$ 的阶段转移 $q_j$ 在第 $j$ 阶段送到 $R$ 后已经为零。这里用到了阶段箭头与 $Q\to R$ 相容。

在第 $j$ 阶段正合，$\ker(Q_j\to R_j)=\operatorname{im}(P_j\to Q_j)$，所以存在 $p_j\in P_j$ 使其像等于 $q_j$。令 $p$ 为 $p_j$ 在总极限中的类，则其送到总极限 $Q$ 中的像就是 $q_j$ 的类，等于原 $q_i$ 的类。因此总极限中 $Q$ 后面箭头的核包含在前面箭头的像中。相邻映射复合为零在各阶段成立，所以直接极限也成立，得到反向包含。这证明直接极限中的正合性。

</div>

## 第七十八章

<div data-mb-solution="ch78-ex01-answer" data-mb-for="ch78-ex01">

**解 78.1。** 闭区间可缩，所以 $\check H^0(B^1)=\mathbb Z$、$\check H^1(B^1)=0$。两端点构成的离散空间有 $\check H^0(S^0)=\mathbb Z^2$。相关相对长正合列为
$$
0\to\check H^0(B^1,S^0)\to
\mathbb Z\xrightarrow{a\mapsto(a,a)}\mathbb Z^2
\xrightarrow{\Delta}\check H^1(B^1,S^0)\to0.
$$
由于对角嵌入单射，相对零阶群为零；而相对一阶群同构于该对角子群的商，即
$$
\check H^1(B^1,S^0)\cong\mathbb Z^2/\{(a,a):a\in\mathbb Z\}.
$$
差值同态 $(u,v)\mapsto v-u$ 的核正是对角子群，且满射到 $\mathbb Z$。故商群同构于 $\mathbb Z$；按从左到右的方向取边界类 $(0,1)$，其差值为一，连接像就是相对一阶群的一个生成元。

</div>

<div data-mb-solution="ch78-ex02-answer" data-mb-for="ch78-ex02">

**解 78.2。** 闭三球可缩，绝对零阶群为 $\mathbb Z$，正次数群均为零。边界 $S^2$ 的零阶群为 $\mathbb Z$、二阶群为 $\mathbb Z$，其他正次数群为零。零阶限制为恒等的常值类同构，因此相对零阶及相对一阶群均为零。

在次数二，因 $\check H^1(S^2)=0$ 且 $\check H^2(B^3)=0$，长正合列给出相对二阶群为零。在次数三，相关部分为
$$
0=\check H^2(B^3)\longrightarrow
\check H^2(S^2)=\mathbb Z
\xrightarrow{\Delta}\check H^3(B^3,S^2)
\longrightarrow\check H^3(B^3)=0.
$$
所以相对三阶群为 $\mathbb Z$，且 $\Delta$ 为同构。次数四时，边界三阶群和闭球四阶群均为零，故相对四阶群也为零。综上，只有所列的相对三阶群非零，正是边界二阶生成元通过连接映射升一次数得到顶层相对类。

</div>

<div data-mb-solution="ch78-ex03-answer" data-mb-for="ch78-ex03">

**解 78.3。** 给定由原覆盖 $\mathcal U$ 神经对上的某个相对三阶上闭链表示的 Čech 类。即使原神经有四维单纯形，只要 $\dim X\leq2$，就可选有限开细化 $\mathcal V$，使覆盖重数不超过三。于是精覆盖整个 $X$ 的神经中任意单纯形顶点数不超过三，单纯维数至多二。故
$$
C^3(N_X(\mathcal V))=0,\qquad
C^3(N_X(\mathcal V),N_A(\mathcal V))=0.
$$
于是该精覆盖的相对三阶上同调群为零，原代表沿相对细化拉回必成为零类。直接极限的相等判据说明原代表已经在相对 Čech 群中为零。这个论证只需存在足够低重数的细化，并不要求原表示所在神经维数低。

</div>

<div data-mb-solution="ch78-ex04-answer" data-mb-for="ch78-ex04">

**解 78.4。** 记 $\eta$ 为 $S^1$ 一阶 Čech 群的正向生成元。根据第七十二章的幂映射计算，$u^*\eta=3\eta$。对空间对 $(B^2,S^1)$，定理 78.2 的长正合列说明连接同态
$$
\Delta:\check H^1(S^1;\mathbb Z)
\longrightarrow\check H^2(B^2,S^1;\mathbb Z)
$$
为同构。取 $\omega=\Delta\eta$ 作为相对二阶生成元，则连接障碍为
$$
\Delta(u^*\eta)=3\Delta\eta=3\omega.
$$
该类在整数群中非零，其整数系数为三（相对于所选的连接生成元）。由命题 78.1，$u$ 不能延拓为从闭圆盘到圆周的连续映射。

</div>

<div data-mb-solution="ch78-ex05-answer" data-mb-for="ch78-ex05">

**解 78.5。** 对 $n\geq1$，记 $Q=[0,1]^n$。首先用各坐标的仿射变换将其送到 $[-1,1]^n$，这同胚保持边界。第六十二章的径向映射将最大范数不超过一的立方体送到欧氏范数不超过一的闭球，并满足输出欧氏范数恰为输入最大范数，所以把最大范数等于一的立方体边界送到欧氏范数等于一的球面。由此得到空间对同胚
$$
(Q,\partial Q)\cong(B^n,S^{n-1}).
$$
利用定理 78.2，$\check H^n(Q,\partial Q)\cong\mathbb Z$ 非零。因此由定理 78.3，覆盖维数不能小于 $n$。另一方面第六十二章的有限三角剖分给 $\dim Q\leq n$，两者合并得精确维数 $n$。若 $n=0$，$Q$ 只是一个点，其维数直接为零。

绝对情形中 $Q$ 可缩，故所有正次数绝对 Čech 群均为零，不能用“某个正次数绝对群非零”的方式给出同样的下界。引入边界子空间后的最高次相对群才保留了这里所需的非零拓扑信息。

</div>

## 第七十九章

<div data-mb-solution="ch79-ex01-answer" data-mb-for="ch79-ex01">

**解 79.1。** 设 $X=B^3$ 为普通三维闭球，定义收缩同伦 $F(x,t)=(1-t)x$，其在零时刻为恒等映射、在一时刻为常值映射 $k(x)=0$，且始终落在闭球内。由定理 79.1，二者在 Čech 上同调中诱导相同映射。

常值映射可分解为 $X\to\{0\}\hookrightarrow X$。单点的单点开覆盖神经只有一个顶点且无正维单纯形，因此每个正次数的可能代表经过该覆盖细化后均成为零，故单点的所有正次数 Čech 群为零。于是 $k^*$ 在正次数为零同态。又恒等映射的拉回为恒等同态，因此 $X$ 的每个正次数群的恒等同态都等于零同态。只有零群满足这一性质，故闭三球的全部正次数 Čech 群均为零。

</div>

<div data-mb-solution="ch79-ex02-answer" data-mb-for="ch79-ex02">

**解 79.2。** 在 $A=[-1,0]$ 上，
$$
U_1\cap A=[-1,0),\qquad
U_2\cap A=(-1/2,0].
$$
两者交为 $(-1/2,0)$，非空。因此 $N_A$ 含顶点 $1,2$ 及连接二者的边。在 $B=[0,1]$ 上同理有 $U_1\cap B=(0,1]$、$U_2\cap B=[0,1/2)$，交为 $(0,1/2)$，非空，所以 $N_B$ 也含这两顶点及其边。故 $I(\mathcal U)=N_A\cap N_B$ 仍为完整的一条边。

而 $C=A\cap B=\{0\}$，$U_1$ 不含零，$U_2$ 含零，因此 $N_C$ 只有顶点 $2$，没有顶点 $1$ 或边 $\{1,2\}$。所以该例确实有 $N_C\subsetneq I(\mathcal U)$。这说明不能直接把单次覆盖下的交神经当成真正交空间的神经，必须使用细化后的极限认同。

</div>

<div data-mb-solution="ch79-ex03-answer" data-mb-for="ch79-ex03">

**解 79.3。** 函数 $d(a,b)$ 在紧空间 $A\times B$ 上连续，且因两集合不交而处处严格为正，故取得正最小值 $d_0>0$。取有限个半径 $h<d_0/2$ 的开球覆盖 $X$（由紧性抽取有限子覆盖）。这些开球中任一个的直径至多 $2h<d_0$。若某球同时遇到 $A,B$，从两交处分别选点，就会得到一对距离小于 $d_0$ 的跨集合点，矛盾。

因此没有任何细覆盖成员同时遇到 $A,B$。相应的 $N_A,N_B$ 没有共同顶点，自然也没有任何共同非空单纯形，即 $I(\mathcal V)$ 为空。若还指定了一份原覆盖，可另要求 $h$ 足够小，使其直径小于 Lebesgue 数，便同时得到原覆盖的细化。

</div>

<div data-mb-solution="ch79-ex04-answer" data-mb-for="ch79-ex04">

**解 79.4。** 上链由它在每个有向单纯形基上的取值唯一确定。若一个 $K$ 上的上链在 $K_1,K_2$ 上限制均为零，则由于原复形每个单纯形至少属于这两个子复形之一，原上链每个基取值都为零，故限制映射单射。

反过来两份上链 $c_1,c_2$ 若可拼成全局上链，则显然在二者公共子复形上的取值一致。若已知取值一致，可对每个 $K$ 中的基单纯形规定：若它在 $K_1$ 中取 $c_1$ 的值，否则取 $c_2$ 的值。公共单纯形的两种选择一致，因此该规定无歧义，并线性延拓成一个 $K$ 上的整数上链。其两个限制分别为 $c_1,c_2$。唯一性来自单射性。这正是短正合列中间项核等于前项像的证明。

</div>

<div data-mb-solution="ch79-ex05-answer" data-mb-for="ch79-ex05">

**解 79.5。** 两个闭半圆均同胚于闭区间，因而非空、可缩，所以各零阶 Čech 群为 $\mathbb Z$，一阶均为零。它们的交集 $C$ 为两个离散端点，故其零阶群为 $\mathbb Z^2$。Mayer–Vietoris 序列包含
$$
\mathbb Z\oplus\mathbb Z\longrightarrow\mathbb Z^2
\xrightarrow{\Delta}\check H^1(S^1)\longrightarrow0.
$$
两个半圆上的零阶类分别为常值 $a,b$，限制到两个端点后都分别为相同的常值。因此限制差映射为 $(a,b)\mapsto(a-b,a-b)$，其像恰为对角整数子群。正合性于是给出
$$
\check H^1(S^1)\cong\mathbb Z^2/\{(c,c):c\in\mathbb Z\}
\cong\mathbb Z,
$$
最后同构可用两端点值之差表达。此结果与第七十一章使用循环开覆盖神经的计算一致，却采用不同的拼接途径。

</div>

## 第八十章

<div data-mb-solution="ch80-ex01-answer" data-mb-for="ch80-ex01">

**解 80.1。** 记三个开闭连通分支为 $X_1,X_2,X_3$。连续整数值函数在每个连通分支上恒定，因为连续像连通而整数空间离散。反过来也可以分别任取三个整数，再将它们作为对应开闭分支上的常值；这给出全局连续整数值函数。所以由命题 80.1，
$$
\check H^0(X;\mathbb Z)\cong\mathbb Z^3.
$$
全局常值函数对应所有三坐标相同的整数向量，故
$$
\widetilde{\check H}^{\,0}(X;\mathbb Z)
\cong\mathbb Z^3/\{(a,a,a):a\in\mathbb Z\}
\cong\mathbb Z^2.
$$
最后同构由 $(a,b,c)\mapsto(b-a,c-a)$ 诱导。

</div>

<div data-mb-solution="ch80-ex02-answer" data-mb-for="ch80-ex02">

**解 80.2。** 悬挂包含两条各自形如闭区间的竖线，即 $[a,t]$ 与 $[b,t]$，当 $-1<t<1$ 时二者不交；在 $t=-1$ 时两条线的下端点合并，在 $t=1$ 时两条线的上端点合并。因此它是一张由两个顶点、两条平行边组成的闭环图，同胚于普通圆周。

代数上，两点离散空间 $X$ 的零阶群为 $\mathbb Z^2$、约化零阶群为 $\mathbb Z^2$ 商去对角常值子群，故约化零阶为 $\mathbb Z$。由悬挂定理，
$$
\check H^1(\operatorname{Susp}(X);\mathbb Z)
\cong\widetilde{\check H}^{\,0}(X;\mathbb Z)
\cong\mathbb Z.
$$
这一结果与普通圆周的一阶计算完全一致。

</div>

<div data-mb-solution="ch80-ex03-answer" data-mb-for="ch80-ex03">

**解 80.3。** 对 $x\in S^1\subseteq\mathbb R^2$、$t\in[-1,1]$，定义
$$
F([x,t])=(\sqrt{1-t^2}\,x,t)\in\mathbb R^3.
$$
它的平方范数为 $(1-t^2)\|x\|_2^2+t^2=1$，故值在 $S^2$。上下端层分别送到北极和南极，因此在商空间上良定义且连续。反过来对于除两极之外任一点 $(y,t)\in S^2$，可唯一恢复 $x=y/\sqrt{1-t^2}$，它为单位向量，极点恰对应被塌缩的端层，故 $F$ 双射。悬挂紧且 $S^2$ Hausdorff，连续双射为同胚。

由第七十一章或上一章圆周计算，$\check H^1(S^1)\cong\mathbb Z$，而约化零阶群为零。因此应用悬挂移位得
$$
\check H^2(S^2)\cong\check H^1(S^1)\cong\mathbb Z,\qquad
\check H^1(S^2)\cong\widetilde{\check H}^{\,0}(S^1)=0.
$$

</div>

<div data-mb-solution="ch80-ex04-answer" data-mb-for="ch80-ex04">

**解 80.4。** 先取每个最左子柱的值作为该父柱的基值。在第一个父柱 $C_0$ 上基值取 $2$，在第二个父柱 $C_1$ 上基值取 $-1$，所以长度一的基函数写为 $2\cdot1-3\mathbf1_{C_1}$。

然后在右子柱 $C_{01}$ 上需将 $2$ 改为 $5$，增加 $3$；在右子柱 $C_{11}$ 上需将 $-1$ 改为 $4$，增加 $5$。因此完整表达为
$$
h=2\cdot1-3\mathbf1_{C_1}
+3\mathbf1_{C_{01}}+5\mathbf1_{C_{11}}.
$$
分别在 $00,01,10,11$ 四柱代入，依次得到 $2,2+3=5,2-3=-1,2-3+5=4$，与题设相符。这正是命题 80.2 逐层保留左子柱基值、再修正右子柱的算法。

</div>

<div data-mb-solution="ch80-ex05-answer" data-mb-for="ch80-ex05">

**解 80.5。** Cantor 集零维，由定理 75.2，其一切正次 Čech 群为零。按命题 80.2，约化零阶群自由阿贝尔基由所有有限二值字对应的右子柱指示函数组成，基的数量可数无穷。悬挂移位遂给出
$$
\check H^1(\operatorname{Susp}(C);\mathbb Z)
\cong\bigoplus_{s\in\{0,1\}^{<\mathbb N}}\mathbb Z,
$$
以及 $r>1$ 时 $\check H^r(\operatorname{Susp}(C);\mathbb Z)=0$。无限直和不可能有限生成，因为任意有限个元素都只涉及有限个非零坐标，它们生成的子群也只能涉及这些坐标，不能产生其他基元。

一阶群非零由定理 75.2 给出悬挂维数至少为一；但更高次数绝对群消失通常不提供覆盖维数的上界，如闭球绝对群在所有正次数都为零却可能高维。因此当前绝对上同调计算并未单独给出悬挂的精确覆盖维数，若要得到上界还需另外的维数论证。

</div>

## 第八十一章

<div data-mb-solution="ch81-ex01-answer" data-mb-for="ch81-ex01">

**解 81.1。** 因全部空间过渡映射为恒等，极限中的相容坐标必须全部相同，所以 $X$ 可认同于 $[0,1]$。在指定子空间 $A$ 中，还必须同时满足 $x\leq1/k$ 对所有 $k$ 成立，因此 $A=\{0\}$。

取第一阶段有限相对开覆盖
$$
U_1=[0,3/4),\qquad U_2=(1/2,1].
$$
第一阶段 $A_1=[0,1]$，所以两个覆盖成员都与 $A_1$ 相交，特别地 $U_2$ 对应的顶点属于 $N_{A_1}(\mathcal U)$。但极限子空间 $A=\{0\}$ 与 $U_2$ 不交，所以重复坐标逆像的限制神经中没有这个顶点。

这表明只要 $\pi_k|_A$ 不是满射，子空间神经对的认同 (81.1) 就可能失败，即使整个空间上的投影是同胚。

</div>

<div data-mb-solution="ch81-ex02-answer" data-mb-for="ch81-ex02">

**解 81.2。** 对任意第一个坐标 $x_1=x$，相容条件唯一决定后续坐标为
$$
(x,1-x,x,1-x,\ldots).
$$
给出从闭区间到逆极限的连续映射，其逆映射就是第一坐标投影，故为同胚。端点 $\{0,1\}$ 对应两个交替端点序列，故同胚保持指定子空间。

闭区间可缩，所以第一绝对群为零、零阶群为 $\mathbb Z$；两端点的零阶群为 $\mathbb Z^2$。零阶限制 $c\mapsto(c,c)$，由相对长正合列得到
$$
\check H^1([0,1],\{0,1\})\cong
\mathbb Z^2/\{(c,c):c\in\mathbb Z\}
\cong\mathbb Z.
$$
令商群坐标为 $b-a$。反射映射交换端点，在端点零阶群上的拉回将 $(a,b)$ 变为 $(b,a)$，所以商群坐标变成 $a-b=-(b-a)$。连接同态自然，故相对一阶过渡映射为乘以 $-1$。沿这种同构取直接极限仍为整数群，例如第 $k$ 阶段整数 $m$ 映到 $(-1)^{k-1}m$，在过渡下不变。这与极限对同胚于原闭区间对的直接计算相符。

</div>

<div data-mb-solution="ch81-ex03-answer" data-mb-for="ch81-ex03">

**解 81.3。** 对 $d=4$，命题 81.1 的相对子环面计算给出从一阶到四阶的群秩为
$$
\binom30=1,\quad\binom31=3,\quad
\binom32=3,\quad\binom33=1.
$$
因此相对一阶和四阶群为 $\mathbb Z$，二阶及三阶群为 $\mathbb Z^3$，零阶与超过四阶的群为零。

绝对群的二阶基由所有递增两指标杯积组成。限制到 $A_4$ 后恰在含第四个指标时为零，另外不含第四个指标的杯积构成子环面的二阶基。因此 $j^*$ 后的三个相对基向量为
$$
u_1\smile u_4,\qquad
u_2\smile u_4,\qquad
u_3\smile u_4.
$$
由相对到绝对同态单射且像为限制核，这三个基向量都有唯一相对原像，且其相对原像也组成一组整数基。

</div>

<div data-mb-solution="ch81-ex04-answer" data-mb-for="ch81-ex04">

**解 81.4。** 对 $d=4,r=3$，相对阶段群秩为 $\binom32=3$。每个基都是含第四个坐标的一组三重杯积，而三阶逐坐标幂映射在每个基上乘以 $q^3=3^3=27$。从阶段二转移到阶段四需要两次过渡：
$$
2\cdot27^2=1458.
$$
这正是第四阶段给定的整数，因此二者表示同一个直接极限元素。也可直接比较有理数代表：
$$
\frac2{27^{2-1}}=\frac{1458}{27^{4-1}}=\frac2{27}.
$$
其余两个坐标都为零时，这正是 $\mathbb Z[1/3]^3$ 中第一坐标为 $2/27$ 的同一个元素。

</div>

<div data-mb-solution="ch81-ex05-answer" data-mb-for="ch81-ex05">

**解 81.5。** 对非空维数为 $d$ 的有限环面阶段， $\dim T^d\leq d$ 由有限多面体模型给出。因此第六十六章的逆极限覆盖维数上界给
$$
\dim\mathcal T_{q,d}\leq d.
$$
另一方面 $\mathcal A_{q,d}$ 为闭子空间，由定理 81.2 在 $r=d$ 的情形，
$$
\check H^d(\mathcal T_{q,d},\mathcal A_{q,d};\mathbb Z)
\cong\mathbb Z[1/q]^{\binom{d-1}{d-1}}=\mathbb Z[1/q]\ne0.
$$
若 $\dim\mathcal T_{q,d}\leq d-1$，第七十八章定理 78.3 将使该闭空间对的 $d$ 阶相对 Čech 群为零，与计算矛盾。因此 $\dim\mathcal T_{q,d}\geq d$，结合上界得到等式。这一次下界只利用相对群，不借用绝对顶阶群的非零性。

</div>

## 第八十二章

<div data-mb-solution="ch82-ex01-answer" data-mb-for="ch82-ex01">

**解 82.1。** 令三条区间的公共上下极点分别为 $N,S$。在第 $j$ 条区间内部独立取一个点 $v_j$，其中 $j=1,2,3$。单纯复形顶点集为 $\{N,S,v_1,v_2,v_3\}$，一阶单纯形为
$$
\{N,v_j\},\quad\{v_j,S\},\qquad j=1,2,3.
$$
因此共有五个顶点、六条边，没有重复的端点组，也不加入任何二阶单纯形。其几何实现与三条区间在端部共同识别的商空间同胚：各条区间作二等分，并逐段线性送到对应边，得到连续双射；由紧源和 Hausdorff 目标得到同胚。

该有限图的覆盖维数至多一。任选某个 $j$，两条边组成一个闭区间子空间，覆盖维数恰为一，闭子空间单调性给原图至少一维。所以悬挂覆盖维数确为一。

</div>

<div data-mb-solution="ch82-ex02-answer" data-mb-for="ch82-ex02">

**解 82.2。** 令 $X=\varprojlim(X_k,p_k)$，圆锥仅识别高度 $1$ 的全部点。定义
$$
[(x_k)_{k\geq1},t]\longmapsto ([x_k,t])_{k\geq1},
\qquad0\leq t\leq1.
$$
每个坐标由 $\pi_k$ 诱导，故连续且在高度一的塌缩处良定义；相容性由 $p_k(x_{k+1})=x_k$ 保证。反向取圆锥逆极限中的相容点序列。因每个过渡映射保持高度，所有坐标具有共同高度 $t$。

当 $0\leq t<1$ 时，每个坐标唯一确定一份 $x_k$，其相容性由圆锥相容序列直接得出，故唯一原像为 $[(x_k),t]$。当 $t=1$ 时，全部坐标都是各阶段的极点，原圆锥也恰有一个极点，故其唯一原像为该极点。于是映射双射；紧性与 Hausdorff 性保证连续双射为同胚。

</div>

<div data-mb-solution="ch82-ex03-answer" data-mb-for="ch82-ex03">

**解 82.3。** 按长度二柱集 $00,01,10,11$ 的顺序，第一个父块读数 $2$ 重复两次，第二个父块读数 $5$ 重复两次，因此重复向量为 $(2,2,5,5)$。题中的精细向量可分解为
$$
(2,7,5,1)
=(2,2,5,5)+(0,5,0,-4).
$$
后面第二项可再写成 $5\mathbf1_{\{01\}}-4\mathbf1_{\{11\}}$，两个系数分别为右子块与对应左子块读数差 $7-2=5$、$1-5=-4$。

在商群中可以将所有四个坐标同加一个整数 $c$。这只使所取的父块读数 $(2,5)$ 变成 $(2+c,5+c)$，其商类保持不变；两个右子块差值同样保持不变。因此该分解在商群上良定义，且父块商类和右子块差值都由精细商类唯一确定。

</div>

<div data-mb-solution="ch82-ex04-answer" data-mb-for="ch82-ex04">

**解 82.4。** Cantor 集非空且零维，所以定理 82.2 表明它的圆锥以及悬挂的覆盖维数都为一。两者道路连通：圆锥中任一点都沿固定的原坐标线通向唯一极点；悬挂中任一点可沿自身原坐标线到同一个上极点，因此任意一对点均可通过该极点连通。

圆锥可缩，收缩同伦为
$$
([x,t],s)\longmapsto[x,(1-s)t+s],
$$
由商空间连续性论证可得它确是连续同伦，且 $s=1$ 时全部成为极点。因此圆锥一阶 Čech 群为零。Cantor 悬挂由第八十章推论 80.1，有
$$
\check H^1(\operatorname{Susp}(C);\mathbb Z)
\cong\bigoplus_{s\in\{0,1\}^{<\mathbb N}}\mathbb Z\ne0.
$$
同胚会通过拉回给出上同调群同构，而这里一阶群不同。因此尽管道路连通性和覆盖维数相同，它们并不同胚。

</div>

<div data-mb-solution="ch82-ex05-answer" data-mb-for="ch82-ex05">

**解 82.5。** 长度四的前缀空间有 $2^4=16$ 个点，因此按 (82.6)，其悬挂一阶群为 $\mathbb Z^{16}/\mathbb Z\mathbf1$，自由秩为 $15$。长度五的前缀空间有 $2^5=32$ 个点，因此下一层群的自由秩为 $31$。过渡映射将每个父块值重复到两个子块，且根据 (82.7) 为分裂单射，所以自由秩增加恰为 $31-15=16$。这十六个基由每个长度四父字的右子柱差值提供。

每个阶段仍是有限一维图，覆盖维数不随边数及绕圈数增长。逆极限维数上界仍为一，因此 Cantor 悬挂整体也至多一维；同时它包含闭区间，故恰为一维。上同调秩记录独立绕圈的代数信息，覆盖维数记录开覆盖所需的重数尺度，两者在此例中分别无界增长和保持固定，不可相互替代。

</div>

## 第八十三章

<div data-mb-solution="ch83-ex01-answer" data-mb-for="ch83-ex01">

**解 83.1。** 环境开覆盖为 $U=(0,1]$ 与 $V=[0,1/2)$。它们有公共交 $(0,1/2)$。对任意有限阶段 $n$，取
$$
x_n=\min(1/(2n),1/4).
$$
此点严格为正且小于 $1/2$，又满足 $x_n\leq1/n$，所以它在 $X_n$ 内同时属于 $U,V$。于是边 $\{U,V\}$ 在每个 $N_{X_n}$ 中都出现。

极限为 $X=\{0\}$，其中唯一点 $0$ 不属于 $U$，所以在 $N_X$ 中 $U$ 对应的顶点已经消失，更不可能存在边 $\{U,V\}$。因此即便整个有限阶段序列中某一条边始终出现，也不能保证它在极限的同一开覆盖神经中保留。

</div>

<div data-mb-solution="ch83-ex02-answer" data-mb-for="ch83-ex02">

**解 83.2。** 在 $M$ 中各精成员闭包为
$$
\overline{V_0}=[0,1/2],\qquad
\overline{V_1}=[1/4,7/12],\qquad
\overline{V_2}=[1/2,1].
$$
前两个闭包的所有点都小于 $2/3$，所以属于 $U_0$。最后一个闭包的所有点都大于 $1/3$，所以属于 $U_1$。这验证了细化下标选择及闭包余量条件。

极限 $X=\{0\}$ 的粗神经只有顶点 $U_0$，因为 $0\notin U_1$。当 $n=2$ 时 $X_2=[0,1/2]$ 与 $V_2=(1/2,1]$ 不交，因此精神经中没有顶点 $V_2$。其余可能存在的顶点与边全部映到 $U_0$，构成合法单纯映射。所有更晚阶段也保持这一条件。第一阶段 $X_1=[0,1]$ 遇到 $V_2$，却使该顶点映到极限神经中不存在的 $U_1$，所以第一阶段不够晚，第二阶段是第一个可用阶段。

</div>

<div data-mb-solution="ch83-ex03-answer" data-mb-for="ch83-ex03">

**解 83.3。** 全空间一直为 $[0,1]$，所以任一阶段的全空间精神经始终是同一份有限复形；精覆盖已细化粗覆盖，故在全空间上的下标选择一直合法。

指定子空间的极限为 $A=\{0\}$，其粗神经只有 $U_0$ 顶点。第一阶段 $A_1=[0,1]$ 遇到 $V_2$，而 $V_2$ 被选到粗成员 $U_1$，在极限指定子神经中不存在，故第一阶段无法得到目标子神经映射。第二阶段 $A_2=[0,1/2]$ 不再遇到 $(1/2,1]$，所以只有 $V_0,V_1$ 的顶点或边可能存在，它们均映到 $U_0$。因而最早阶段为 $n=2$。这也说明保证全空间神经的细化合法还不够，指定子神经需要单独的最终阶段判据。

</div>

<div data-mb-solution="ch83-ex04-answer" data-mb-for="ch83-ex04">

**解 83.4。** 当 $n\geq3$ 时，两个闭子区间互不相交，其在 $A_n$ 中都是非空开闭连通分支。因此
$$
\check H^0(X)=\mathbb Z,\qquad
\check H^0(A_n)=\mathbb Z^2,\qquad
\check H^1(X)=0,
$$
最后一个等式来自 $X$ 可缩。相对长正合列于是给出
$$
\check H^1(X,A_n)
\cong\mathbb Z^2/\mathbb Z(1,1)
\cong\mathbb Z.
$$
具体同构用右端分支读数减左端分支读数。由 $A_{n+1}$ 的左右分支分别位于 $A_n$ 的同侧分支，零阶限制仍将 $(a,b)$ 送到 $(a,b)$。在相对长正合列的自然性下，商坐标的过渡为恒等同态。去掉有限前缀不会改变直接极限，因此定理 83.1 应用到这些对得到
$$
\check H^1([0,1],\{0,1\})\cong \varinjlim_{n\geq3}\mathbb Z=\mathbb Z.
$$
这与直接对两端点使用长正合列的结果一致。

</div>

<div data-mb-solution="ch83-ex05-answer" data-mb-for="ch83-ex05">

**解 83.5。** 在紧空间 $X$ 上，由第八十章命题 80.1，绝对零阶群为连续整数值函数群。相对长正合列从零阶开始，所以
$$
\check H^0(X,A_n)
\cong\ker\big(C(X,\mathbb Z_{\rm dis})\to C(A_n,\mathbb Z_{\rm dis})\big).
$$
在 $A_n$ 上为零的函数仅可在有限个孤立点 $1,1/2,\ldots,1/(n-1)$ 处自由取值。任给这些整数，其他点均设零即得连续函数，因为被单独赋值的点孤立，且序列尾部连同极限点均为零。故核为 $\mathbb Z^{n-1}$。当指定子空间从 $A_n$ 缩小至 $A_{n+1}$ 时，原函数的允许非零坐标增加一个，但旧函数在新增点原本取零，因此过渡映射为
$$
(a_1,\ldots,a_{n-1})\longmapsto(a_1,\ldots,a_{n-1},0).
$$
由 (83.5)，
$$
\check H^0(X,\{0\})\cong\bigoplus_{j\geq1}\mathbb Z.
$$
直接检验也得到同样结果：连续整数值函数若在 $0$ 处取零，则由于 $1/j\to0$ 及整数目标离散，存在足够大的 $j$ 以后全部取零，所以其非零坐标只可能为有限个。这是直和而不是无限直积。

</div>

## 第八十四章

<div data-mb-solution="ch84-ex01-answer" data-mb-for="ch84-ex01">

**解 84.1。** 令 $p(x)=(x+1)/2$。它可改写成 $1-p(x)=(1-x)/2$，迭代 $l-k$ 次可得
$$
p_k^l(x)=1-\frac{1-x}{2^{l-k}}.
$$
因为这一函数严格递增，其像为
$$
Y_{k,l}=[1-2^{-(l-k)},1].
$$
这些闭区间递减到单点 $\{1\}$，所以读取阶段 $k$ 的持久像为 $Y_k=\{1\}$。由命题 84.1，任何无限相容序列在第一个坐标的值都属于持久像 $Y_1$，因此只能为一。事实上全序列所有坐标都是一，这一序列满足相容条件，所以极限空间正是单点。

</div>

<div data-mb-solution="ch84-ex02-answer" data-mb-for="ch84-ex02">

**解 84.2。** 全空间一步像为 $\{a,b,c\}$，因为 $a,b$ 固定、$c,d$ 分别送到 $a,c$。两步之后为 $\{a,b\}$，此后二者固定，所以 $Y_k=\{a,b\}$。指定子空间 $\{a,c,d\}$ 一步像为 $\{a,c\}$，两步后为 $\{a\}$，此后不变，故 $B_k=\{a\}$。

持久全空间上过渡映射为恒等，指定子空间上也是恒等，所以极限空间对同胚于 $(\{a,b\},\{a\})$。在两点离散空间上，绝对零阶群是 $\mathbb Z^2$。限制到指定单点就是取第一坐标。相对零阶群为此限制的核，因此
$$
\check H^0(\{a,b\},\{a\};\mathbb Z)
\cong\{(0,m):m\in\mathbb Z\}\cong\mathbb Z.
$$
各正次数绝对群及相对群为零，因为有限离散集的单点分割提供零维神经，且同一限制映射满射。保留下来的零阶类记录 $b$ 上的整数值，暂态点 $c,d$ 没有对应的极限坐标。

</div>

<div data-mb-solution="ch84-ex03-answer" data-mb-for="ch84-ex03">

**解 84.3。** 相对零阶类可以看成 $a$ 上取零的函数，按 $(f(b),f(c))=(u,v)$ 记为列向量。由映射 $p(b)=a,p(c)=b$，拉回满足 $p^*(u,v)=(0,u)$，因此过渡矩阵
$$
T=\begin{pmatrix}0&0\\1&0\end{pmatrix},
\qquad T^2=\begin{pmatrix}0&0\\0&0\end{pmatrix}.
$$
核为 $\{(0,v):v\in\mathbb Z\}$，像也是 $\{(0,u):u\in\mathbb Z\}$。每个阶段元素至多转移两次便成为零，而直接极限的零类判据正是代表可在某个更晚阶段转移为零。因此所有阶段代表都是零类，直接极限为零群。这个例子并非阶段群无法表示，而是全部原阶段坐标都未能跨越无穷阶段而保留。

</div>

<div data-mb-solution="ch84-ex04-answer" data-mb-for="ch84-ex04">

**解 84.4。** 从阶段 $k+1$ 到阶段 $k$ 的全空间像为 $S^1\times\{1\}$，因为第一坐标幂映射满射，第二坐标恒为一；指定子空间 $A_{k+1}$ 的像同样是整个 $S^1\times\{1\}$。此后各步像保持这一集合，因此
$$
Y_k=B_k=S^1\times\{1\}.
$$
相对极限对的两个部分相同，故其相对神经上链复形每个次数都是零群，全部相对 Čech 群为零。

在原阶段 $(T^2,A_k)$ 中，由命题 81.1，相对一阶群有绝对像 $u_2$ 作为基，相对二阶群有绝对像 $u_1\smile u_2$ 作为基。过渡映射对第一坐标的一阶类拉回为 $qu_1$，对第二坐标的一阶类拉回为零（常值映射）。由自然性及相对到绝对的单射，两个相对基在下一次转移时均成为零。因此原阶段相对群的直接极限也是零，与定理 84.1 的结果相符。

</div>

<div data-mb-solution="ch84-ex05-answer" data-mb-for="ch84-ex05">

**解 84.5。** 忽略指定子空间，原系统的逆极限等于其持久系统的逆极限，其中每个持久空间 $S^1\times\{1\}$ 都同胚于圆周，过渡映射为 $z\mapsto z^q$。因此极限为普通圆周 solenoid，由第七十二章计算与第七十五章的高次连续性，
$$
\check H^0(X;\mathbb Z)=\mathbb Z,\qquad
\check H^1(X;\mathbb Z)\cong\mathbb Z[1/q],\qquad
\check H^r(X;\mathbb Z)=0\quad(r\geq2).
$$
也可在原环面阶段上检查过渡同态：零阶常值类保持；一阶类 $u_1$ 拉回为 $qu_1$，$u_2$ 拉回为零，因此其直接极限只有第一坐标的局部化。原二阶群的生成元 $u_1\smile u_2$ 在一步以后拉回为 $qu_1\smile0=0$，所以最终二阶群为零，即使每个未缩小的原阶段环面都有非零二阶群。这与持久圆周系统每个阶段已无二阶群的计算一致。

</div>

## 第八十五章

<div data-mb-solution="ch85-ex01-answer" data-mb-for="ch85-ex01">

**解 85.1。** $M$ 含顶点 $1,2$ 和边 $[1,2]$，故 $C^0(K,M)$ 的基为在顶点 $0$ 取一而其余取零的函数 $c$；$C^1(K,M)$ 的基为在 $[0,1]$ 取一、在另一边取零的上链 $e$。微分满足
$$
(\delta c)([0,1])=c(1)-c(0)=-1,\qquad
(\delta c)([1,2])=0.
$$
故 $\delta c=-e$，微分为乘 $-1$ 的同构。另一侧 $L\cap M=\{1\}$，同样保留顶点 $0$ 与边 $[0,1]$，微分也是乘 $-1$。因此相对上链限制逐次数送基到基并与微分交换，两相对群皆为零。

</div>

<div data-mb-solution="ch85-ex02-answer" data-mb-for="ch85-ex02">

**解 85.2。** 切去 $[-2,-1)\cup(1,2]$ 后为 $([-1,1],\{-1,1\})$。全区间可缩，绝对零阶群为 $\mathbb Z$，正次群零；指定两点零阶群为 $\mathbb Z^2$，正次群零。相对长正合列中零阶限制为 $a\mapsto(a,a)$，单射，其余核为 $\mathbb Z^2/\mathbb Z(1,1)$，因此
$$
\check H^0(X,B)=0,\qquad
\check H^1(X,B)\cong\mathbb Z,\qquad
\check H^r(X,B)=0\ (r\geq2).
$$
相对一阶坐标可取右端读数减左端读数，因该差消去且只消去对角整数子群。切除同构将此坐标传回原空间对。

</div>

<div data-mb-solution="ch85-ex03-answer" data-mb-for="ch85-ex03">

**解 85.3。** 闭北半球与闭南半球覆盖球面，共同交为赤道 $S^1$。由定理 85.2，$\check H^r(S^2,B)\cong\check H^r(A,S^1)$。北半球与其赤道是闭二维圆盘与边界之对，可用正交投影到赤道平面的闭单位圆盘得到同胚，逆映射为 $(x,y)\mapsto(x,y,\sqrt{1-x^2-y^2})$。于是由第七十八章的闭球相对群计算，
$$
\check H^2(S^2,B)\cong\mathbb Z,
\qquad\check H^r(S^2,B)=0\ (r\ne2).
$$

</div>

<div data-mb-solution="ch85-ex04-answer" data-mb-for="ch85-ex04">

**解 85.4。** 闭覆盖的交为空，定理 85.2 给 $\check H^r(X,B)\cong\check H^r(A,\varnothing)$。空子空间的神经上链群为零，所以相对上链消失条件为空条件，$\check H^r(A,\varnothing)=\check H^r(A)$。若 $A$ 恰有两个开闭连通分支，连续整数值函数可分别在两分支自由取一个常值，且仅有此类函数。由命题 80.1，
$$
\check H^0(X,B)\cong\check H^0(A)\cong\mathbb Z^2.
$$

</div>

<div data-mb-solution="ch85-ex05-answer" data-mb-for="ch85-ex05">

**解 85.5。** 第一次切除后剩余
$$
X'=[1/8,7/8],\qquad B'=[1/8,1/4]\cup[3/4,7/8].
$$
在 $X'$ 的相对拓扑内再切除开集 $[1/8,1/4)\cup(3/4,7/8]$，它包含在 $B'$ 内，剩下 $([1/4,3/4],\{1/4,3/4\})$。两次推论 85.1 给出相对群同构。最终区间可缩、两端点离散，零阶限制为对角映射 $\mathbb Z\to\mathbb Z^2$，因此一阶相对群为其余核 $\mathbb Z$，其他次数为零。这表明保留一部分外部闭区间还是全部切除其内部，都不改变相对群。

</div>

## 第八十六章

<div data-mb-solution="ch86-ex01-answer" data-mb-for="ch86-ex01">

**解 86.1。** 若 $A=X$，每份有限开覆盖的全空间神经与指定子神经完全相同。相对上链必须在整个神经上取零，故相对上链复形为零，直接极限后所有相对群均为零。商 $X/X$ 为单点，其绝对零阶群为 $\mathbb Z$，商去常值函数后约化零阶群为零，全部正次群也为零。商映射的相对拉回是各次数零群之间的同构，验证了 (86.2)。

</div>

<div data-mb-solution="ch86-ex02-answer" data-mb-for="ch86-ex02">

**解 86.2。** 开三球经映射 $x\mapsto x/(1-\|x\|)$ 同胚到 $\mathbb R^3$，再经逆立体投影同胚到 $S^3$ 去掉北极。随着原点序列趋近边界，伸展后的范数趋向无穷，因此球面像趋向北极。令闭球边界全部映到北极，得到连续映射，恰识别全部边界点，诱导紧商到 Hausdorff 球面的连续双射，故同胚。三球面的绝对群在次数零和三为 $\mathbb Z$，一、二、四阶为零。约化群中零阶也为零，而三阶仍为 $\mathbb Z$，其余所问次数为零。

</div>

<div data-mb-solution="ch86-ex03-answer" data-mb-for="ch86-ex03">

**解 86.3。** $X$ 的两条闭区间均可缩且为开闭分支，故其绝对零阶群为 $\mathbb Z^2$，一阶群为零。四个指定点组成离散空间，绝对零阶群为 $\mathbb Z^4$。按照先第一个区间的两个点、再第二个区间的两个点的顺序，限制映射为
$$
(a,b)\mapsto(a,a,b,b).
$$
相对长正合列给
$$
\check H^1(X,A)\cong\mathbb Z^4/\{(a,a,b,b):a,b\in\mathbb Z\}
\cong\mathbb Z^2.
$$
余核坐标为每个区间对应的两个端点读数之差。由商空间公理，商空间一阶群也为 $\mathbb Z^2$。几何上每条区间两端都被识别成同一点，且两条区间的内部仍互不相交，故商空间就是在一点相接的两个圆周。

</div>

<div data-mb-solution="ch86-ex04-answer" data-mb-for="ch86-ex04">

**解 86.4。** 在圆柱例中一阶限制映射是 $\mathbb Z\to\mathbb Z^2$ 的对角映射；绝对二阶群为零，所以连接同态将边界一阶群满射到相对二阶群，其核正是对角子群。因此可通过 $(u,v)\mapsto v-u$ 认同相对二阶群为整数群。题中的 $(3,1)$ 经连接同态后对应
$$
1-3=-2.
$$
这既记录连接类非零，也在选定生成元坐标下确定了符号和大小；若改用相反的生成元约定，整数符号同时改变。

</div>

<div data-mb-solution="ch86-ex05-answer" data-mb-for="ch86-ex05">

**解 86.5。** 圆柱到其下边界圆周有变形收缩 $((z,t),s)\mapsto(z,(1-s)t)$。因此边界包含在所有绝对 Čech 群上诱导同构。相对长正合列中的所有限制箭头均为同构，故连接映射零、相对到绝对映射的像及核均零，所有相对群为零。定义
$$
F:S^1\times[0,1]\to B^2,\qquad F(z,t)=tz
$$
（将 $S^1$ 看作复平面单位圆）。高度零的整条边界被送到原点，其他点均可由模长 $t$ 与单位方向 $z$ 唯一恢复，故诱导紧商到闭圆盘的连续双射，为同胚。圆盘可缩且连通，其全部约化群为零，与计算相符。

</div>

## 第八十七章

<div data-mb-solution="ch87-ex01-answer" data-mb-for="ch87-ex01">

**解 87.1。** 如果 $A$ 不连通，则存在非空不交开闭集 $U,V$，共同覆盖 $A$。连续整数值函数群中含有两个独立指示函数 $\mathbf1_U,\mathbf1_V$：若 $a\mathbf1_U+b\mathbf1_V=0$，分别在两个非空集合上取值即得 $a=b=0$。因此它含有 $\mathbb Z^2$ 子群，而整数群的每个子群均循环，不可能含这样的子群。由命题 80.1，$\check H^0(A)$ 等于连续整数值函数群，故若它同构于 $\mathbb Z$，空间必连通。反向连通则任何连续整数值函数常值，因此零阶群确为 $\mathbb Z$。

</div>

<div data-mb-solution="ch87-ex02-answer" data-mb-for="ch87-ex02">

**解 87.2。** $A$ 同胚于闭圆盘，因而可缩、连通，全部约化 Čech 群为零。它作为紧子空间在环面中闭。由定理 87.1，压缩到一点的商映射诱导全部绝对群同构。第七十六章环面计算给
$$
\check H^0(T^2/A)=\mathbb Z,\quad
\check H^1(T^2/A)=\mathbb Z^2,\quad
\check H^2(T^2/A)=\mathbb Z,\quad
\check H^r(T^2/A)=0\ (r\geq3).
$$
这些同构来自商映射拉回，并不声称压缩前后必同胚。

</div>

<div data-mb-solution="ch87-ex03-answer" data-mb-for="ch87-ex03">

**解 87.3。** 两个闭非退化子区间均可缩，分别压缩时命题 87.1 给出与原闭区间相同的一阶群，即零。共同压缩则指定子空间 $A$ 等于两个不交闭区间的并，有零阶群 $\mathbb Z^2$，正次群均零。全空间 $X=[0,1]$ 的零阶群为 $\mathbb Z$，正次群均零。零阶限制是 $c\mapsto(c,c)$，因此相对长正合列给
$$
\check H^1(X,A)\cong\mathbb Z^2/\mathbb Z(1,1)\cong\mathbb Z.
$$
由商空间公理，共同压缩后的一阶群为 $\mathbb Z$。差别在于两个集合合并成为同一点时，共同指定子空间不连通，违反无环的零阶条件。

</div>

<div data-mb-solution="ch87-ex04-answer" data-mb-for="ch87-ex04">

**解 87.4。** $A=S^1$ 的一阶 Čech 群为 $\mathbb Z$，故不是无环子空间，不能应用定理 87.1。原圆柱 $S^1\times[0,1]$ 通过高度收缩变形到下边界圆周，所以其一阶群为 $\mathbb Z$。若压缩下边界，$(z,t)\mapsto tz$ 诱导商空间与闭二维圆盘的同胚，其一阶群为零（可缩）。若压缩上边界用 $(z,t)\mapsto(1-t)z$，结果相同。因此这次压缩不保持绝对上同调。

</div>

<div data-mb-solution="ch87-ex05-answer" data-mb-for="ch87-ex05">

**解 87.5。** 每条短枝的末端闭半段为闭区间，并不含三枝在圆周上的共同附着点，因此三段彼此不交，均为紧闭可缩子空间。命题 87.1 说明同时分别压缩这些段保持全部绝对 Čech 群。原图中的三根边可同时沿各自从附着点起算的长度坐标按 $t\mapsto(1-s)t$ 收缩，在圆周上保持恒等；这些连续同伦在共同附着点上一致，由有限闭覆盖拼接得到整体变形收缩到圆周。因此原图一阶群为 $\mathbb Z$，压缩后的图一阶群也为 $\mathbb Z$。

</div>

## 第八十八章

<div data-mb-solution="ch88-ex01-answer" data-mb-for="ch88-ex01">

**解 88.1。** 若 $q:X\to Q$ 为商映射且 $Q$ Hausdorff，则对角线 $\Delta_Q\subseteq Q\times Q$ 闭。关系 $R=\{(x,y):q(x)=q(y)\}$ 恰为连续乘积映射 $q\times q$ 对该对角线的原像，故为闭集。取被识别的点对 $((1/j,0),(1/j,1))$，它们收敛到 $((0,0),(0,1))$。由于未压缩极限竖线，这两个极限点并不等价。因此该关系不闭，商空间不可能为 Hausdorff。

</div>

<div data-mb-solution="ch88-ex02-answer" data-mb-for="ch88-ex02">

**解 88.2。** 设 $F_n=q_n^{-1}(z_n)$。每个 $F_n$ 非空（商映射满射），且在紧空间中为闭紧纤维。如果 $x\in F_{n+1}$，则由相容性，
$$
q_n(x)=p_n(q_{n+1}(x))=p_n(z_{n+1})=z_n.
$$
故 $x\in F_n$。递减非空紧集交集非空。若 $x,y$ 均属于交，则全部 $q_n$ 的值相等。若 $x\ne y$，必有一个共同的原闭集 $A_j$ 包含两点才能在初始商中被识别；而在第 $j$ 层该集合已解除压缩，因其他集与它不交，$q_j(x)\ne q_j(y)$，矛盾。因此交集仅有一个点。

</div>

<div data-mb-solution="ch88-ex03-answer" data-mb-for="ch88-ex03">

**解 88.3。** 两种过渡均为整数矩阵
$$
T=\begin{pmatrix}-1&0\\0&1\end{pmatrix},\qquad
S=\begin{pmatrix}0&1\\1&0\end{pmatrix},
$$
满足 $T^2=S^2=I$，故都是同构。任给在阶段 $n$ 的代表 $v$，沿前 $n$ 次映射的复合同构的逆映射回到初始阶段得到 $w$，则 $w$ 在阶段 $n$ 转移为 $v$。故初始阶段到直接极限满射。若初始向量的极限类为零，则它在某个阶段转移为零，而所有转移为同构，故原向量为零。于是同态单射，直接极限由初始阶段同构为 $\mathbb Z^2$。

</div>

<div data-mb-solution="ch88-ex04-answer" data-mb-for="ch88-ex04">

**解 88.4。** 令 $X=([0,1]\times\{0\})\cup\bigcup_{j\geq1}(\{1/j\}\times[0,1/j])$。该集合在闭单位方块中闭：任一收敛序列若无穷多项在基线上或在某根固定竖枝上，则极限在相应闭集；否则竖枝下标趋向无穷，两坐标均趋向零，极限为基线端点。故 $X$ 紧。第一坐标投影在 $x=1/j$ 的纤维恰为整根竖枝，其他横坐标纤维恰为基线上的一点。各竖枝为不交闭区间、可缩且直径 $1/j\to0$，所以定理 88.2 适用。第一坐标投影下降为该商到 $[0,1]$ 的连续双射，紧源到 Hausdorff 目标使之为同胚。因此
$$
\check H^0(X)\cong\mathbb Z,\qquad
\check H^r(X)=0\ (r\geq1).
$$

</div>

<div data-mb-solution="ch88-ex05-answer" data-mb-for="ch88-ex05">

**解 88.5。** 每个 $A_j$ 含两个点，位于区间 $[2^{-j},(3/2)2^{-j}]$ 的两端。下一层的最大点为 $(3/4)2^{-j}<2^{-j}$，故各闭二点集不交。直径为 $(1/2)2^{-j}\to0$。但二点集的约化零阶群为 $\mathbb Z$，不是无环空间。若单独在原区间中压缩某个 $A_j$，零阶限制到 $A_j$ 的映射为对角整数映射，相对一阶群为其余核 $\mathbb Z$，由商公理其商空间一阶群为 $\mathbb Z$；原区间一阶群为零，故单次商不诱导一阶同构。这个计算具体指出定理 88.2 的证明中哪一步需要每个集合无环：在递减压缩层级之间，必须能应用单次无环压缩定理，而直径趋零只解决商关系闭性。

</div>

## 第八十九章

<div data-mb-solution="ch89-ex01-answer" data-mb-for="ch89-ex01">

**解 89.1。** 对每个 $x\in F$，反三角不等式给
$$
\|g(x)\|\geq\|f(x)\|-\|g(x)-f(x)\|\geq3/10-1/10=1/5.
$$
因此 $g$ 在整个闭片上模至少为 $1/5$，仍无零点。一般而言，一个在紧闭片上无零点的连续映射具有正的最小模；所有一致距离小于该最小模一半的映射仍保持正下界，所以避零条件在一致函数空间中是开条件。

</div>

<div data-mb-solution="ch89-ex02-answer" data-mb-for="ch89-ex02">

**解 89.2。** 紧度量空间正规，闭片上每个扰动坐标取值于 $[-1/20,1/20]$，所以有界 Tietze 延拓可使每个延拓坐标在全空间仍处于此区间。四维向量 $\widetilde a$ 在任意点的欧氏范数满足
$$
\|\widetilde a(x)\|_2\leq\sqrt{4(1/20)^2}=1/10.
$$
故一致范数也不超过 $1/10$。这是分坐标延拓后恢复向量范数的确定上界。

</div>

<div data-mb-solution="ch89-ex03-answer" data-mb-for="ch89-ex03">

**解 89.3。** 将 $X$ 中所有点列成 $x_1,x_2,\ldots$（若有限，则列完后可重复）。每个单点在度量空间中闭且维数零，因此
$$
X=\bigcup_{j\geq1}\{x_j\}
$$
是由零维闭片组成的可数闭覆盖。由定理 89.1，$\dim X\leq0$；$X$ 非空给反向下界零，故 $\dim X=0$。

</div>

<div data-mb-solution="ch89-ex04-answer" data-mb-for="ch89-ex04">

**解 89.4。** 对每个非负整数 $n$，设 $K_n$ 为 $X$ 中同胚于闭 $n$ 单纯形的闭集。第六十二章证明闭 $n$ 单纯形的覆盖维数为 $n$；同胚保持维数，闭子空间单调性给 $\dim X\geq n$ 对每个 $n$ 成立，故没有有限维数上界，$\dim X=\infty$。若任意一个可数闭覆盖的各片维数无界，同样由每片的闭子空间单调性排除 $X$ 的所有有限维数上界；并不需要这些片本身一定是单纯形。

</div>

<div data-mb-solution="ch89-ex05-answer" data-mb-for="ch89-ex05">

**解 89.5。** $X$ 为有界平面集合，因为足够晚的圆盘全部位于单位邻域，而有限个较早圆盘紧且有界。取 $X$ 的任意收敛序列，若无穷多项在某个固定圆盘或原点，极限属于该闭集；否则圆盘序号趋向无穷（可取这样的子列），由 $\sup_{x\in D_j}\|x\|\to0$ 得极限为原点，仍在 $X$。所以 $X$ 闭有界，紧。每个非退化闭圆盘是闭二维圆盘的同胚像，其维数为二，且为 $X$ 的闭片；原点是零维闭片。由可数闭和公式 (89.1)，
$$
\dim X=\sup\{0,2,2,\ldots\}=2.
$$

</div>

## 第九十章

<div data-mb-solution="ch90-ex01-answer" data-mb-for="ch90-ex01">

**解 90.1。** 单位圆周维数为一，由定理 90.1 压缩后的商维数至多一。因为被压缩闭弧不是整个圆周，其开补集非空，可在其中选择一个非退化闭短弧 $F$。此 $F$ 在原圆周闭，其维数为一，且商映射在 $F$ 上为同胚，像为商空间的闭子集。由推论 90.1，商维数至少一，故恰为一。

</div>

<div data-mb-solution="ch90-ex02-answer" data-mb-for="ch90-ex02">

**解 90.2。** 定理 90.1 给 $\dim(X/A)\leq\dim X=0$，而商空间非空并紧度量，因此其维数恰为零。第七十章零维等价判据说明它具有开闭基。具体地，对任给商点 $y$ 及其开邻域 $O$，使用 $E_0(Q)$ 把定义在闭集 $\{y\}\cup(Q\setminus O)$ 上、在 $y$ 取 $1$、在其余部分取 $-1$ 的二值连续函数延拓到全体 $Q$，取延拓后取值 $1$ 的逆像就是含 $y$ 而包含于 $O$ 的开闭邻域。

</div>

<div data-mb-solution="ch90-ex03-answer" data-mb-for="ch90-ex03">

**解 90.3。** 由命题 90.1，有限个闭子空间分别压缩的商维数不超过原闭二维圆盘的维数二。题设另有闭小圆盘 $F$ 与全部被压缩区域不交，故商映射在 $F$ 上连续单射，因源紧且商 Hausdorff，限制是到其闭像的同胚。此像维数为二，闭子空间单调性给商维数至少二。联立上界得商维数恰为二。

</div>

<div data-mb-solution="ch90-ex04-answer" data-mb-for="ch90-ex04">

**解 90.4。** 各竖枝 $A_j$ 两两不交且与 $A_0$ 不交，其直径为 $1/j$，故趋零。并集包括原点，按序列判据它是闭的：若收敛序列无穷多项属于一个固定枝，则由该枝闭知极限属于它；否则可取下标趋向无穷的子列，此时横坐标与纵坐标都趋向零，极限为 $A_0$。整体空间 $X$ 是基线、各竖枝的可数闭并，由定理 89.1 维数为一（基线给一维下界）。定理 90.2 因而给商维数至多一。第一坐标投影的纤维正为各被压缩枝和其他单点，故诱导到闭区间的连续双射，从紧商到 Hausdorff 区间为同胚，实际维数恰为一。

</div>

<div data-mb-solution="ch90-ex05-answer" data-mb-for="ch90-ex05">

**解 90.5。** 原闭三球维数为三，压缩边界后由定理 90.1 商维数至多三。取球内半径 $1/2$ 的闭小球，其与边界不交，商限制为到闭像的同胚，而小球维数三，因此商维数至少三。故精确为三。又由商空间公理及闭球相对边界群，
$$
\widetilde{\check H}^{\,3}(B^3/S^2)
\cong\check H^3(B^3,S^2)\cong\mathbb Z.
$$
三阶约化与绝对群相同，故商确实有非零三阶群，与已得的覆盖维数相符；第七十五章的消失上界也可由该群给出三维下界。

</div>

## 第九十一章

<div data-mb-solution="ch91-ex01-answer" data-mb-for="ch91-ex01">

**解 91.1。** 若 $\phi_{k,i}(x)>0$，则 $d(x,x_{k,i})<1/k$，所以 $\|f(x)-f(x_{k,i})\|\leq1/10$。网点的有理读数 $v_i$ 与 $f(x_{k,i})$ 相差至多 $1/20$，故 $\|v_i-f(x)\|\leq1/10+1/20=3/20$。凸组合的权重非负且和为一，因此
$$
\|g(x)-f(x)\|\leq\sum_i\phi_{k,i}(x)\|v_i-f(x)\|\leq3/20.
$$
取上确界也有一致误差至多 $3/20$。

</div>

<div data-mb-solution="ch91-ex02-answer" data-mb-for="ch91-ex02">

**解 91.2。** 两向量 $(h(x),g(x))$、$(\widetilde h(x),g(x))$ 仅第一个标量坐标不同，因此其欧氏距离等于 $|\widetilde h(x)-h(x)|<1/20$。由反三角不等式，
$$
\|(\widetilde h(x),g(x))\|
\geq\|(h(x),g(x))\|-|\widetilde h(x)-h(x)|
>1/5-1/20=3/20.
$$
所以新向量处处无零点，且模严格大于 $3/20$。这正是命题 91.1 中同一个见证 $g$ 可用于附近 $h$ 的理由。

</div>

<div data-mb-solution="ch91-ex03-answer" data-mb-for="ch91-ex03">

**解 91.3。** 取 $d=1$ 应用定理 91.1，良好标量函数集稠密，故任给连续实值函数和任意误差，都能选择零点集为空或覆盖维数至多零的标量逼近。若 $X$ 连通，原函数在两点 $a,b$ 分别满足 $f(a)<0<f(b)$，选一致误差小于 $\min(-f(a),f(b))/2$，所得 $h$ 仍有 $h(a)<0<h(b)$。连续像 $h(X)\subseteq\mathbb R$ 连通，因此是区间，含两个异号值就必含零。所以 $Z(h)$ 非空，此时其覆盖维数恰为零。

</div>

<div data-mb-solution="ch91-ex04-answer" data-mb-for="ch91-ex04">

**解 91.4。** 在 $X$ 的相对拓扑中取
$$
F=\{1/2\},\quad U=[0,1/2),\quad V=(1/2,1].
$$
$F$ 闭，$U,V$ 为互不相交的开集，并集为 $X\setminus F$。由端点位置有 $A\subseteq U$、$B\subseteq V$。$F$ 是单点，覆盖维数零，恰不超过原区间维数一减一。因此是满足推论 91.1 的具体分隔。也可取符号函数 $h(t)=t-1/2$，其零点与正负开集正是这些集合。

</div>

<div data-mb-solution="ch91-ex05-answer" data-mb-for="ch91-ex05">

**解 91.5。** $U$ 为负值开半轴的原像，故开且包含 $x$。闭集 $\{h\leq0\}$ 含 $U$，因此含 $\overline U$。由于 $X\setminus O$ 上 $h>0$，有 $\{h\leq0\}\subseteq O$，于是 $\overline U\subseteq O$。边界为 $\overline U\setminus U$，其中 $h\leq0$ 但不满足 $h<0$，故 $h=0$。因此
$$
\partial U\subseteq Z(h),\qquad\dim\partial U\leq\dim Z(h)\leq d-1
$$
（非空边界时由闭子空间单调性，空边界按约定为 $-1$ 维）。这说明不需要把边界和整个零点集强行认同，包含已足以得到维数上界。

</div>

## 第九十二章

<div data-mb-solution="ch92-ex01-answer" data-mb-for="ch92-ex01">

**解 92.1。** 对开集 $U$，其内部就是它本身，边界为 $\overline U\setminus U$。若边界为空，则 $\overline U=U$，故 $U$ 闭。若同时开闭，则同一个公式表明边界为空。小归纳维数至多零的定义要求任意点的任意开邻域内都能找到包含该点的开邻域 $U$，且 $\operatorname{ind}\partial U\leq-1$，即边界为空。因此这样的 $U$ 都为开闭集，构成开闭基。反之开闭基满足闭包等于自身、边界为空，故小归纳维数至多零。非空空间该值恰为零。

</div>

<div data-mb-solution="ch92-ex02-answer" data-mb-for="ch92-ex02">

**解 92.2。** 四个非负权重在每一点和为一，若每个都严格小于 $1/4$，总和将严格小于一，矛盾。因此某个权重至少 $1/4$，其对应闭子集 $K_j=\{\phi_j\geq1/4\}$ 包含该点，四个闭片覆盖 $F$。坏重数集合为
$$
D=\bigcup_{|J|=3}\bigcap_{j\in J}\overline G_j,
$$
即四个闭包中任意三个的共同交的并。这些共同交都不遇到 $F$，因为在 $F$ 上对应 $V_j$ 重数至多二。删去 $D$ 后仍覆盖 $F$，但任何点若属于三个新开集必属于 $D$，因此环境开集最大重数至多二。

</div>

<div data-mb-solution="ch92-ex03-answer" data-mb-for="ch92-ex03">

**解 92.3。** 若 $j<k$，$P_j\subseteq U_j\subseteq\overline U_j$，而 $P_k$ 的定义要求点落在 $X\setminus\overline U_j$，所以二者不交。对 $x\in X\setminus F$，选最小下标 $j$ 使 $x\in U_j$（有限开集覆盖 $X$）。对所有 $i<j$，有 $x\notin U_i$，且 $x$ 不在 $\partial U_i$，故 $x\notin\overline U_i$。于是 $x$ 满足 (92.3)，属于 $P_j$。因此 $P_j$ 覆盖整个补集。题中的点首个所属邻域为 $U_2$，所以分到 $P_2$，即使它也属于稍晚的 $U_5$。

</div>

<div data-mb-solution="ch92-ex04-answer" data-mb-for="ch92-ex04">

**解 92.4。** 梳状空间是紧度量空间，且已用可数闭和定理计算覆盖维数为一。应用定理 92.2，$\operatorname{ind}X=1$。具体说，对于任意点 $x$（包括位于极限竖线的点）与任意相对开邻域 $O$，存在相对开集 $U$ 满足
$$
x\in U\subseteq\overline U\subseteq O,
$$
并且其边界 $\partial_X U$ 在原空间中是空集或零维紧空间。这不表示边界只能包含有限个点，因为零维紧空间可能是无穷集；也不要求 $U$ 本身道路连通。

</div>

<div data-mb-solution="ch92-ex05-answer" data-mb-for="ch92-ex05">

**解 92.5。** 第六十二章给标准球面覆盖维数 $\dim S^2=2$，定理 92.2 因而给 $\operatorname{ind}S^2=2$。取北极附近开球冠
$$
U=\{(x,y,z)\in S^2:z>1/2\}.
$$
相对球面的边界为 $z=1/2$ 的纬线圆周，因为高度大于与小于 $1/2$ 的点在纬线上两侧均可逼近。此圆周半径为 $\sqrt{1-1/4}=\sqrt3/2$，同胚于 $S^1$，故其覆盖维数及小归纳维数均为一。这展示了二维空间具有一维局部边界的具体几何例子。

</div>

## 第九十三章

<div data-mb-solution="ch93-ex01-answer" data-mb-for="ch93-ex01">

**解 93.1。** 每一坐标的误差绝对值不超过向量的欧氏误差，因此在 $A_i$ 上 $g_i\leq-1+1/4=-3/4<0$，在 $B_i$ 上 $g_i\geq1-1/4=3/4>0$。由此 $g_i^{-1}(0)$ 与两给定闭集不交，其补集正是负值开集与正值开集的不交并，分别包含 $A_i,B_i$。所以该零点集为合法分隔集。

</div>

<div data-mb-solution="ch93-ex02-answer" data-mb-for="ch93-ex02">

**解 93.2。** 因 $s_i=1/2>0$，符号为正。若 $f_i=3/10$，则
$$
g_i=(3/10-1/10)+(1/10)(1/2)=1/4.
$$
误差为 $|1/4-3/10|=1/20$。若 $f_i=-1/20$，其绝对值小于 $\eta$，第一项零，因此 $g_i=1/20$，误差 $|1/20-(-1/20)|=1/10$。若 $f_i=-3/10$，该点属于 $A_i$，而合法分隔要求 $A_i\subseteq U_i$，故 $s_i$ 必须严格负，不能取 $1/2$。这正是公式在大原值区域中保持误差受控的原因。

</div>

<div data-mb-solution="ch93-ex03-answer" data-mb-for="ch93-ex03">

**解 93.3。** 在 $I^2=[0,1]^2$ 中取
$$
A_1=\{0\}\times[0,1],\ B_1=\{1\}\times[0,1],\quad
A_2=[0,1]\times\{0\},\ B_2=[0,1]\times\{1\}.
$$
由定理 93.2，这两对闭集为本质族，所以任何分别分隔它们的两份闭分隔都有非空交。原证明中的压回映射通过 Brouwer 不动点得到两份符号函数的共同零点。若取垂直中线 $L_1=\{1/2\}\times[0,1]$ 与水平中线 $L_2=[0,1]\times\{1/2\}$，前者在左右两个开半方形间分隔，后者在上下两个开半方形间分隔，它们的交恰为单点 $(1/2,1/2)$。

</div>

<div data-mb-solution="ch93-ex04-answer" data-mb-for="ch93-ex04">

**解 93.4。** 取不同点 $a,b$，单点集 $A=\{a\}, B=\{b\}$ 在紧度量空间中闭。任一分隔集 $L$ 的补集写成互不相交开集 $U,V$，其中分别含 $a,b$，所以两开集均非空。若 $L=\varnothing$，则 $X=U\sqcup V$，违反连通性。因此每个合法分隔集非空，正是一对闭集构成本质族的条件。由推论 93.1，$\dim X\geq1$。

</div>

<div data-mb-solution="ch93-ex05-answer" data-mb-for="ch93-ex05">

**解 93.5。** 对任意正整数 $m$，取
$$
K_m=[0,1]^m\times\{0\}\times\{0\}\times\cdots
\subseteq[0,1]^{\mathbb N}.
$$
这是每个后续坐标取零的一组闭条件的交，所以为闭子空间，且同胚于 $I^m$。该立方体的 $m$ 对相对面由定理 93.2 构成本质族。将这些闭集视为整个 Hilbert 立方体中的闭集后，任取外部分隔并限制到 $K_m$，仍能得到其中合法分隔，因此共同交非空。故整体具有大小为 $m$ 的本质族，由推论 93.1 得整体维数至少 $m$。因为 $m$ 任意，覆盖维数无穷。

</div>

## 第九十四章

<div data-mb-solution="ch94-ex01-answer" data-mb-for="ch94-ex01">

**解 94.1。** 若 $F$ 为空直接取 $U=\varnothing$。否则由零维的开闭基判据，对每个 $x\in F$ 选开闭邻域 $V_x$ 使 $x\in V_x\subseteq O$。因 $F$ 闭于紧空间，所以紧，取有限子覆盖 $V_{x_1},\ldots,V_{x_m}$。令 $U=\bigcup_{i=1}^mV_{x_i}$，它是有限个开闭集的并，故仍开闭，且包含 $F$ 并包含于 $O$。特别地 $\overline U=U$、边界为空。

</div>

<div data-mb-solution="ch94-ex02-answer" data-mb-for="ch94-ex02">

**解 94.2。** 若 $Y$ 为空，其维数为 $-1$，结论成立。若 $Y$ 非空闭，因 $X$ 紧度量，$Y$ 也是紧度量空间，所以两空间都可用定理 94.1。由覆盖维数的闭子空间单调性，
$$
\operatorname{Ind}Y=\dim Y\leq\dim X=\operatorname{Ind}X.
$$
无穷维情形同样适用。这个证明并非直接在两个不同空间中比较各个开邻域边界，而是借助已建立的等价，将问题转交给覆盖维数。

</div>

<div data-mb-solution="ch94-ex03-answer" data-mb-for="ch94-ex03">

**解 94.3。** 闭区间覆盖维数为一，故由定理 94.1 大归纳维数也为一。推论 94.1 说明任何两个不交闭集都可选取大归纳维数至多零的分隔集；此分隔集紧度量，按等价定理也为覆盖维数至多零。若两个闭集非空且区间连通，空分隔将使原区间分成两个非空互不相交的开集，违背连通性，所以分隔集不能为空。因而此时分隔集的维数恰为零。

</div>

<div data-mb-solution="ch94-ex04-answer" data-mb-for="ch94-ex04">

**解 94.4。** 闭圆盘覆盖维数为二，定理 94.1 给其大归纳维数也为二。若任意两个不交闭集都能找到覆盖维数至多零的分隔集，则根据等价定理，它们也都有大归纳维数至多零的分隔集。推论 94.1 在 $d=1$ 时将推出闭圆盘大归纳维数至多一，与精确值二矛盾。所以必存在一对不交闭集，没有维数至多零的合法分隔。这是一条关于分隔集自身维数的下界，而不只是要求其非空。

</div>

<div data-mb-solution="ch94-ex05-answer" data-mb-for="ch94-ex05">

**解 94.5。** 忽略空片（若 $X$ 为空，公式按空空间约定处理）。各 $F_n$ 是闭紧度量空间，因此式 (94.3) 对每片以及全空间同时成立。第八十九章推论 89.1 给
$$
\operatorname{Ind}X=\dim X=\sup_n\dim F_n=\sup_n\operatorname{Ind}F_n.
$$
同样由小归纳维数等价，
$$
\operatorname{ind}X=\dim X=\sup_n\dim F_n=\sup_n\operatorname{ind}F_n.
$$
若各片维数无界，三种维数均无有限上界，公式仍成立。

</div>

## 第九十五章

<div data-mb-solution="ch95-ex01-answer" data-mb-for="ch95-ex01">

**解 95.1。** 闭嵌入 $i:K\to Y$ 是到像 $A=i(K)$ 的同胚，因此 $f=i^{-1}:A\to K$ 连续。由于 $A$ 闭，ANE 性质给出包含 $A$ 的开邻域 $U$ 和连续延拓 $\widetilde f:U\to K$。令 $r=i\circ\widetilde f:U\to A$。对于 $a=i(k)\in A$，有
$$
r(a)=i(\widetilde f(a))=i(f(a))=i(k)=a.
$$
所以 $r$ 为邻域退缩，满足 ANR 的要求。

</div>

<div data-mb-solution="ch95-ex02-answer" data-mb-for="ch95-ex02">

**解 95.2。** 连续映射 $f\times f:A\times A\to K\times K$ 对闭对角线 $\Delta_K$ 的原像恰为所给集合。由于 $A$ 闭于 $Y$，$A\times A$ 闭于环境积空间，因此这一原像也闭于环境。完整粘贴关系是对角线、正反图像以及上述原像的有限并，均为闭集；依引理 88.1，商空间是紧度量 Hausdorff 空间。两个不同的原 $K$ 点不会互相识别，因为每个参与粘贴的 $A$ 点只有一个 $f(a)$，且两个 $A$ 点只在具有同一个 $f$ 值时识别。因此 $K$ 到其商像的映射为连续单射，紧源到 Hausdorff 像为同胚。

</div>

<div data-mb-solution="ch95-ex03-answer" data-mb-for="ch95-ex03">

**解 95.3。** 三坐标截取正部得 $(0,2,3)$，总和为五，归一化给
$$
P(-1,2,3)=(0,2/5,3/5).
$$
三坐标均非负，和为一，故位于标准二维闭单纯形中；第一坐标为零，所以具体位于顶点二、三相连的边中。

</div>

<div data-mb-solution="ch95-ex04-answer" data-mb-for="ch95-ex04">

**解 95.4。** 前两面属于边界复形，第三面为整个二维单纯形，不属于其边界。于是保留权重之和 $1/5+3/10=1/2$，式 (95.1) 将前两权重归一化为 $(2/5,3/5)$。它们对应的原坐标重心为 $(1,0,0)$ 和 $(1/2,1/2,0)$，因此退缩点原顶点坐标是
$$
\frac25(1,0,0)+\frac35(1/2,1/2,0)
=(7/10,3/10,0).
$$
该点在原单纯形边界，恰位于原顶点一与二之间的边上。

</div>

<div data-mb-solution="ch95-ex05-answer" data-mb-for="ch95-ex05">

**解 95.5。** 令 $K=[0,1]^n$，任给其闭嵌入 $i:K\to Y$。在 $A=i(K)$ 上取逆映射 $i^{-1}$ 的每个坐标函数，其取值于 $[0,1]$。有界 Tietze 定理使每个坐标在整个 $Y$ 上连续延拓并仍取值于 $[0,1]$。若先使用一般实值延拓，也可再作截断 $x\mapsto\max(0,\min(1,x))$，不会改变闭片上的原坐标。令 $g:Y\to[0,1]^n$ 为这些延拓坐标组成的连续映射，则 $g|_A=i^{-1}$。因此 $i\circ g:Y\to A$ 为定义在整个环境上的退缩，故 $K$ 为 AR。

</div>

## 第九十六章

<div data-mb-solution="ch96-ex01-answer" data-mb-for="ch96-ex01">

**解 96.1。** 由 (96.1)，线段点到第一个端点的距离为
$$
d_H(x,z_{1/4})=\frac14\cdot\frac25=\frac1{10}.
$$
到第二个端点的距离为
$$
d_H(y,z_{1/4})=\frac34\cdot\frac25=\frac3{10}.
$$
二者相加恰为 $2/5$，符合逐坐标线性插值的距离等式。

</div>

<div data-mb-solution="ch96-ex02-answer" data-mb-for="ch96-ex02">

**解 96.2。** 对每个 $y$ 及 $0\leq t\leq1$，令 $z(y,t)=f(y)+t(g(y)-f(y))$。由 $|f(y)|=1$、$|g(y)-f(y)|<1$，
$$
|z(y,t)|\geq1-t|g(y)-f(y)|>0.
$$
所以归一化
$$
G(y,t)=\frac{z(y,t)}{|z(y,t)|}
$$
连续且值在 $S^1$，当 $t=0$ 时为 $f$，$t=1$ 时为 $g$。因此得到同伦。若 $f(y)=g(y)$，则整段 $z$ 均等于该单位向量，归一化也不改变它。

</div>

<div data-mb-solution="ch96-ex03-answer" data-mb-for="ch96-ex03">

**解 96.3。** 任给开集 $O$ 及其道路分支 $P$。若 $a\in P$，由假设存在开邻域 $V\subseteq O$ 含 $a$，使包含 $V\hookrightarrow O$ 同伦于到 $a$ 的常值映射。对任意 $x\in V$，固定第一变量 $x$ 后，同伦给在 $O$ 内从 $x$ 到 $a$ 的道路，故 $x\in P$。这说明 $V\subseteq P$。每个 $a\in P$ 均有这样的开邻域，所以 $P$ 是开集，正好证明所求结论。

</div>

<div data-mb-solution="ch96-ex04-answer" data-mb-for="ch96-ex04">

**解 96.4。** 有限多个圆周共同在一点相接，可对每个圆周选含共同点的有限三角剖分，再将各自的共同顶点识别为一个顶点。其余顶点保持不同，边的端点组无重复，得到有限一维单纯复形，因此由定理 95.2 是 ANR。整个 Hawaiian earring 则由命题 96.2 不是 ANR，因为它的每个基点开邻域均含某个完整圆周，且该圆周是整个空间的退缩像，故包含不能收缩。两个空间都是非空圆周的有限或可数闭并，各圆周覆盖维数一，因此由定理 89.1 及闭子空间单调性，两者都恰为一维。覆盖维数相同并不能保证邻域退缩性质相同。

</div>

<div data-mb-solution="ch96-ex05-answer" data-mb-for="ch96-ex05">

**解 96.5。** 按定理 96.2 取邻域退缩 $r:W\to K$，定义
$$
G(y,t)=r((1-t)f(y)+tg(y)).
$$
一致邻近条件保证全部线段落在 $W$，且退缩固定 $K$，故同伦端点分别为 $f,g$。对任意 $y\in A$，因 $f(y)=g(y)$，所有时间的凸组合恒等于 $f(y)$，由 $r|_K$ 恒等得 $G(y,t)=f(y)$。这里保值是逐点公式中的直接等式，不需要把 $A$ 上映射作为闭集函数另作延拓，因此 $A$ 不必闭。

</div>

## 第九十七章

<div data-mb-solution="ch97-ex01-answer" data-mb-for="ch97-ex01">

**解 97.1。** 取固定 $a\in K$，定义
$$
F(x,t)=r((1-t)x+ta).
$$
逐坐标凸组合始终在 Hilbert 立方体内，故复合连续。由退缩在 $K$ 上等于恒等，$F(x,0)=r(x)=x$ 且 $F(x,1)=r(a)=a$。因此它恰是恒等映射到常值映射的同伦，证明 $K$ 可缩。

</div>

<div data-mb-solution="ch97-ex02-answer" data-mb-for="ch97-ex02">

**解 97.2。** 由 (97.1)，
$$
\lambda(y)=\frac{1/5}{1/5+3/10}=\frac{1/5}{1/2}=\frac25.
$$
若 $y\in K$，分子零而到闭补集距离正，故 $\lambda(y)=0$；若 $y\in Y\setminus W$，第二个距离零而分子正，故 $\lambda(y)=1$。这正好在退缩子空间上选同伦初时刻、在邻域外选同伦末时刻。

</div>

<div data-mb-solution="ch97-ex03-answer" data-mb-for="ch97-ex03">

**解 97.3。** 对 $y\to y_0\in Y\setminus W$，连续函数 $\lambda$ 满足 $\lambda(y)\to1$。若从 $W$ 内接近，则 $r(y)$ 的值一直在紧空间 $K$ 中，由引理 97.1，$H(x,t)$ 在 $t\to1$ 时对所有 $x\in K$ 一致趋于 $a$。因此即使 $r(y)$ 自身不收敛，也必有 $H(r(y),\lambda(y))\to a$。若从 $W$ 外接近，则 $R(y)=a$ 恒成立。所以 $R$ 在 $y_0$ 处连续，不需要将 $r$ 延拓到邻域的边界。

</div>

<div data-mb-solution="ch97-ex04-answer" data-mb-for="ch97-ex04">

**解 97.4。** 有限树作为有限单纯图的实现是有限多面体，故由定理 95.2 为 ANR。若有至少两顶点，有限树存在末端顶点（取一条最长无重复顶点的路径，其端点不能有其他邻接边，否则可延长或出现回路）。取该末端顶点与其唯一邻接边，将边以邻接到剩余树的端点为坐标零，另一端为一，通过 $t\mapsto(1-s)t$ 连续收缩到坐标零；在其余边上保持恒等。两部分为有限闭集且在共同端点一致，得到整体变形收缩到删去末端边的较小树。反复有限次直到单点，故原树可缩。定理 97.1 给有限树为 AR。

</div>

<div data-mb-solution="ch97-ex05-answer" data-mb-for="ch97-ex05">

**解 97.5。** $S^n$ 同胚于有限 $(n+1)$ 维单纯形的边界，因此是有限多面体，由定理 95.2 为 ANR。它的 $n$ 阶约化 Čech 群为 $\mathbb Z$，并非可缩，故定理 97.1 排除 AR。对 $Y=B^{n+1}$、$A=S^n$、$f=\operatorname{id}_{S^n}$，若存在整个闭球上的延拓 $F:B^{n+1}\to S^n$，则 $F$ 为边界退缩。其与边界包含 $i$ 满足 $F\circ i=\operatorname{id}$，故 $i^*\circ F^*$ 在 $S^n$ 的 $n$ 阶群上必须为恒等。但闭球可缩，该次群零，复合同态只能为零，矛盾。因此恒等边界映射不能作全局球面值延拓。

</div>

## 第九十八章

<div data-mb-solution="ch98-ex01-answer" data-mb-for="ch98-ex01">

**解 98.1。** 逐坐标三角不等式给凸组合到共同点的距离不超过各距离的加权和：
$$
\frac12\cdot\frac1{10}
+\frac14\cdot\frac15
+\frac14\cdot\frac1{20}
=\frac1{20}+\frac1{20}+\frac1{80}
=\frac9{80}.
$$
只要这一上界小于退缩邻域可用的正距离，凸组合就在该邻域内，因此能够继续施加退缩。

</div>

<div data-mb-solution="ch98-ex02-answer" data-mb-for="ch98-ex02">

**解 98.2。** 由同伦不变性和反变性，$f^*g^*=\operatorname{id}_{\check H^r(K)}$。若 $g^*(a)=0$，施加 $f^*$ 后得 $a=0$，故 $g^*$ 单射；任给 $a\in\check H^r(K)$，取 $b=g^*(a)$ 即得 $f^*(b)=a$，故 $f^*$ 满射。任意 $b\in\check H^r(P)$ 写作 $g^*f^*(b)+(b-g^*f^*(b))$，第二项在 $\ker f^*$。若 $g^*(a)$ 又在核中，则 $0=f^*g^*(a)=a$，故交为零。因此
$$
\check H^r(P)=\operatorname{im}g^*\oplus\ker f^*
\cong\check H^r(K)\oplus\ker f^*.
$$

</div>

<div data-mb-solution="ch98-ex03-answer" data-mb-for="ch98-ex03">

**解 98.3。** 由上题，$\check H^r(K)$ 同构于 $\mathbb Z^2\oplus\mathbb Z/3\mathbb Z$ 的一个直和因子，尤其其是有限生成阿贝尔群。将直和分解张量到 $\mathbb Q$，原群张量后为 $\mathbb Q^2$，其中 $\check H^r(K)\otimes\mathbb Q$ 是子空间，因此自由秩至多二。其挠子群通过单射 $g^*$ 嵌入原群的挠子群：若 $ka=0$，则 $k g^*(a)=0$。而原群的挠子群为 $\mathbb Z/3\mathbb Z$，所以所得挠子群只能为零或者同构于 $\mathbb Z/3\mathbb Z$。

</div>

<div data-mb-solution="ch98-ex04-answer" data-mb-for="ch98-ex04">

**解 98.4。** 每份有限小直径开覆盖都可由维数条件细化成重数至多三的覆盖。神经任意单纯形的各顶点对应一组有共同点的成员，故最多三个顶点，因此神经的单纯维数至多二。其三次上链群为零，故三阶 Čech 群为零。定理 98.1 给相应支配，再由同伦支配中的 $g^*$ 将 $\check H^3(K)$ 单射到零群，只能得 $\check H^3(K)=0$。

</div>

<div data-mb-solution="ch98-ex05-answer" data-mb-for="ch98-ex05">

**解 98.5。** 无限直和 $\bigoplus_{j\geq1}\mathbb Z$ 非有限生成：有限多个候选生成元各自只具有有限个非零坐标，合计也只占有限个坐标；它们的所有整数线性组合均在这一固定有限坐标范围内取值，不能生成其他坐标基元。若 $K$ 是紧度量 ANR，定理 98.1 给有限多面体同伦支配，推论 98.1 将保证每个次数的 Čech 群有限生成，与已给群矛盾。因此它不是 ANR。

</div>

## 第九十九章

<div data-mb-solution="ch99-ex01-answer" data-mb-for="ch99-ex01">

**99.1** 有限子基交为 $X,\{a,b\},\{b,c\},\{b\}$（空交为 $X$）。对这些成员作任意并，得到全部开集
$$
\varnothing,\quad\{b\},\quad\{a,b\},\quad\{b,c\},\quad X.
$$
两个子基成员的并正是 $X$，而任意单个子基成员均不能覆盖全空间。因此子基覆盖必须包含两者，也就已经是有限覆盖。定理 99.1 知空间紧致，无须逐一处理全部开集的各种重复覆盖。这个有限小例也与有限空间自然具有紧致性的直接论证相符。

</div>

<div data-mb-solution="ch99-ex02-answer" data-mb-for="ch99-ex02">

**99.2** 原族每个有限非空子族的交仍是形如 $[0,1/N]$ 的闭区间，含 $0$，故有有限交性质；全交为 $\{0\}$，并未出现紧致性的矛盾。额外加入 $[1/2,1]$ 后，两个成员 $[0,1/3]$ 与 $[1/2,1]$ 的交已空，故不再具有有限交性质。尽管扩大的全交为空，但它不能用来否定空间紧致性：需要全交为空而每个有限交非空的闭族，此处两族分别缺少其中一个条件。

</div>

<div data-mb-solution="ch99-ex03-answer" data-mb-for="ch99-ex03">

**99.3** 两个第一坐标条件 $\pi_X^{-1}(\{0\})$ 和 $\pi_X^{-1}(\{1\})$ 的并已经是整个积，故可作为有限子覆盖，第三个成员多余。删掉第二条后，第一坐标所允许的覆盖族只含 $\{0\}$，可选缺失点 $1$；第二坐标所允许的覆盖族也只含 $\{0\}$，同样选缺失点 $1$。积点 $(1,1)$ 不属于任何剩余覆盖成员，因此覆盖失败。乘积子基证明正是将各坐标单独选出的缺失点拼成这样一个积中的共同反见证。

</div>

<div data-mb-solution="ch99-ex04-answer" data-mb-for="ch99-ex04">

**99.4** 最小元为 $0$，最大元为 $1$。任取非空 $A\subseteq L$。若它没有正元素，则 $A=\{0\}$，其最小上界为 $0$。若它含某些 $1/n$，取使 $1/n\in A$ 的所有正整数中最小者 $n_0$；由于自然数良序，$n_0$ 存在，且 $1/n_0$ 是 $A$ 的最大元，也是最小上界。故所有非空子集都具有最小上界，由定理 99.3 得序拓扑紧致。

</div>

<div data-mb-solution="ch99-ex05-answer" data-mb-for="ch99-ex05">

**99.5** 记 $\alpha=\sqrt2/2$。若 $x\in L$ 且 $x<\alpha$，有理数稠密性给 $x<q<\alpha$，故 $x\in L_{<q}$；若 $x>\alpha$，选 $\alpha<q<x$，有 $x\in L_{>q}$。没有有理点等于 $\alpha$，因此是覆盖。任取有限非空子族。若只含左射线，其并是一条终点 $q_0<\alpha$ 的左射线，漏掉 $1$；只含右射线时漏掉 $0$。若两侧均取，将左射线合并为 $L_{<a}$（$a$ 为所选最大左端点），右射线合并为 $L_{>b}$（$b$ 为所选最小右端点）；有 $a<\alpha<b$，例如有理数 $a$ 本身已不属于两个开射线中的任何一个，因此仍漏点。空族也不覆盖非空空间。故没有有限子覆盖。

</div>

## 第一百章

<div data-mb-solution="ch100-ex01-answer" data-mb-for="ch100-ex01">

**100.1** 当 $x=0,0\le y\le1$ 时，$|x|+y\le1<2$，故整条纤维包含于 $W$。取 $V=(-1,1)$，任意 $x\in V,y\in[0,1]$ 均有 $|x|+y<1+1=2$，所以 $V\times K\subseteq W$。这里第二坐标存在共同的上界 $y\le1$，因此可选一个与 $y$ 无关的统一第一坐标邻域；一般引理则从紧纤维的有限子覆盖得到这种统一控制。

</div>

<div data-mb-solution="ch100-ex02-answer" data-mb-for="ch100-ex02">

**100.2** 若 $(x,t)\notin C$ 且 $x=1/m$，该点在 $X$ 中孤立，而 $t\ne m$；故开矩形 $\{1/m\}\times(\mathbb R\setminus\{m\})$ 含该点并避开 $C$。若 $x=0$，取包含 $t$ 的有界开区间 $U$，选正整数 $N$ 使所有整数 $n\ge N$ 均不在 $U$。第一坐标取 $V=X\setminus\{1,1/2,\dots,1/(N-1)\}$（删去有限闭点，为含 $0$ 的开邻域），则 $V\times U$ 避开 $C$。故 $C$ 闭。投影为 $\{1/n:n\ge1\}$，在 $X$ 中的闭包额外含 $0$，所以不闭。底空间是 Hausdorff，非紧因子 $\mathbb R$ 确实存在这样一个坏的闭投影。

</div>

<div data-mb-solution="ch100-ex03-answer" data-mb-for="ch100-ex03">

**100.3** 原邻域基为 $V_J=\{\infty\}\cup\{F:J\subseteq F\}$，$J$ 为任意有限指标集。每个这样的 $J$ 都包含于某个 $J_m=\{1,\ldots,m\}$，于是 $V_{J_m}\subseteq V_J$。因此 $(V_{J_m})_{m\ge1}$ 已经构成 $\infty$ 处的可数邻域基。对任意 $y\in K$ 选 $i$ 使 $y\in O_i$，再取 $m\ge i$；开矩形 $V_{J_m}\times O_i$ 含 $(\infty,y)$。其任一有限集第一坐标都包含 $i$，故相应的闭集 $C$ 纤维避开 $O_i$，而 $C$ 不含 $\infty$ 坐标的点，故矩形与 $C$ 不交。

</div>

<div data-mb-solution="ch100-ex04-answer" data-mb-for="ch100-ex04">

**100.4** 对紧底空间 $B$ 直接取命题 100.5 中的紧集 $K=B$，其原像 $f^{-1}(B)=E$ 紧致。对任一连续 $g:Z\to B$，定理 100.6 保证纤维积第二投影 $q:E\times_B Z\to Z$ 连续闭，且每条纤维同胚于 $f^{-1}(\{g(z)\})$，故紧。如果 $Z$ 紧，再对 $q$ 应用命题 100.5，得到 $q^{-1}(Z)=E\times_B Z$ 紧致。这一推理没有假定纤维积本身在 $E\times Z$ 中闭，也不调用 $B$ 的对角线闭，所以不需要 Hausdorff 条件。

</div>

<div data-mb-solution="ch100-ex05-answer" data-mb-for="ch100-ex05">

**100.5** 此处纤维积为
$$
P=\{((x,y),z):x=z^2,\ y\in[0,1],\ z\in\mathbb R\}.
$$
构造 $\Phi:\mathbb R\times[0,1]\to P$，$\Phi(z,y)=((z^2,y),z)$。它由连续坐标函数组成，逆映射取 $\Phi^{-1}((x,y),z)=(z,y)$，亦由连续投影组成；纤维积等式保证互逆，所以同胚。原第一投影 $f$ 连续闭（命题 100.2），每条纤维同胚于 $[0,1]$，故紧，定理 100.6 保证 $q:P\to\mathbb R$ 也连续闭且纤维紧致。在上述同胚下 $q\circ\Phi$ 恰等于 $(z,y)\mapsto z$，因此亦可直接核对这些性质。

</div>

## 第一百零一章

<div data-mb-solution="ch101-ex01-answer" data-mb-for="ch101-ex01">

**101.1** 两个区间 $(-\infty,0)$ 与 $(0,\infty)$ 均连通，且在 $X=\mathbb R\setminus\{0\}$ 中互补、相对开，因而也相对闭。它们既是两个连通分支，也分别是其中各点的拟分支：命题 101.1 给连通分支包含于拟分支；该分支自身是开闭集，给反向包含。因此 $C_X(-1)=Q_X(-1)=(-\infty,0)$，$C_X(1)=Q_X(1)=(0,\infty)$。前一个开闭集分隔所选两点。该例说明紧 Hausdorff 是保证两种分支相等的充分条件，而非相等的必要条件。

</div>

<div data-mb-solution="ch101-ex02-answer" data-mb-for="ch101-ex02">

**101.2** 三块 $[0,1],[2,3],\{5\}$ 均连通且两两相对开闭，互不相交并覆盖 $X$。因此它们是三条连通分支，同时也是拟分支（由包含关系与它们自身开闭，或由定理 101.3）。具体对应 $0$ 的为 $[0,1]$，$2$ 的为 $[2,3]$，$5$ 的为 $\{5\}$。在 $\Pi(X)$ 中每个单点的逆像恰是一条开闭分支，故每个单点开闭，商拓扑为三点离散拓扑。任意不同分支可由含其中一条、不含另一条的该分支自身分隔。

</div>

<div data-mb-solution="ch101-ex03-answer" data-mb-for="ch101-ex03">

**101.3** 标准 Cantor 集可用字母 $0,2$ 的无限三进制字编码；在仅使用这两个字母的约定下，不同字的数值不同。两不同点的码在某个有限位置首次不同，于是它们属于这一层不同的 Cantor 保留闭区间。每层只有有限多个相互有正间隔的保留区间，与 $K$ 取交后每块既闭又开。取含第一点的该块即分隔两点。命题 101.1 给所有分支只能为单点，开闭分隔也使所有拟分支为单点。另一方面，任一有限前缀还可用不同的后续 $0,2$ 字延长，因此每点任一邻域包含不同的其他点，故单点并不开放。

</div>

<div data-mb-solution="ch101-ex04-answer" data-mb-for="ch101-ex04">

**101.4** 局部连通性保证每个连通分支开，其补是其他分支的并，也开。分支全体构成 $X$ 的开覆盖，紧致性给有限个分支已经覆盖；由于不同分支不交且非空，因此不存在额外分支，$\Pi(X)$ 有限。每个商单点的逆像是开分支，故商空间离散。如果没有局部连通性，标准 Cantor 集是紧 Hausdorff，所有分支单点但这些单点并不开。分支商此时与 Cantor 集自身同胚，无穷且非离散，故有限离散结论失败。

</div>

<div data-mb-solution="ch101-ex05-answer" data-mb-for="ch101-ex05">

**101.5** 设开闭 $U$ 含 $p$。若 $q\notin U$，因 $U$ 开，收敛至 $p$ 的 $(1/n,0)$ 对充分大的 $n$ 都属于 $U$；由于每条竖线段 $S_n$ 连通且 $U$ 开闭，便有这些 $S_n\subseteq U$。因补集也开且含 $q$，$(1/n,1)$ 对充分大的 $n$ 都不在 $U$。选同时满足两阈值的 $n$，即与 $S_n\subseteq U$ 矛盾。故 $q\in U$。每条 $S_n$ 自身开闭且连通，所以其内一点的拟分支恰为整条 $S_n$；而 $p$ 的拟分支是 $\{p,q\}$，因为所有 $S_n$ 的补集把各竖线段中点排除，却无法用开闭集排除 $q$。后者不是连通分支，因为 $p,q$ 位于两个不同的单点分支。

</div>

## 第一百零二章

<div data-mb-solution="ch102-ex01-answer" data-mb-for="ch102-ex01">

**102.1** 平凡拓扑的开集只有空集与全体，所以恒等集合映射的每个开集原像都开，映射连续。它是双射，故满射且纤维都为单点，连通。可是目标中的单点不开，其逆像在离散定义域中开，违反商拓扑的定义。因此该映射不是商映射。定义域两个单点构成分离，不连通；底空间没有非平凡开集分离，连通。缺失的是商性质，而不是满射、连续或纤维连通性质。

</div>

<div data-mb-solution="ch102-ex02-answer" data-mb-for="ch102-ex02">

**102.2** 投影到第一坐标连续、满射且开（积基矩形的像开），每条纤维为 $\{y\}\times[0,1]$，与连通区间 $[0,1]$ 同胚。因此满足定理 102.4 的条件。区间 $A=[1/3,2/3]$ 连通，其整个原像为
$$
f^{-1}(A)=[1/3,2/3]\times[0,1],
$$
故定理立即给它连通。由于第二因子紧致，第一百章的闭投影命题也可另证该投影闭，所以即使不用开映射性质也能使用同一定理。注意此处原像包含每条相关纤维中的全部点。

</div>

<div data-mb-solution="ch102-ex03-answer" data-mb-for="ch102-ex03">

**102.3** $Y$ 的两条分支为 $C_1=[0,1],C_2=[2,3]$。投影连续、开、满射，每条纤维为连通区间。由命题 102.6，$X$ 的两条分支恰是 $D_1=[0,1]\times[0,1]$、$D_2=[2,3]\times[0,1]$。没有其他分支，因为两条原像已覆盖整个 $X$。诱导映射为 $\widehat f(D_i)=C_i$ 对 $i=1,2$，即两个分支空间间的双射；它的连续性与逆连续性由定理 102.7 保证。这里两边每条分支均开闭，所以分支空间实际上都是两点离散空间，也可直接核实同胚。

</div>

<div data-mb-solution="ch102-ex04-answer" data-mb-for="ch102-ex04">

**102.4** 因 $F$ 在原像子空间 $f^{-1}(A)$ 中相对闭，存在 $X$ 中闭集 $H$ 使 $F=H\cap f^{-1}(A)$。取像有
$$
f_A(F)=f(H\cap f^{-1}(A))=f(H)\cap A.
$$
等式的一个方向从原像定义立即得到；另一个方向若 $y\in f(H)\cap A$，选 $h\in H$ 使 $f(h)=y$，因 $y\in A$ 即 $h\in f^{-1}(A)$，故 $h\in F$。闭性给 $f(H)$ 在 $Y$ 中闭，与任意子集 $A$ 取交都在 $A$ 内相对闭，所以无需假设 $A$ 在 $Y$ 中闭。

</div>

<div data-mb-solution="ch102-ex05-answer" data-mb-for="ch102-ex05">

**102.5** 令 $D$ 为 $x$ 在开集 $f^{-1}(O)$ 中的连通分支。由连续性，$f(D)\subseteq O$ 连通且含 $f(x)\in C$，因此 $f(D)\subseteq C$（$C$ 是该点所属的极大连通子集），等价于 $D\subseteq f^{-1}(C)$。这对每个 $x\in f^{-1}(C)$ 成立，所以该原像是若干 $f^{-1}(O)$ 内分支的并。由于 $X$ 局部连通、$f^{-1}(O)$ 开，每条这样的分支在 $X$ 中开，故原像开。由商映射性质，$C$ 在 $Y$ 中开。此证明只用连续性、商性质和定义域局部连通性，没有要求各纤维连通。

</div>

## 第一百零三章

<div data-mb-solution="ch103-ex01-answer" data-mb-for="ch103-ex01">

**103.1** 有理端点对只有可数多个，故区间族可数。固定实数开集 $U$ 与点 $x\in U$，先取得 $r>0$ 使 $(x-r,x+r)\subseteq U$。利用有理数稠密性选有理数 $a,b$ 满足 $x-r<a<x<b<x+r$，于是 $x\in[a,b]\subseteq U$，验证网的包含条件。而每个非退化有界闭区间在普通实数直线中都不是开集，因为端点的任意开邻域还包含区间外的点。因此这族不能作为开集基，尽管它能满足相同的逐点内含条件。

</div>

<div data-mb-solution="ch103-ex02-answer" data-mb-for="ch103-ex02">

**103.2** 任取 $Y$ 中开集 $U$ 与 $y\in U$。由满射性取 $x\in X$ 使 $f(x)=y$；连续性保证 $f^{-1}(U)$ 开且含 $x$。取开基成员 $B$ 满足 $x\in B\subseteq f^{-1}(U)$，则 $y\in f(B)\subseteq U$。像族至多与原可数基一样大，故是可数网，无需 $f(B)$ 开。若 $f$ 另外是开映射，每个 $f(B)$ 都开，因此该网同时满足基成员必须是开集的要求，成为可数开基。

</div>

<div data-mb-solution="ch103-ex03-answer" data-mb-for="ch103-ex03">

**103.3** 由命题 103.2，映射 $x\mapsto(\boldsymbol1_{x\in N_1},\boldsymbol1_{x\in N_2})$ 单射到四个二进制标记，故点数至多四。四点离散空间却不能只用两个网成员：每个点 $x$ 的单点 $\{x\}$ 都开，网须含一个 $N$ 满足 $x\in N\subseteq\{x\}$，只能是 $\{x\}$。故至少需要四个成员。若没有 $T_0$ 假设，标记相同的两点可能拥有完全相同的开集归属而仍不同，例如任意大平凡拓扑空间只需整个空间一个网成员，所以区分条件不能删去。

</div>

<div data-mb-solution="ch103-ex04-answer" data-mb-for="ch103-ex04">

**103.4** 每个 $V_j$ 是含 $p$ 的邻域，故在第 $j$ 行包含某个尾部，可从中选一点 $(j,m_j)\in V_j$。定义 $a(j)=m_j+1$ 对所有 $j$ 成立。依序列扇邻域定义，$U_a$ 是含 $p$ 的开邻域，而每个所选点 $(j,m_j)$ 都不在 $U_a$，尽管属于 $V_j$。故对每个 $j$ 均有 $V_j\not\subseteq U_a$，与可数局部基必须加细任一 $p$ 的邻域矛盾。所以该空间不第一可数。但底层点集本身可数，其全部单点形成可数网；成为网并不要求 $p$ 的单点为开集。

</div>

<div data-mb-solution="ch103-ex05-answer" data-mb-for="ch103-ex05">

**103.5** 若 $F(a)=0$，所有被记录的网成员必须包含 $0$，所以每一项 $a_j$ 均为偶数；反之全偶序列满足两个条件，因为 $\{0\}$ 本身就是 $0$ 的最小开邻域。类似地，全奇序列恰映为 $1$。因此 $D$ 是全偶序列与全奇序列两族之并。$F^{-1}(\{0\})=\{a\in D:a_0\text{ 为偶数}\}$，这是按首坐标属于偶整数集合规定的相对开柱集的并；$F^{-1}(\{1\})$ 同理开。目标为离散两点空间，其所有开集的逆像均开，直接验证连续性。

</div>

## 第一百零四章

<div data-mb-solution="ch104-ex01-answer" data-mb-for="ch104-ex01">

**104.1** 首先由 Hausdorff 性取不交开集 $U_0,V_0$ 分别含 $x,y$。由于紧 Hausdorff 空间正则，可再选开集 $U,V$ 使 $x\in U\subseteq\overline U\subseteq U_0$ 且 $y\in V\subseteq\overline V\subseteq V_0$。选网成员 $x\in N_i\subseteq U,y\in N_j\subseteq V$，则 $\overline{N_i}\subseteq U_0,\overline{N_j}\subseteq V_0$，二者不交。正规性和 Urysohn 引理给连续函数在 $\overline{N_i}$ 上为零、在 $\overline{N_j}$ 上为一，因而在两个点上的值恰为 $0,1$，所选函数确实分隔它们。

</div>

<div data-mb-solution="ch104-ex02-answer" data-mb-for="ch104-ex02">

**104.2** 前四个坐标相等时，距离至多
$$
\sum_{n>4}2^{-n}=2^{-4}=1/16.
$$
一般前 $m$ 个坐标相等时，距离至多 $2^{-m}$。为取得半径 $\varepsilon$ 的度量球内真正的积开邻域，先取 $m$ 使 $2^{-m}<\varepsilon/2$，然后只要求前 $m$ 个坐标差的绝对值均小于 $\varepsilon/2$。这是积拓扑中的开条件，且前段加权和小于 $\varepsilon/2$，尾段由几何级数小于 $\varepsilon/2$，故总距离小于 $\varepsilon$。不能把“前 $m$ 个坐标完全相等”误当成 Hilbert 方体的一般开邻域。

</div>

<div data-mb-solution="ch104-ex03-answer" data-mb-for="ch104-ex03">

**104.3** $[0,1]$ 的通常度量空间紧致，连续满射保持紧致性，所以 $Y$ 紧。定义域具有可数开基（可取有理端点区间与 $[0,1]$ 的交），从而具有可数网。命题 103.3 将网经连续满射送成 $Y$ 的可数网，其像成员不要求开放。结合题设 Hausdorff 性，$Y$ 满足定理 104.2 的全部条件，故可度量。论证中只用连续满射保持紧致和可数网，完全不需要将源空间的开集送成目标空间开集。

</div>

<div data-mb-solution="ch104-ex04-answer" data-mb-for="ch104-ex04">

**104.4** 对每个 $x\in X$ 取紧集 $K_x$ 使 $x\in U_x=\operatorname{int}_X K_x$。这些内点开集覆盖 $X$；可数网由定理 103.4 推出 Lindelöf 性，故可选可数子覆盖 $(U_j)$，相应 $(K_j)$ 之并也覆盖整个 $X$。各 $K_j$ 为紧 Hausdorff 且遗传得到可数网，定理 104.2 给它们可数开基。将基限制到 $U_j$ 就是 $U_j$ 中的可数基；因 $U_j$ 在 $X$ 中开，这些成员也在整个 $X$ 中开。所有这些基的可数并加细任意开邻域，故为 $X$ 的可数开基。选可数个紧邻域的关键是可数网所保证的 Lindelöf 性，不是局部紧性质单独推出的。

</div>

<div data-mb-solution="ch104-ex05-answer" data-mb-for="ch104-ex05">

**104.5** 若紧邻域 $K$ 包含 $p$ 的基本邻域 $U_a$，对每行 $n$ 取 $m_n\ge a(n)$，从而点 $(n,m_n)$ 属于 $K$。这些点组成无穷集合 $D$；网格点都孤立，而且取 $b(n)=m_n+1$ 时，含 $p$ 的邻域 $U_b$ 与 $D$ 不交，所以 $D$ 没有其他闭包点，是 $S$ 中闭集，也在 $K$ 中闭。$D$ 的单点族为无有限子覆盖的开覆盖，故 $D$ 不紧，违反紧空间 $K$ 的闭子集紧致性。故 $S$ 在 $p$ 处不局部紧，缺少定理 104.4 的实质假设。

</div>

## 第一百零五章

<div data-mb-solution="ch105-ex01-answer" data-mb-for="ch105-ex01">

**105.1** 覆盖确实成立，两个开集的交为 $(-1,1)$。在这个交集上 $x-1<0$，所以 $(x-1)_+=0$，两边函数值都等于 $x^2$。两个局部函数分别连续，因为多项式连续，且 $t\mapsto\max(t,0)=(t+|t|)/2$ 连续。由开集拼接判据，存在唯一连续的全局函数，显式地可写成
$$
f(x)=\begin{cases}
x^2,&x\le1,\\
x^2+x-1,&x>1.
\end{cases}
$$
它在 $U$ 内使用左式，在 $V$ 内与 $f_V$ 相同（尤其 $x=1$ 时值为一），故满足要求。也可以直接将全局函数写成 $x^2+(x-1)_+$，这正好同时延拓两个局部公式。

</div>

<div data-mb-solution="ch105-ex02-answer" data-mb-for="ch105-ex02">

**105.2** 每个 $[n,n+1]$ 在实直线中闭，任意实数属于某个这样的区间，因此为闭覆盖。对固定 $x\in\mathbb R$，选开邻域 $(x-1,x+1)$。与之相交的区间编号必须满足 $n<x+1$ 且 $n+1>x-1$，所以 $x-2<n<x+1$，其中只有有限个整数。这证明局部有限性。设整数点的指定端点值为任意给定序列 $(a_n)_{n\in\mathbb Z}$，在第 $n$ 个区间中定义
$$
f_n(t)=(n+1-t)a_n+(t-n)a_{n+1},\qquad n\le t\le n+1.
$$
每个限制是仿射函数，连续；相邻区间的公共端点 $n+1$ 在双方都取 $a_{n+1}$，其他不同区间不交。故由定理 105.5 拼成唯一连续实值函数，不需端点序列本身有界。

</div>

<div data-mb-solution="ch105-ex03-answer" data-mb-for="ch105-ex03">

**105.3** 任何正实数都至少属于某个 $[1/n,\infty)$，非正实数则都属于 $F_0$，所以这是一族闭覆盖。它甚至在点一处就不局部有限：点一属于所有 $F_n$（$n\ge1$），任何它的开邻域与这些块都相交。在零的任意邻域中也有足够小的正实数，故与无穷多块相交。定义
$$
f(t)=\begin{cases}0,&t\le0,\\1,&t>0.\end{cases}
$$
它在 $F_0$ 上恒为零，在每个 $F_n$ 上恒为一，因此各限制连续且所有交集上取值一致。可是 $f^{-1}((-1/2,1/2))=(-\infty,0]$，在实直线中不开放，故整体不连续。这个例子再次表明不能把定理 105.5 的局部有限条件随意删掉。

</div>

<div data-mb-solution="ch105-ex04-answer" data-mb-for="ch105-ex04">

**105.4** 记 $V_i=f(U_i)$。由于 $f|_{U_i}:U_i\to V_i$ 为同胚，复合目标子空间的包含映射得 $f|_{U_i}:U_i\to Y$ 连续，于是开覆盖检验给 $f$ 连续。另一方面，$V_i$ 在 $Y$ 中开，所以对 $U_i$ 中的开集 $W$，同胚给 $f(W)$ 在 $V_i$ 中开，进而在 $Y$ 中也开。由命题 105.6，$f$ 是开映射。反例可取 $X=\mathbb R\coprod\mathbb R$，$U_1,U_2$ 是两个分支，定义 $f(1,t)=f(2,t)=t$。每个限制均同胚至目标 $Y=\mathbb R$，且两个分支都是开子空间；但 $f(1,0)=f(2,0)=0$，这两个源点不同，故 $f$ 不单射。

</div>

<div data-mb-solution="ch105-ex05-answer" data-mb-for="ch105-ex05">

**105.5** 对每个固定整数 $n$，分支 $U_n=\{n\}\times\mathbb R$ 为开子空间且自然同胚到 $\mathbb R$。$f|_{U_n}$ 对应平移 $x\mapsto x+n$，它是同胚到整个 $\mathbb R$，所以是连续开映射。各分支构成开覆盖，故由两个局部判据，$f$ 连续且开。对任意 $y\in\mathbb R$，完整原像为
$$
f^{-1}(\{y\})=\{(n,y-n):n\in\mathbb Z\}.
$$
确实每个这样的点都映到 $y$，反之若 $f(n,x)=y$ 则必须 $x=y-n$。因为原像非空，所以 $f$ 满射；并且任意 $y$ 都至少有两个（事实上是可数无穷个）不同原像，因此 $f$ 不单射。

</div>

## 第一百零六章

<div data-mb-solution="ch106-ex01-answer" data-mb-for="ch106-ex01">

**106.1** 两个分支都在 $X$ 中开，分别按 $t\mapsto t$ 及 $t\mapsto 2t$ 与目标实直线同胚，逆函数分别为 $y\mapsto(1,y)$ 和 $y\mapsto(2,y/2)$。因此对于各源点，可以取整条所在分支为同胚坐标域，$p$ 为局部同胚，又因第一分支无遗漏地映到目标，故满射。对任意 $y\in\mathbb R$，其完整纤维是
$$
p^{-1}(\{y\})=\{(1,y),(2,y/2)\}.
$$
更进一步，整个目标 $V=\mathbb R$ 本身就是均匀覆盖邻域：其原像是两个互不相交的开分支之并，每个分支均同胚到 $V$，因此 $p$ 确实是两层覆盖，不仅是局部同胚。

</div>

<div data-mb-solution="ch106-ex02-answer" data-mb-for="ch106-ex02">

**106.2** 对 $k=0,1,2$，定义
$$
U_k=\left\{\exp\bigl(i(2\pi k/3+s)\bigr):
-\pi/12<s<\pi/12\right\}.
$$
其中心角为 $0,2\pi/3,4\pi/3$，每条弧的角宽为 $\pi/6$，因此互不相交。对目标点 $e^{i\theta}$（$-\pi/4<\theta<\pi/4$），第 $k$ 层的逆函数是
$$
g_k(e^{i\theta})=\exp\left(\frac{i(\theta+2\pi k)}3\right).
$$
它取值恰在 $U_k$，且 $g_k(e^{i\theta})^3=e^{i\theta}$；由于所用幅角参数 $\theta$ 连续且唯一，每个 $g_k$ 连续。目标点一的全部原像是 $1,e^{2\pi i/3},e^{4\pi i/3}$，因为单位复数的立方为一当且仅当其角度是 $2\pi/3$ 的整数倍（模 $2\pi$）。

</div>

<div data-mb-solution="ch106-ex03-answer" data-mb-for="ch106-ex03">

**106.3** 两个开区间的并为 $(0,3)$，故该坐标映射满射。每个分支是源空间中的开子集，按原坐标与目标中的相应开区间同胚。因此每个源点都具有开坐标域，$p$ 是局部同胚。其纤维基数为
$$
|p^{-1}(\{y\})|=
\begin{cases}
2,&1<y<2,\\
1,&0<y\le1\text{ 或 }2\le y<3.
\end{cases}
$$
在目标点 $1$ 上只有第一个分支的一个原像，但任一包含 $1$ 的开邻域都与 $(1,2)$ 相交，那里具有两个原像。若该邻域为均匀覆盖邻域，全部纤维基数就必须等于同一个层指标集的基数，与这一现象矛盾。因此 $1$ 不具备均匀覆盖邻域，$p$ 不是覆盖映射。

</div>

<div data-mb-solution="ch106-ex04-answer" data-mb-for="ch106-ex04">

**106.4** 设 $S=\{y\in Y:|p^{-1}(\{y\})|=1\}$。对任意 $y\in Y$，取均匀覆盖邻域 $V$，所有 $z\in V$ 的纤维都与该邻域的层指标集等势。因此，如果 $y\in S$，则整个 $V$ 都属于 $S$；如果 $y\notin S$，则整个 $V$ 都属于补集。这说明 $S$ 与其补均为开集。由假设 $y_0\in S$，非空连通性给 $S=Y$。所以每个点恰有一个原像，$p$ 为双射。作为覆盖映射，它是局部同胚，因此由命题 106.1 连续且开，反函数也连续。故 $p$ 为同胚，不需要基本群理论。

</div>

<div data-mb-solution="ch106-ex05-answer" data-mb-for="ch106-ex05">

**106.5** 固定任一 $n\in\mathbb Z$，分支 $\{n\}\times\mathbb R$ 在源空间中开，它按坐标投影同胚到整个目标 $\mathbb R$。各分支两两不交，且并为 $X=p^{-1}(\mathbb R)$，所以 $p$ 是局部同胚，并且整个实直线就是一个均匀覆盖邻域，层数为可数无穷。取紧集 $K=\{0\}$，其原像为
$$
p^{-1}(K)=\{(n,0):n\in\mathbb Z\}.
$$
这是无穷离散子空间：每个原像点所在的开分支与纤维只交于该点。纤维的全部单点构成无有限子覆盖的开覆盖，所以它不紧，$p$ 不是真映射。定理 106.4 的假设正包含紧集原像紧，这里缺失该条件，故得到无限层并不构成反例。

</div>

## 第一百零七章

<div data-mb-solution="ch107-ex01-answer" data-mb-for="ch107-ex01">

**107.1** 对角线是 $\Delta_S=\{(0,0),(1,1)\}$，补集的两点为 $(0,1),(1,0)$。因为 $0$ 唯一的开邻域是 $S$，任何包含 $(0,1)$ 的积基邻域必须包含 $S\times\{1\}$，其内含对角点 $(1,1)$；任何包含 $(1,0)$ 的积基邻域也必须包含 $\{1\}\times S$，同样含 $(1,1)$。任意开邻域都包含一个这样的积基邻域，所以两个非对角点都没有避开对角线的开邻域，补集不是开集，$\Delta_S$ 不闭。这与定理 107.1 相符：不同的两点 $0,1$ 无法用不交开邻域分别包含，因此 $S$ 不是 Hausdorff 空间。

</div>

<div data-mb-solution="ch107-ex02-answer" data-mb-for="ch107-ex02">

**107.2** 令 $E=\{x\in\mathbb R:f(x)=g(x)\}$。实直线是 Hausdorff 空间，且 $f,g$ 连续，由推论 107.2，$E$ 在 $\mathbb R$ 中闭。题设给 $\mathbb Q\subseteq E$，而 $\mathbb Q$ 在实直线中稠密，故 $\mathbb R=\overline{\mathbb Q}\subseteq E$。因而 $f(x)=g(x)$ 对每个实数都成立。若目标改为不可分空间 $Y=\{0,1\}$，其开集只有空集与整个空间，定义 $F$ 恒为零，定义 $G$ 在有理点为零、其余点为一。这两个函数因目标拓扑的特殊性均连续，并且在稠密集 $\mathbb Q$ 上一致，但在任何无理点不同。此时相等集 $\mathbb Q$ 不是实直线中的闭集，恰好破坏了上述证明的第一步。

</div>

<div data-mb-solution="ch107-ex03-answer" data-mb-for="ch107-ex03">

**107.3** 图可写为
$$
\Gamma_f=\{(x,y)\in\mathbb R^2:x^2y=1\}\cup\{(0,0)\}.
$$
连续多项式 $(x,y)\mapsto x^2y$ 对闭集 $\{1\}$ 的原像闭，另一个单点也是闭集，所以图闭。取序列 $x_n=1/n$，则 $x_n\to0$，但 $f(x_n)=n^2$，不趋于 $f(0)=0$，故函数不连续。在零的任意开邻域里，全部足够大的 $n$ 都有 $x_n$ 属于该邻域，因而其函数值集合无界。实直线中的每个紧集必有界，所以零点不存在一个开邻域使其像包含于某个紧子集。命题 107.6 的局部紧值条件正好在零点失败，并不与闭图反例矛盾。

</div>

<div data-mb-solution="ch107-ex04-answer" data-mb-for="ch107-ex04">

**107.4** 对固定 $a\in[0,1]$，考虑
$$
G_-=\Gamma_f\cap(X\times[0,a]),\qquad
G_+=\Gamma_f\cap(X\times[a,1]).
$$
它们在各自的积子空间内闭，且两个目标区间均紧。由紧目标的闭投影性质，第一投影 $\pi_X(G_-)=\{x:f(x)\le a\}$ 与 $\pi_X(G_+)=\{x:f(x)\ge a\}$ 都在 $X$ 中闭。取补集得到 $f^{-1}((a,1])$ 与 $f^{-1}([0,a))$ 都开。这两类区间（配合空集及整个目标）构成 $[0,1]$ 通常子空间拓扑的一个子基；任何目标开集都可由它们的有限交、任意并得到。逆像保持这些运算，故任意开集的原像都开，即 $f$ 连续。

</div>

<div data-mb-solution="ch107-ex05-answer" data-mb-for="ch107-ex05">

**107.5** 对固定 $x\in\mathbb R$，令 $U=(x-1,x+1)$。若 $t\in U$，则 $|t|\le |x|+|t-x|<|x|+1$，所以
$$
|f(t)|\le1+t^2\le1+(|x|+1)^2=:M_x.
$$
因此 $f(U)\subseteq[-M_x,M_x]$，这是一个闭有界实区间，故紧。由于题设给出图闭，将 $f$ 限制到 $U$ 并将目标缩小到 $[-M_x,M_x]$，所得图在相应积子空间中闭。定理 107.4 推出这个限制连续；复合到实直线的包含映射后，得到 $f|_U:U\to\mathbb R$ 连续。对每个 $x$ 都可这样取开邻域，故开覆盖检验给 $f$ 在整条实直线上连续。这也逐步验证了命题 107.6 的条件。

</div>

## 第一百零八章

<div data-mb-solution="ch108-ex01-answer" data-mb-for="ch108-ex01">

**108.1** 在 $X=[0,1]$ 中，$[0,\delta)$（$0<\delta<1$）构成零的一组开邻域基，且在 $D$ 内的部分是 $(0,\delta)$。由于平方函数在正半轴严格递增，对应函数值为 $(0,\delta^2)$，在目标 $[0,1]$ 中的闭包为 $[0,\delta^2]$。它们的交是 $\{0\}$，故 $C_f(0)=\{0\}$。同理，$(1-\delta,1]$ 是一点的开邻域基，对应值的闭包是 $[(1-\delta)^2,1]$；取交得到 $C_f(1)=\{1\}$。而对内点 $t\in D$，$f$ 连续，已有 $C_f(t)=\{t^2\}$。由定理 108.3，存在唯一延拓 $F:[0,1]\to[0,1]$，其全体值就是 $F(t)=t^2$（特别地新增端点值为零、一）。

</div>

<div data-mb-solution="ch108-ex02-answer" data-mb-for="ch108-ex02">

**108.2** 目标的两个单点都开，其原像分别为 $(0,\infty)$ 和 $(-\infty,0)$，在 $D$ 中开，因而 $f$ 连续。零的任意开邻域都包含一个关于零对称、半径严格为正的区间，所以既有正实数也有负实数。由此对任意 $U\in\mathcal N_X(0)$，有
$$
f(D\cap U)=\{-1,1\},\qquad
\overline{f(D\cap U)}^{\,Y}=\{-1,1\}.
$$
取遍所有这样的邻域，交仍为两个点，故 $C_f(0)=\{-1,1\}$。目标为有限离散空间，紧且 Hausdorff，但该聚集值集不是单点，依据定理 108.3，连续延拓不存在。直接来看，任何选定的新值都会与从另一侧逼近零的常值函数值冲突。

</div>

<div data-mb-solution="ch108-ex03-answer" data-mb-for="ch108-ex03">

**108.3** 在 $X=[0,1]$ 中，$[0,\delta)$（$0<\delta<1$）为零的开邻域基。对应集合为 $D\cap[0,\delta)=(0,\delta)$，倒数函数的像恰为 $(1/\delta,\infty)$，在目标实直线中的闭包是 $[1/\delta,\infty)$。因此
$$
C_f(0)=\bigcap_{0<\delta<1}[1/\delta,\infty)=\varnothing,
$$
因为对任意给定有限实数 $y$，可以取足够小的正 $\delta$ 使 $1/\delta>y$，将其排除。这里目标不紧，故不能援引引理 108.2 保证纤维非空。与正弦振荡产生多个有限聚集值不同，此处函数值随着输入趋于零而逃向正无穷，连一个有限聚集值也没有，所以不能在原实值目标中添加连续延拓值。

</div>

<div data-mb-solution="ch108-ex04-answer" data-mb-for="ch108-ex04">

**108.4** 固定 $x\in\mathbb R$ 以及 $0<\delta\le1$，取 $U=(x-\delta,x+\delta)$。对任意 $q,r\in\mathbb Q\cap U$，有 $|q-r|<2\delta$，且 $|q+r|\le|q-x|+|r-x|+2|x|\le2|x|+2\delta$，所以
$$
|f(q)-f(r)|=|q-r|\,|q+r|\le4\delta(|x|+1).
$$
由此 $\operatorname{diam} f(\mathbb Q\cap U)\le4\delta(|x|+1)$。对任意 $\varepsilon>0$，选 $0<\delta<\min(1,\varepsilon/(4(|x|+1)))$，便有直径小于 $\varepsilon$，故 $\omega_f(x)=0$。这对所有 $x$ 成立，且目标 $\mathbb R$ 完全，于是定理 108.5 给出连续延拓。实值多项式 $F(x)=x^2$ 已满足延拓条件，由唯一性，它正是该定理得到的函数。

</div>

<div data-mb-solution="ch108-ex05-answer" data-mb-for="ch108-ex05">

**108.5** 对固定实数 $x$，在邻域 $U=(x-\delta,x+\delta)$ 内，$f(\mathbb Q\cap U)=\mathbb Q\cap U$，直径不超过 $2\delta$，故令 $\delta\to0^+$ 即得所有点的局部振幅为零。若存在连续延拓 $F:\mathbb R\to\mathbb Q$，选一列有理数 $q_n\to\sqrt2$。连续性要求 $F(q_n)=q_n$ 在通常度量的 $\mathbb Q$ 中收敛到 $F(\sqrt2)$。通过连续的包含映射 $\mathbb Q\hookrightarrow\mathbb R$，这也是实直线中的收敛。但该序列在实直线中极限为 $\sqrt2$，由实直线的 Hausdorff 性，极限唯一，所以必须有 $F(\sqrt2)=\sqrt2$，与 $F(\sqrt2)\in\mathbb Q$ 矛盾。由此可见零振幅只保证合适邻域中的函数值形成 Cauchy 过程，不完全的目标可能缺少其极限。

</div>

## 第一百零九章

<div data-mb-solution="ch109-ex01-answer" data-mb-for="ch109-ex01">

**109.1** 对任意实直线开集 $U$，若 $0\in U$ 则 $f^{-1}(U)=\mathbb R$，否则为空。两者皆开，故 $f$ 连续。任意闭集 $C$ 的像，在 $C$ 为空时为空，否则为闭单点 $\{0\}$，故 $f$ 是闭映射。然而任取非空开区间，例如 $(0,1)$，像为 $\{0\}$，在通常实直线中不开，因此 $f$ 不是开映射。取 $B=\mathbb R\setminus\{0\}$，计算
$$
f^{-1}(\operatorname{cl}_{\mathbb R}B)=f^{-1}(\mathbb R)=\mathbb R,
\qquad
\operatorname{cl}_{\mathbb R} f^{-1}(B)=\operatorname{cl}_{\mathbb R}\varnothing=\varnothing.
$$
两边不同，说明连续加闭并不足以交换原像与闭包，开性条件不能被闭性替代。

</div>

<div data-mb-solution="ch109-ex02-answer" data-mb-for="ch109-ex02">

**109.2** 包含映射连续，因为目标开集 $U$ 的原像就是 $U\cap(0,1)$，按定义为子空间开集。又因为 $(0,1)$ 本身在 $\mathbb R$ 中开，其任一子空间开集亦在 $\mathbb R$ 中开；包含映射的像就是原集合，所以 $i$ 也是开映射。可是 $A=(0,1)$ 是定义域的整个空间，因而在定义域中闭，而其像 $(0,1)$ 在 $\mathbb R$ 中不闭。这证明 $i$ 不闭。相应的两个闭包表达式为
$$
i(\operatorname{cl}_{(0,1)}A)=(0,1),\qquad
\operatorname{cl}_{\mathbb R}i(A)=[0,1].
$$
连续性所保证的包含是严格的；如果还满足闭映射条件才能由命题 109.3 推出等式。

</div>

<div data-mb-solution="ch109-ex03-answer" data-mb-for="ch109-ex03">

**109.3** 任意 $X$ 的开集 $U$ 的原像为 $U\times Y$，在积拓扑中开，故 $\pi_X$ 连续。对任意积空间中的开集 $O$，逐点取积矩形基邻域可将 $O$ 写为非空开矩形 $U_i\times V_i$ 的并（若 $O=\varnothing$，像显然开）。每个 $V_i$ 非空，所以矩形的第一投影是开集 $U_i$；取并即得 $\pi_X(O)$ 开。又因 $Y$ 非空，对每个 $x\in X$ 至少存在一个 $(x,y)$，证明满射。对任意 $B\subseteq X$，
$$
\pi_X^{-1}(B)=B\times Y,\qquad
\operatorname{cl}_{X\times Y}(B\times Y)=\operatorname{cl}_X B\times Y
$$
由连续开映射的原像交换公式得出。这个论证只用积拓扑与开性，不要求 $Y$ 紧；紧性在证明闭投影时才是另一项充分条件。

</div>

<div data-mb-solution="ch109-ex04-answer" data-mb-for="ch109-ex04">

**109.4** 取
$$
A=\{(x,y)\in\mathbb R^2:xy=1\}.
$$
连续乘积函数 $(x,y)\mapsto xy$ 将其表示为闭单点 $\{1\}$ 的原像，故 $A$ 闭。对每个 $x\ne0$，点 $(x,1/x)$ 属于 $A$；若 $x=0$，方程不可能成立。因此 $\pi(A)=\mathbb R\setminus\{0\}$，不是实直线的闭集，故 $\pi$ 不是闭映射。在这个具体闭集上，
$$
\pi(\operatorname{cl}_{\mathbb R^2} A)=\mathbb R\setminus\{0\},
\qquad
\operatorname{cl}_{\mathbb R}\pi(A)=\mathbb R.
$$
由此直接得到像闭包交换失败。虽然 $\pi$ 连续开并满射，但这些性质并不强制闭性；此处源的第二坐标方向非紧。

</div>

<div data-mb-solution="ch109-ex05-answer" data-mb-for="ch109-ex05">

**109.5** $\pi$ 连续且开，由 $\mathbb Q$ 在 $\mathbb R$ 中稠密及原像闭包交换，
$$
\operatorname{cl}_{\mathbb R^2}\pi^{-1}(\mathbb Q)
=\pi^{-1}(\operatorname{cl}_{\mathbb R}\mathbb Q)
=\pi^{-1}(\mathbb R)=\mathbb R^2.
$$
所以 $\pi^{-1}(\mathbb Q)=\mathbb Q\times\mathbb R$ 稠密。由于闭单点 $\{0\}$ 在实直线中内部为空，它无处稠密，按推论 109.4 得原像 $\{0\}\times\mathbb R$ 也无处稠密。直接来看，该竖线闭，而任何包含其点的开矩形都有其他第一坐标，故内部为空。相反水平直线 $\mathbb R\times\{0\}$ 同样是无处稠密闭集，第一投影却为 $\mathbb R$，其内部非空，因而不是无处稠密集。这区分了正向像与反向原像的不同传递性质。

</div>

## 第一百一十章

<div data-mb-solution="ch110-ex01-answer" data-mb-for="ch110-ex01">

**110.1** 在通常实直线上，$A$ 的内部和闭包分别为 $(0,1)$、$[0,1]$：内部点存在完全在 $A$ 内的开区间，而端点零、一的每个邻域都碰到 $A$ 及其补集。由定义，
$$
\partial_{\mathbb R} A=[0,1]\setminus(0,1)=\{0,1\}.
$$
这个有限点集本身闭且内部为空，所以它的边界仍为 $\{0,1\}$。补集为 $A^c=(-\infty,0)\cup[1,\infty)$，其内部是 $(-\infty,0)\cup(1,\infty)$，闭包为 $(-\infty,0]\cup[1,\infty)$，相减得到边界 $\{0,1\}$，与 $\partial_{\mathbb R}A$ 完全一致。这亦是公式 (110.1) 的直接结果。

</div>

<div data-mb-solution="ch110-ex02-answer" data-mb-for="ch110-ex02">

**110.2** $A$ 只含有理数，而任何非空实开区间都包含无理数，所以 $A$ 内部为空。每个零的开邻域都含有足够大的 $n$ 对应的 $1/n$，因此零属于闭包，且 $A$ 本身当然属于闭包。反过来若 $x<0$，可取完全处于负半轴的开邻域，避开 $A$。若 $x>0$ 且 $x\notin A$，选 $N$ 使 $1/N<x/2$，则所有 $n\ge N$ 的项都小于 $x/2$；剩余有限个点与 $x$ 的距离均严格为正，可缩小开邻域同时避开它们和 $(0,x/2]$。所以 $x\notin\operatorname{cl}_{\mathbb R} A$。由此
$$
\operatorname{cl}_{\mathbb R} A=A\cup\{0\},\qquad
\partial_{\mathbb R} A=A\cup\{0\}.
$$
但是每个单点的边界就是自身，普通并只给 $A$，没有零。无穷并时新增的极限边界点由闭包捕捉，不能用各边界的简单并替代。

</div>

<div data-mb-solution="ch110-ex03-answer" data-mb-for="ch110-ex03">

**110.3** 在子空间 $D=[0,2]$ 中，$A=[0,1)$ 是相对开集（例如 $A=D\cap(-1,1)$），所以 $\operatorname{int}_D A=A$；其相对闭包为 $D\cap[0,1]=[0,1]$。于是 $\partial_D A=\{1\}$。在母空间中，$A$ 的内部是 $(0,1)$，闭包为 $[0,1]$，故 $\partial_{\mathbb R}A=\{0,1\}$，并有 $D\cap\partial_{\mathbb R}A=\{0,1\}$。零在 $\mathbb R$ 中的任意开邻域都含有负数及小的非负数，因此在那里属于边界；但在 $D$ 内，零有相对开邻域 $[0,1/2)$ 完全包含于 $A$，所以它成为相对内点，而不是相对边界点。点一在两种拓扑下均同时接近集合和其相应补集。

</div>

<div data-mb-solution="ch110-ex04-answer" data-mb-for="ch110-ex04">

**110.4** 有限积的内部和闭包公式给
$$
\operatorname{int}_{\mathbb R^2}M=(0,2)\times(1,3),
\qquad
\operatorname{cl}_{\mathbb R^2}M=[0,2]\times[1,3].
$$
因此由定理 110.5，
$$
\partial_{\mathbb R^2}M=
\bigl(\{0,2\}\times[1,3]\bigr)
\cup\bigl([0,2]\times\{1,3\}\bigr).
$$
点 $(0,2)$ 两个坐标均满足原集合条件，所以属于 $M$，且首坐标为零使它也属于边界。点 $(1,1)$ 的第二坐标不在开区间 $(1,3)$ 内，因此不属于 $M$，但属于边界的下侧。点 $(1,2)$ 的两个坐标均落在各自区间内部，所以属于 $M$ 的内部，当然属于 $M$，但不属于边界。这样同一条矩形边界包含了原集合内的点，也包含原集合外的点。

</div>

<div data-mb-solution="ch110-ex05-answer" data-mb-for="ch110-ex05">

**110.5** 第二投影连续且开；$B$ 在通常实直线中的边界是 $\{1,2\}$，原像为 $\mathbb R\times(1,2]$。由命题 110.6，
$$
\partial_{\mathbb R^2}(f^{-1}(B))
=f^{-1}(\partial_{\mathbb R}B)
=\mathbb R\times\{1,2\}.
$$
对直线上的任意点 $(x,1)$，含它的每个基本矩形开邻域在第二坐标方向都含有一点大于一且小于二，也含有一点小于一；取第一坐标为 $x$，分别得到原像内外的点。同理在 $(x,2)$ 附近，任意基本矩形都含有第二坐标略小于二且大于一的点，以及略大于二的点，又分别位于原像内外。因此两条直线上的点都具有边界的双侧接近性质。由于边界原像等式已排除其他点，所得正是完整边界，而不仅仅是其一个子集。

</div>

## 第一百一十一章

<div data-mb-solution="ch111-ex01-answer" data-mb-for="ch111-ex01">

**111.1** 在整数线序中取两条开射线 $U=(-\infty,1)_{\mathbb Z}=\{n:n\le0\}$ 和 $V=(0,\infty)_{\mathbb Z}=\{n:n\ge1\}$。它们分别含零、一，因此非空；又没有整数严格介于零与一之间，所以二者不交。每个整数都满足 $n\le0$ 或 $n\ge1$，因而两者并为全体整数。这就是序拓扑中的一个分离，故整数集不连通。它不满足稠密次序条件；但满足上确界性质。确实，若 $A\subseteq\mathbb Z$ 非空，以整数 $M$ 为上界，则非空自然数集 $\{M-a:a\in A\}$ 有最小元 $k$，相应 $M-k$ 就是 $A$ 的最大元，当然也是其最小上界。

</div>

<div data-mb-solution="ch111-ex02-answer" data-mb-for="ch111-ex02">

**111.2** $A$ 的有理上界恰为
$$
R=\{r\in\mathbb Q:r>\sqrt2\}.
$$
若 $r>\sqrt2$，它显然大于所有 $A$ 中的数；若 $r<\sqrt2$，由有理数的拓扑稠密性可选有理数 $q$ 介于它与 $\sqrt2$ 之间，故 $r$ 不是上界。因为 $\sqrt2$ 无理，不存在相等的有理情况。任给 $r\in R$，还能取有理数 $r'$ 满足 $\sqrt2<r'<r$，故 $R$ 无最小元。这一子集没有有理上确界。令 $D=\{q\in\mathbb Q:q<\sqrt2\}$。每个 $q\in D$ 都能找到更大的 $q'\in D$，对应左射线含 $q$ 且仍在 $D$ 内，因此 $D$ 开；同理 $R$ 由右射线证明开。两者非空、不交、并为 $\mathbb Q$，构成所需分离。

</div>

<div data-mb-solution="ch111-ex03-answer" data-mb-for="ch111-ex03">

**111.3** 对任意 $0<u<v\le1$，$w=(u+v)/2$ 满足 $u<w<v$ 且仍在 $(0,1]$ 中，所以限制次序稠密。设 $A\subseteq J$ 非空且有 $J$ 中的上界 $b$。选取 $a\in A$，由实数上确界性质，$c=\sup_{\mathbb R}A$ 存在且 $0<a\le c\le b\le1$，因此 $c\in J$。又任何 $J$ 中的上界也是实数中的上界，所以不可能小于 $c$，故 $c$ 仍为 $A$ 在 $J$ 中的上确界。这样 $J$ 是线序连续统，由定理 111.3 在其自身序拓扑中连通。由于 $J$ 次序凸，由引理 111.5 该拓扑等于从实线继承的子空间拓扑，因此 $J$ 在通常的相对拓扑中也连通。

</div>

<div data-mb-solution="ch111-ex04-answer" data-mb-for="ch111-ex04">

**111.4** 点 $-1,1$ 都属于 $J=\mathbb R\setminus\{0\}$，但二者之间的零不属于 $J$，故 $J$ 不是次序凸集。它也不连通，因为
$$
J=(-\infty,0)\ \cup\ (0,\infty)
$$
是两个非空、不交、在 $J$ 中相对开的集合的并，构成分离。相反，若 $u,v\in[0,1)$、$u<w<v$，则 $0\le u<w<v<1$，故 $w\in[0,1)$，证明了次序凸性。实数是线序连续统，所以按定理 111.6，$[0,1)$ 连通。右端点一未被包含只是区间结束的位置，不形成两个集合内点之间的缺口；因此半开区间的这一缺失与在整条直线内部删去零本质不同。

</div>

<div data-mb-solution="ch111-ex05-answer" data-mb-for="ch111-ex05">

**111.5** 设 $x_1,x_2\in X$ 使 $f(x_1)=-2,f(x_2)=3$。由 $X$ 连通且 $f$ 连续，其像 $f(X)$ 在实直线中连通，故由命题 111.4 它次序凸。任取 $c$ 满足 $-2<c<3$，次序凸性迫使 $c\in f(X)$；两个端点本来已经在像中。因此 $[-2,3]\subseteq f(X)$。若没有连通性，取离散两点空间 $X=\{a,b\}$，定义 $f(a)=-2,f(b)=3$。因为源为离散空间，所有开集的原像都开，故 $f$ 连续；但像仅为两点 $\{-2,3\}$，例如一点零不在像中。此时中间值结论失败，说明连通性是一项实质性假设。

</div>

## 第一百一十二章

<div data-mb-solution="ch112-ex01-answer" data-mb-for="ch112-ex01">

**112.1** 函数在三个分段上分别为常值零、一、三，这些段从左到右的函数值不减，且跳跃处选择右段的值，因此全函数单调不减。由单侧极限公式，在零处左边恒为零，右边足够近时恒为一，故
$$
L_f(0)=0,\qquad R_f(0)=1,\qquad J_f(0)=1.
$$
在一点处，左边足够近时恒为一，右边恒为三，所以
$$
L_f(1)=1,\qquad R_f(1)=3,\qquad J_f(1)=2.
$$
两处跳跃宽度严格为正，故均不连续。对于任何 $t\notin\{0,1\}$，它有一个足够小的开邻域完全位于某个常值段内，因而函数在该点连续。因此全部不连续点恰为 $\{0,1\}$。

</div>

<div data-mb-solution="ch112-ex02-answer" data-mb-for="ch112-ex02">

**112.2** 任取 $m$ 个不同的内部点，其跳跃宽度均至少为 $1/2$，并将它们按从小到大排列。由正文的跳跃宽度总和估计，
$$
m/2\le\sum_{j=1}^m J_f(x_j)\le f(1)-f(0)=5.
$$
所以 $m\le10$。若有十一或更多个这样的点，取其中十一点即矛盾，故总数至多十个。该结论没有给所有严格小于 $1/2$ 的正跳跃宽度规定一个有限的总点数上界。例如定义
$$
g(t)=\frac92t+\sum_{n=1}^{\infty}2^{-n-1}\mathbf 1_{[1-1/(n+1),\,1]}(t)
\quad (0\le t\le1).
$$
级数非负有界并收敛，各项均不减，所以 $g$ 不减；$g(0)=0,g(1)=9/2+1/2=5$。每个不同的内部点 $1-1/(n+1)$ 都有恰为 $2^{-n-1}<1/2$ 的跳跃（其他阶梯的跳点只向一点聚集，故在该固定点足够小的邻域内没有其他跳点）。所以达到端点总增长五的函数仍可具有无穷多个小跳跃。

</div>

<div data-mb-solution="ch112-ex03-answer" data-mb-for="ch112-ex03">

**112.3** 如果 $0<s<t\le1$，则 $f(s)=s<t=f(t)$；如果 $s=0<t$，则 $f(s)=-1<t=f(t)$。故函数严格递增，当然也单调不减。零的右侧值集合为 $(0,1]$，其下确界为零，所以由单侧极限公式，
$$
\lim_{t\to0^+}f(t)=0\ne f(0)=-1.
$$
这证明函数在左端点不连续。取子区间 $[0,1/2]$，端点函数值为 $-1,1/2$，而中间值 $-1/2$ 介于两者之间。区间内只有零点的函数值为负一，其余点函数值都严格为正，所以没有任何点取值 $-1/2$。因此中间值性质明确失败，符合定理 112.4。

</div>

<div data-mb-solution="ch112-ex04-answer" data-mb-for="ch112-ex04">

**112.4** 多项式 $t^3$ 连续。若 $s<t$，则
$$
t^3-s^3=(t-s)(t^2+ts+s^2)>0,
$$
因为第一因子严格正，第二因子等于 $(t+s/2)^2+3s^2/4$，只在 $s=t=0$ 时为零，与严格不等的前提不符。因此 $f$ 严格递增。端点值为 $-1,1$，由单调性与连续函数的中间值性质，像恰为 $[-1,1]$。命题 112.5 给 $f$ 从该区间到其像为同胚，故反函数 $g(y)=\sqrt[3]{y}$ 连续。导数 $f'(0)=0$ 并没有妨碍这个结论，因为证明只依赖严格单调性与连续性，未要求导数不为零或反函数可微。

</div>

<div data-mb-solution="ch112-ex05-answer" data-mb-for="ch112-ex05">

**112.5** 负半轴上像为 $(-\infty,0)$，非负半轴上像为 $[1,\infty)$，所以
$$
f(\mathbb R)=(-\infty,0)\cup[1,\infty).
$$
函数在两个分段中都严格递增，且前段所有函数值小于后段所有函数值，因此全局严格递增。其反函数为
$$
g(y)=\begin{cases}
y,&y<0,\\
y-1,&y\ge1,
\end{cases}
\qquad y\in f(\mathbb R).
$$
两个分支是像空间中的开子集（特别地 $[1,\infty)$ 可写为该像空间与 $(1/2,\infty)$ 的交），且各限制连续，由开覆盖检验 $g$ 连续。这也可以直接应用命题 112.5。然而原函数在零的左右极限分别为零、一，零处函数值为一，跳跃宽度为一，故原函数不连续。连续反函数并不强制原函数也连续。

</div>

## 第一百一十三章

<div data-mb-solution="ch113-ex01-answer" data-mb-for="ch113-ex01">

**113.1** 对每个 $n\ge1$，令
$$
F_n=\bigcap_{j=1}^{n}C_j.
$$
它是有限个闭集之交，因此闭；有限交非空的假设保证 $F_n$ 非空。又 $F_{n+1}=F_n\cap C_{n+1}\subseteq F_n$，故形成递减闭集列。由可数紧致性的递减闭集判据，存在 $x\in\bigcap_n F_n$。对每个固定 $j$，$x\in F_j$ 蕴含 $x\in C_j$，所以 $x\in\bigcap_j C_j$。反过来任何属于每个 $C_j$ 的点也属于每个有限交 $F_n$，故两个总交实际相等，所需总交非空得到证明。这里没有要求任意两成员已经按包含排序，因为有限初始交将原族变换为递减族。

</div>

<div data-mb-solution="ch113-ex02-answer" data-mb-for="ch113-ex02">

**113.2** 该序列的全部值只有 $1,-1$，且两个值都出现无穷多次，所以任意包含 $1$ 的开邻域都包含无穷多个偶数编号项；包含 $-1$ 的开邻域也都包含无穷多个奇数编号项。因此 $1,-1$ 都是序列聚集点。对于任意 $x\notin\{-1,1\}$，取半径小于 $\min(|x-1|,|x+1|)$ 的开球，完全不含任何序列项，故 $x$ 不是序列聚集点。全部聚集点因此为 $\{-1,1\}$。然而值域集合 $A=\{-1,1\}$ 本身没有积聚点：对其中任一点可取只含该点、不含另一点的小区间；对外点可取避开整个 $A$ 的区间。这说明序列聚集点计数的是指标出现次数，而集合积聚点只考虑不同于所讨论点的集合元素，两者在重复序列中不相同。

</div>

<div data-mb-solution="ch113-ex03-answer" data-mb-for="ch113-ex03">

**113.3** 令
$$
U_n=X\setminus\{x_j:j\ge n\},\qquad n\ge1.
$$
在离散拓扑中每个子集均开，因此 $U_n$ 开。这些开集递增。若 $x$ 不在所选点列中，则它属于每个 $U_n$；若 $x=x_j$ 对某个 $j$，由各点互不相同，知 $x_j\in U_{j+1}$。因此 $(U_n)$ 确实覆盖整个 $X$。任取有限多个覆盖成员，下标有一个最大值 $N$，因递增性，它们的并就是 $U_N$。然而 $x_N\notin U_N$，故这个并不可能覆盖 $X$。这就构造了无有限子覆盖的可数开覆盖，证明无限离散空间不可数紧致，无需假设 $X$ 本身只有可数多个点。

</div>

<div data-mb-solution="ch113-ex04-answer" data-mb-for="ch113-ex04">

**113.4** 由可数紧致性的聚集点判据，任意序列 $(x_n)$ 都有聚集点 $x$。第一可数性给 $x$ 的可数开邻域基 $(U_j)$，令 $V_k=\bigcap_{j=1}^{k}U_j$，则 $(V_k)$ 为递减开邻域基。因为每个 $V_k$ 包含无穷多个指标所对应的项，可先选 $n_1$ 使 $x_{n_1}\in V_1$，再递归选 $n_k>n_{k-1}$ 使 $x_{n_k}\in V_k$；这样的下标必存在，因小于等于 $n_{k-1}$ 的指标只有有限个。所得 $x_{n_k}$ 是子列。最后对任意 $x$ 的开邻域 $O$，由邻域基性质有固定 $j$ 使 $U_j\subseteq O$。于是每个 $k\ge j$ 都满足
$$
x_{n_k}\in V_k\subseteq U_j\subseteq O.
$$
故子列收敛到 $x$。构造保证控制了所有开邻域，而非只控制随意选择的可数邻域族。

</div>

<div data-mb-solution="ch113-ex05-answer" data-mb-for="ch113-ex05">

**113.5** 对正整数 $n$ 定义 $U_n=f^{-1}((-n,n))$。由于 $f$ 连续，这些函数逆像均是 $X$ 中开集，且它们随 $n$ 递增。对任何 $x\in X$，其像 $f(x)$ 是有限实数，因此可选正整数 $n>|f(x)|$，有 $x\in U_n$，所以 $U_n$ 覆盖 $X$。可数紧致性给有限个指标 $n_1,\ldots,n_k$ 的子覆盖。若 $X$ 非空取其中最大值 $N$，递增性给 $U_N=X$，因此 $|f(x)|<N$ 对所有 $x$ 成立，证明 $f$ 有界。若 $X$ 为空则任意函数都真空地有界。整个证明只使用源空间的可数紧致性、连续映射的开集逆像性质以及实数可被这些区间覆盖，没有使用源空间的任何度量。

</div>

## 第一百一十四章

<div data-mb-solution="ch114-ex01-answer" data-mb-for="ch114-ex01">

**114.1** 每个 $U_n$ 含中心 $3n$，故非空。给任意 $x\in\mathbb R$，取其开邻域 $(x-1,x+1)$。若它与 $U_n$ 相交，则 $3n<x+2$ 且 $3n>x-2$，只有有限个正整数 $n$ 满足，故该族局部有限。定义
$$
g_n(x)=\max(0,1-|x-3n|).
$$
它连续，非负，且在 $x=3n$ 取一、在 $U_n$ 外取零。因此函数
$$
f(x)=\sum_{n=1}^{\infty}n g_n(x)
$$
定义良好且连续，因为在每个点的上述小邻域内只有有限个函数可能非零，恰是有限连续和。由于各项非负且 $f(3n)\ge n$，该连续函数无界。所以实直线不是伪紧致空间，这正是定理 114.2 的开集到函数的构造。

</div>

<div data-mb-solution="ch114-ex02-answer" data-mb-for="ch114-ex02">

**114.2** 定义 $f:(0,1)\to\mathbb R$ 为 $f(x)=1/x$，它在定义域内连续。取 $x_n=1/(n+1)$（$n\ge1$），则 $f(x_n)=n+1$ 无界，所以 $X$ 不伪紧致。一个无有限子覆盖的可数开覆盖是
$$
U_n=(1/(n+1),1)\qquad(n\ge1).
$$
任意 $x>0$ 均满足 $1/(n+1)<x$ 对某个充分大的 $n$，故这些开集并为 $(0,1)$。又 $U_n$ 递增，任意有限个覆盖成员的并等于其中最大下标所对应的 $U_N$，它不包含点 $1/(N+1)$（该点属于 $X$）。因此这些开集无有限子覆盖，证明 $X$ 也不可数紧致。这两个反例都反映了零没有包含在定义域内，而可以从域内不断趋近它。

</div>

<div data-mb-solution="ch114-ex03-answer" data-mb-for="ch114-ex03">

**114.3** 对任意固定点 $x$，取开邻域 $N=B(x,\varepsilon/12)$。若 $N$ 同时与 $B(x_i,\varepsilon/3)$、$B(x_j,\varepsilon/3)$ 相交，其中 $i\ne j$，分别选交点 $p,q$。则
$$
d(x_i,x_j)
\le d(x_i,p)+d(p,x)+d(x,q)+d(q,x_j)
<\frac{\varepsilon}{3}+\frac{\varepsilon}{12}
+\frac{\varepsilon}{12}+\frac{\varepsilon}{3}
=\frac{5\varepsilon}{6}<\varepsilon.
$$
这与假设矛盾，故 $N$ 至多碰到一个所给开球。于是球族局部有限，每个球非空且含相应中心。因为度量空间完全正则，由定理 114.2 可知这样的可数无穷局部有限非空开集族排除伪紧致性。也可在这些开球内用距离构造峰函数，再作局部有限加权和，得到无界连续实函数。

</div>

<div data-mb-solution="ch114-ex04-answer" data-mb-for="ch114-ex04">

**114.4** 序列 $x_n=1/n$ 在实线中收敛到零，所以是 Cauchy 序列，但零不属于 $(0,1]$，故在这个子空间内没有极限。对固定 $x\in X$，
$$
g(x)=\lim_n |x-1/n|=|x|=x.
$$
第一等式的极限由 $1/n\to0$ 及绝对值连续得到。因为 $x>0$，所以 $g(x)>0$，它连续，倒数函数 $f(x)=1/g(x)=1/x$ 在整个 $X$ 上连续。沿原序列 $f(x_n)=n$，不可能有有限的统一上界。这就明确验证了完备性证明所用的构造：$g$ 在整个空间没有零点，却在趋向缺失极限的 Cauchy 序列上的值趋于零，故连续倒数会无界。

</div>

<div data-mb-solution="ch114-ex05-answer" data-mb-for="ch114-ex05">

**114.5** 首先 $X$ 在实直线中闭。若 $y\notin X$ 且 $y<0$ 或 $y>1$，可取足够小邻域避开 $[0,1]$。若 $0<y\le1$ 且 $y\ne1/n$，选 $N$ 使 $1/N<y/2$，此后所有序列项均小于 $y/2$；而前 $N-1$ 个点都与 $y$ 不同，有限多个正距离取最小值仍正，故能取开邻域同时避开这些点及全部尾项。由于零已在 $X$ 中，以上覆盖所有外点，补集开。$\mathbb R$ 完备，闭子空间也完备，因此 $X$ 完备。再给任意 $\varepsilon>0$，选 $N$ 使 $1/N<\varepsilon$，则 $B_X(0,\varepsilon)$ 包含零及所有 $1/n$（$n\ge N$），剩余有限多个点各取自身为中心的半径 $\varepsilon$ 开球即可覆盖。故 $X$ 全有界。由定理 114.5，$X$ 紧，也伪紧致。

</div>

## 第一百一十五章

<div data-mb-solution="ch115-ex01-answer" data-mb-for="ch115-ex01">

**115.1** 两个纤维分别为 $q^{-1}(\{0\})=\{a,b\}$ 与 $q^{-1}(\{1\})=\{c\}$。饱和运算将与给定集合相交的整个纤维加入，所以
$$
\operatorname{sat}_q(\{a\})=\{a,b\},\qquad
\operatorname{sat}_q(\{a,c\})=\{a,b,c\},\qquad
\operatorname{sat}_q(\{b\})=\{a,b\}.
$$
一个集合饱和当且仅当它是某些完整纤维的并，这里只有两条纤维，因此全体饱和子集恰为 $\varnothing,\{a,b\},\{c\},\{a,b,c\}$。这也可直接由命题 115.1 检验：它们分别是 $\varnothing,\{0\},\{1\},\{0,1\}$ 的原像，没有其他不同的原像集合。

</div>

<div data-mb-solution="ch115-ex02-answer" data-mb-for="ch115-ex02">

**115.2** 端点商的唯一非单点纤维是 $\{0,1\}$。开区间 $U=(0,1/2)$ 不碰到端点纤维，所以自身饱和，即 $\operatorname{sat}_q(U)=U$。由于 $U$ 在 $[0,1]$ 中相对开，按饱和判据，$q(U)$ 在商空间中开。相对开集 $V=[0,1/2)$ 含零却不含一，于是
$$
\operatorname{sat}_q(V)=[0,1/2)\cup\{1\}.
$$
这一集合在 $[0,1]$ 中不开放（点一没有完全包含在该集合内的相对开邻域），所以 $q(V)$ 不开。区别并非两集合的原始开性，而在于端点粘合要求邻域同时照顾两份代表元，第二个集合加上另一端后的饱和集失去了开性。

</div>

<div data-mb-solution="ch115-ex03-answer" data-mb-for="ch115-ex03">

**115.3** $F=\{0,1/2\}$ 碰到非单点纤维 $\{0,1\}$，所以
$$
\operatorname{sat}_q(F)=\{0,1/2,1\},
$$
是 $[0,1]$ 中有限个闭单点之并，因而闭。由商拓扑的闭集判据，$q(F)$ 在商空间中闭。另取 $A=(0,1)$，它只包含单点纤维而不与端点纤维相交，故饱和。它在 $[0,1]$ 中相对开，因此定理 115.4 给限制 $q|_A:A\to q(A)$ 为商映射。这里限制还为单射，因为 $A$ 内任何两个不同点均未被识别；连续的双射商映射的反函数连续，故这一限制实际是同胚，符合端点商仅改变两端的几何理解。

</div>

<div data-mb-solution="ch115-ex04-answer" data-mb-for="ch115-ex04">

**115.4** 令 $F=\{(1,0)\}\cup\{(1,1/n):n\ge1\}$。它在第一分支闭，因为对应实子集是收敛数列及其极限，而第一分支是离散和中的闭子空间，所以 $F$ 在整个源空间中闭。由于非零对应点两两识别、两个原点并不识别，饱和集为
$$
\operatorname{sat}_q(F)=F\cup\{(2,1/n):n\ge1\}.
$$
在第二个分支中，序列 $(2,1/n)$ 收敛到 $(2,0)$，而该原点没有属于饱和集。因此饱和集不闭。由定理 115.2，$q(F)$ 不闭，商映射 $q$ 并不是闭映射。此前已经证明它为开映射，所以这是开商映射不必闭的具体例子。

</div>

<div data-mb-solution="ch115-ex05-answer" data-mb-for="ch115-ex05">

**115.5** 若 $V\subseteq Y$ 开，则原像由连续性开；若 $q^{-1}(V)$ 开，则因 $q$ 开且满射，$V=q(q^{-1}(V))$ 也开。所以 $q$ 满足商拓扑判据。现取 $y\ne y'$，分别选原像 $x,x'$。由于 $(x,x')\notin R_q$，且 $R_q$ 闭，积拓扑给开矩形 $U\times U'$ 包含 $(x,x')$ 并避开 $R_q$。开映射性在这里保证 $q(U)$、$q(U')$ 为目标中的开集，分别包含 $y,y'$。若二者有公共点 $z$，则可找到 $u\in U,u'\in U'$ 分别映到 $z$，于是 $(u,u')\in R_q$，与矩形的选取矛盾。故 $q(U)$ 与 $q(U')$ 是两个不交开邻域，证明 $Y$ Hausdorff。仅知道 $q$ 连续时，不能自动把 $U,U'$ 的像当成开邻域。

</div>

## 第一百一十六章

<div data-mb-solution="ch116-ex01-answer" data-mb-for="ch116-ex01">

**116.1** 在加法群中，$\{t+\mathbb Z:t\in U\}$ 的完整原像是所有 $U$ 的整数平移之并。因此
$$
q^{-1}(q(U))=U+\mathbb Z=\bigcup_{n\in\mathbb Z}(n,n+1/4).
$$
若某个 $x$ 属于该并，则它与某个 $u\in U$ 的差为整数，因此两者在同一个陪集；反过来具有同一个陪集的 $x,u$ 的差必为整数，于是 $x$ 在某一平移区间中。这一并是实直线中任意多个开区间之并，所以开，故 $q(U)$ 在模整数商空间中开。这个计算正好展示了陪集商的开性来源：每个整数平移保持开集，饱和运算仅将这些平移取并。

</div>

<div data-mb-solution="ch116-ex02-answer" data-mb-for="ch116-ex02">

**116.2** $2\mathbb Z$ 的补集可写成所有开区间 $(2n,2n+2)$ 的并（$n\in\mathbb Z$），故它闭。但零的任意实开邻域含非零且绝对值小于二的点，其中没有其他偶整数，所以没有包含于 $2\mathbb Z$ 的零的开邻域，该子群不开。定理 116.2 给 $\mathbb R/(2\mathbb Z)$ Hausdorff，而开子群与离散商的等价性说明该商并非离散。考虑连续加法群到乘法圆群的同态 $\varphi(t)=e^{\pi i t}$，它满射且核恰为 $2\mathbb Z$，因此诱导连续双射
$$
\bar\varphi(t+2\mathbb Z)=e^{\pi i t}.
$$
每个陪集都能在紧区间 $[0,2]$ 中选代表元，所以 $\mathbb R/(2\mathbb Z)$ 紧。目标圆周为 Hausdorff，故此连续双射是同胚，同时保持群运算，因此为拓扑群同构。

</div>

<div data-mb-solution="ch116-ex03-answer" data-mb-for="ch116-ex03">

**116.3** $H=\{(x,y):y=0\}$ 是第二坐标连续投影对闭单点 $\{0\}$ 的原像，故闭；由于加法群 $\mathbb R^2$ 交换，$H$ 自动正规。定义连续满同态 $\varphi:\mathbb R^2\to\mathbb R,\ \varphi(x,y)=y$，其核恰为 $H$，所以诱导
$$
\bar\varphi((x,y)+H)=y
$$
为代数双射和连续群同态。为了证明拓扑同胚，给平面任意开集 $O$；它是非空开矩形的并，任何开矩形 $U\times V$ 的第二投影恰为开集 $V$，因此 $\varphi(O)$ 为开集之并。故 $\varphi$ 开。由商泛性质末尾的开满同态判据，$\bar\varphi$ 也开，因此是拓扑群同构。几何上这是将水平方向全体消去，只保留纵坐标。

</div>

<div data-mb-solution="ch116-ex04-answer" data-mb-for="ch116-ex04">

**116.4** 若 $\sqrt2+\mathbb Q=\mathbb Q$，则因 $\sqrt2$ 属于左侧，必属于 $\mathbb Q$，与 $\sqrt2$ 无理矛盾。因此两个陪集确为不同的代数元素。另一方面 $\mathbb Q$ 是实加法群的稠密子群，任意固定 $t$ 的平移 $t+\mathbb Q$ 也在实线中稠密。若 $V$ 是商空间中的非空开集，则其原像 $q^{-1}(V)$ 是实直线中非空开集且为饱和集。它必碰到每个稠密陪集，并因饱和性包含整条对应陪集。所以它包含整个实直线，$V$ 是整个商空间。这证明商空间只有空集与自身两个开集，任何非空开集必同时含这两个不同陪集，故不存在只包含其中之一的开集。

</div>

<div data-mb-solution="ch116-ex05-answer" data-mb-for="ch116-ex05">

**116.5** 每个整数除以三都有唯一余数零、一或二，因此全体陪集为
$$
0+3\mathbb Z,\quad 1+3\mathbb Z,\quad 2+3\mathbb Z.
$$
因为整数群配离散拓扑，$H$ 自身开（且闭），定理 116.2 后的开子群判据给其陪集空间离散。具体地，每个上述单点的原像都是离散源空间的一部分，故开。因此全部八个子集均为开集。有限离散空间当然 Hausdorff，且任意开覆盖可逐点选一个成员而得到至多三个成员的子覆盖，故紧。自然运算为
$$
(a+3\mathbb Z)+(b+3\mathbb Z)=(a+b)+3\mathbb Z,
$$
按照余数模三计算。单位元为 $0+3\mathbb Z$，一与二互为逆元。这是通常的三元循环群在离散拓扑下的具体实现。

</div>
