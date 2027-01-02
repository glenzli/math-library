# 习题解答

## 第一章

<div data-mb-solution="metric-product-answer" data-mb-for="metric-product">

**解答 1.1.** 最大值为 $0$ 当且仅当两个坐标的距离同时为 $0$。对称性由各坐标度量的对称性得到。对任意 $a,b,c,e\ge0$，$\max(a+c,b+e)\le\max(a,b)+\max(c,e)$，因为左端取最大值的两项都不超过右端。分别应用坐标度量的三角不等式即得 $d$ 的三角不等式。开球是 $B_{d_X}(x,r)\times B_{d_Y}(y,r)$。积中收敛蕴含两个坐标序列最终分别属于各自的半径 $\varepsilon$ 球。若两坐标各自在指标 $N_X,N_Y$ 后进入该球，则当指标不小于 $\max(N_X,N_Y)$ 时，序列项均属于积的半径 $\varepsilon$ 球。

</div>

<div data-mb-solution="metric-convergent-subspace-answer" data-mb-for="metric-convergent-subspace">

**解答 1.2.** 每个 $1/k$ 在 $S$ 中是孤立点。当 $k>1$ 时，取小于该点与两个相邻项距离的最小值的半径。当 $k=1$ 时，取小于 $1-1/2$ 的半径。因此 $A$ 是孤立点单点集之并，所以开。序列 $1/(2n)$ 收敛到 $0$，故 $0\in\overline A$。除0外，不属于 $A$ 的各点是孤立的奇数指标项，它们的单点开球与 $A$ 不交。所以 $\overline A=A\cup\{0\}$。

</div>

<div data-mb-solution="metric-uniform-square-answer" data-mb-for="metric-uniform-square">

**解答 1.3.** 当 $M=0$ 时定义域只有一点，一致连续。若 $M>0$，则在 $[-M,M]$ 上有 $|x^2-y^2|=|x-y||x+y|\le 2M|x-y|$，故可取 $\delta=\varepsilon/(2M)$。对整个 $\mathbb R$，取 $x_n=n$、$y_n=n+1/n$。输入距离为 $1/n\to0$，而 $y_n^2-x_n^2=2+1/n^2$，所以对 $\varepsilon=1$ 任何正的 $\delta$ 都不能满足一致连续性的条件。

</div>

<div data-mb-solution="metric-truncation-answer" data-mb-for="metric-truncation">

**解答 1.4.** 正定性与对称性沿用 $d$。函数 $s\mapsto\min(1,s)$ 单调不减，且对 $a,b\ge0$ 有 $\min(1,a+b)\le\min(1,a)+\min(1,b)$。若有一项不小于 $1$，右端至少为 $1$。若两项均小于1，则右端为 $a+b$。结合这两个性质与 $d$ 的三角不等式可得 $d'$ 的三角不等式。对任意 $0<r<1$，$d'(x,y)<r$ 等价于 $d(x,y)<r$，故小球相同。任意给定的正半径都可缩到小于 $1$，故两种度量诱导相同的拓扑。

</div>

## 第二章

<div data-mb-solution="topology-finite-subbasis-answer" data-mb-for="topology-finite-subbasis">

**解答 2.1.** 各有限交的不同结果为 $X,\{a,b\},\{b,c\},\{b\}$。取任意并（包括空并），得到

$$
\mathcal T=\{\varnothing,\{b\},\{a,b\},\{b,c\},X\}.
$$

每个非空开集都含 $b$，所以每个点的任意开邻域都与 $\{b\}$ 相交。闭包为 $X$。

</div>

<div data-mb-solution="topology-rational-base-answer" data-mb-for="topology-rational-base">

**解答 2.2.** 若 $x\in U$ 且 $U$ 在实数中开，取 $r>0$ 使 $(x-r,x+r)\subseteq U$。由有理数的稠密性，可选有理数 $a,b$ 满足 $x-r<a<x<b<x+r$。于是 $(a,b)$ 是含 $x$ 且包含于 $U$ 的基成员。

设 $\mathcal U$ 是一个开覆盖。对每个包含于某个 $U\in\mathcal U$ 的有理端点开区间 $B$，选取一个这样的 $U_B$。此类基开区间至多可数，这一步使用可数选择。任取 $x\in\mathbb R$，先取含 $x$ 的 $U$，再取其中包含 $x$ 的基成员 $B$。由此有 $x\in U_B$，故所选 $U_B$ 覆盖 $\mathbb R$。

</div>

<div data-mb-solution="topology-open-classifier-answer" data-mb-for="topology-open-classifier">

**解答 2.3.** 先设 $f$ 连续，则复合映射 $\chi_V\circ f$ 连续。对任意 $x\in X$，$(\chi_V\circ f)(x)=1$ 当且仅当 $f(x)\in V$。所以 $\chi_V\circ f=\chi_{f^{-1}(V)}$，且由连续性，所对应的开集为 $f^{-1}(V)$。若每个这样的复合都连续，则对每个开集 $V$，取目标开集 $\{1\}\subseteq S$ 的逆像可知 $f^{-1}(V)$ 开，故 $f$ 连续。

</div>

<div data-mb-solution="topology-cocountable-closure-answer" data-mb-for="topology-cocountable-closure">

**解答 2.4.** 若 $A$ 可数，则其补集开，所以 $\overline A=A$。若 $A$ 不可数，每个非空开集的补集均至多可数，因此与 $A$ 相交，故 $\overline A=X$。在 $A$ 为真不可数子集时，任取 $x\in X\setminus A$。任何收敛到 $x$ 的序列必须最终等于 $x$，而取值于 $A$ 的序列各项均与 $x$ 不同。所以每个这样的 $x$ 都在闭包中，但它不是任何取值于 $A$ 的收敛序列的极限。

</div>

## 第三章

<div data-mb-solution="subspace-composition-answer" data-mb-for="subspace-composition">

**解答 3.1.** 后一种开集形如 $A\cap(B\cap U)$，其中 $U$ 在 $X$ 中开。由于 $A\subseteq B$，这恰是 $A\cap U$。故两种拓扑相同。

</div>

<div data-mb-solution="product-finite-coordinates-answer" data-mb-for="product-finite-coordinates">

**解答 3.2.** 零序列属于给定集合。每个含零序列的基开集只限制有限个坐标。在某个不受限制的坐标上取值 $2$，所得点仍在该基开集中，但不属于给定集合。所以零序列处没有包含在其中的基邻域。

</div>

<div data-mb-solution="quotient-glued-map-answer" data-mb-for="quotient-glued-map">

**解答 3.3.** 经端点商分解的充要条件是 $h(0)=h(1)$。这正是唯一非单点的等价类上取同一值的条件。商的泛性质给出唯一的商空间上的连续映射。

</div>

## 第四章

<div data-mb-solution="nets-two-limits-answer" data-mb-for="nets-two-limits">

**解答 4.1.** 各尾集均为 $\{1\}$，所以滤子由包含 $1$ 的子集组成。$1$ 的所有邻域含 $1$，而 $0$ 唯一的开邻域是全集，也含 $1$。故滤子收敛到两点。

</div>

<div data-mb-solution="filters-cofinite-answer" data-mb-for="filters-cofinite">

**解答 4.2.** 补集有限的集合含全集，不含空集，对取超集及有限交封闭。Zorn 引理给出扩张。任意有限集 $A$ 的补集已在原滤子内，若扩张后的滤子也含 $A$ 就会含空集。

</div>

<div data-mb-solution="filters-dichotomy-union-answer" data-mb-for="filters-dichotomy-union">

**解答 4.3.** 若参与取并的各集合均不属于该超滤子，由二择一性质它们的补集都属于。将各补集取有限交，得到并的补集也属于。于是滤子同时含并与其补集，矛盾。

</div>

## 第五章

<div data-mb-solution="separation-subspaces-answer" data-mb-for="separation-subspaces">

**解答 5.1.** 子空间中的两点先在全空间取不交开邻域，再与子空间取交。积中的不同点必有一个不同坐标，在这一坐标取不交开邻域，相应开邻域的投影逆像即为所需分离开集。空积是单点，空空间也自动满足条件。

</div>

<div data-mb-solution="countability-countable-dense-answer" data-mb-for="countability-countable-dense">

**解答 5.2.** 借助可数选择，从每个非空基成员中选一点，所得子集至多可数。每个非空开集含一个非空基开集，从而与所取子集相交。空空间取空集即可。

</div>

<div data-mb-solution="countability-cocountable-lindelof-answer" data-mb-for="countability-cocountable-lindelof">

**解答 5.3.** 取开覆盖中的一个非空成员，它的补集至多可数，借助可数选择，对补集中的每个点再选一个覆盖成员即可。由单点补集开可知满足 $T_1$。两个非空开集的交仍是余可数集，其补集可数而全集不可数，故非空，所以不同点无法取不交开邻域。

</div>

## 第六章

<div data-mb-solution="compact-cover-real-answer" data-mb-for="compact-cover-real">

**解答 6.1.** 在有限集合中对每点选取一个覆盖成员，就得到有限子覆盖。若集合无限，全体单点集组成开覆盖，但有限多个单点只覆盖有限子集。

</div>

<div data-mb-solution="compact-closed-equivalence-answer" data-mb-for="compact-closed-equivalence">

**解答 6.2.** 等价关系是 $\Delta_X\cup(A\times A)$，其中两集合都闭。第 6.4 节给出商为 Hausdorff，由紧空间的连续像紧致可得商空间紧致。空集 $A$ 时等价关系只是对角。

</div>

<div data-mb-solution="compact-open-projection-answer" data-mb-for="compact-open-projection">

**解答 6.3.** 设闭集 $F$ 的投影不含 $x$，则 $\{x\}\times K$ 包含于积中开集 $(X\times K)\setminus F$。利用第 6.3 节的有限邻域论证，在 $x$ 处取到开邻域 $U$ 使 $U\times K$ 包含于该开集。于是 $U$ 与该闭集的投影不交。

</div>

<div data-mb-solution="ordinal-countable-open-cover-answer" data-mb-for="ordinal-countable-open-cover">

**解答 6.4.** 若可数覆盖 $(U_n)_{n\ge1}$ 没有有限子覆盖，借助可数选择，对每个 $n$ 选取 $x_n\notin U_1\cup\cdots\cup U_n$。由序列紧致性，存在子列 $(x_{n_j})$ 收敛到一个 $x$。取覆盖成员 $U_m$ 使其包含 $x$，则子列最终属于 $U_m$。然而当 $n_j\ge m$，就有 $x_{n_j}\notin U_m$，矛盾。上述由全体真初段组成的开覆盖没有可数子覆盖，因为可数多个初段的端点仍有小于 $\omega_1$ 的共同上界。

</div>

## 第七章

<div data-mb-solution="products-sequence-limits-answer" data-mb-for="products-sequence-limits">

**解答 7.1.** 所给坐标极限组成积空间中的点（在给定极限点族下无须另作选择）。取该点的一个积基邻域，涉及有限多个坐标。每个受限坐标均有一个保证此后序列项满足条件的起始指标。取这些起始指标的最大值，便同时满足全部有限坐标条件。若基邻域不加坐标限制，它包含所有序列项。

</div>

<div data-mb-solution="inverse-closed-intersection-answer" data-mb-for="inverse-closed-intersection">

**解答 7.2.** 取 $X_n=K_n$，连接映射为包含映射。一个相容坐标族在各 $K_n$ 中对应同一个 $X$ 的点，故逆极限与全交同胚（投影至 $K_1$ 给出逆映射）。由命题的非空结论得到全交非空。

</div>

<div data-mb-solution="inverse-projection-example-answer" data-mb-for="inverse-projection-example">

**解答 7.3.** 令每个 $X_n=\{0,1\}$ 离散，$n>m$ 时令 $p_{mn}$ 为常值 $0$，相同指标的映射为恒等。这是逆系统。兼容性要求各坐标为 $0$，于是逆极限为单点，投影不取值 $1$。

</div>

## 第八章

<div data-mb-solution="connected-indiscrete-answer" data-mb-for="connected-indiscrete">

**解答 8.1.** 以平凡拓扑空间为值域的任意集合映射都连续，因为空集与全集为仅有的开集。对任意两点，定义在两半区间分别取这两个值的函数，所得映射即为连接道路。

</div>

<div data-mb-solution="connected-configuration-answer" data-mb-for="connected-configuration">

**解答 8.2.** 三个区间 $(-\infty,0),(0,1),(1,\infty)$ 都是道路连通的，在该子空间中均为开闭集。一个连通子集不能同时与该区间及其补集相交，因此这些区间恰为连通分支与道路分支。

</div>

<div data-mb-solution="connected-image-discrete-answer" data-mb-for="connected-image-discrete">

**解答 8.3.** 连续像连通。如果像中至少含有两个点，其中一个单点集及其非空补集在离散子空间中都是开集，给出分离。因此像至多一个点。

</div>

## 第九章

<div data-mb-solution="localcompact-rationals-answer" data-mb-for="localcompact-rationals">

**解答 9.1.** 若某有理点有紧邻域 $K$，由相对拓扑可知 $K$ 必含该点的一个有理区间 $\mathbb Q\cap(a,b)$，则经包含映射得到的 $\mathbb R$ 中的子集 $K$ 紧且闭。由有理数稠密性，$K$ 必包含 $(a,b)$ 的所有实数，与 $K\subseteq\mathbb Q$ 矛盾。

</div>

<div data-mb-solution="localcompact-reals-circle-answer" data-mb-for="localcompact-reals-circle">

**解答 9.2.** 将 $t\in\mathbb R$ 映为 $((2t)/(1+t^2),(t^2-1)/(1+t^2))$，并将 $\infty$ 映至 $(0,1)$。映射在原实直线上连续，且对圆中 $y\ne1$ 的点，$t=x/(1-y)$ 是唯一原像。$|t|\to\infty$ 时像点趋于 $(0,1)$，故该点任一开邻域的逆像含一个 $\mathbb R^+$ 中的余紧邻域，并在原空间内开。从而得到紧空间到 Hausdorff 圆周的连续双射，故同胚。

</div>

<div data-mb-solution="proper-composition-answer" data-mb-for="proper-composition">

**解答 9.3.** 对末端空间的任意紧集 $K$，先沿后一个真映射取逆像，所得集合紧；再沿前一个真映射取逆像，所得集合仍紧。该集合即为所给紧集在复合映射下的逆像。

</div>

## 第十章

<div data-mb-solution="normal-closed-neighborhood-answer" data-mb-for="normal-closed-neighborhood">

**解答 10.1.** 取 $f$ 在 $A$ 上为 $0$、在 $X\setminus O$ 上为 $1$。令 $V=f^{-1}([0,1/2))$。该开集的闭包包含于闭集 $f^{-1}([0,1/2])$，该闭集与 $X\setminus O$ 不交，故满足所需包含。

</div>

<div data-mb-solution="normal-interval-extension-answer" data-mb-for="normal-interval-extension">

**解答 10.2.** 先将函数 $u$ 变换为 $2u-1$，所得函数取值于 $[-1,1]$。应用有界 Tietze 延拓定理得到 $V:X\to[-1,1]$，所需延拓为 $(V+1)/2$。

</div>

<div data-mb-solution="metrization-weighted-cube-answer" data-mb-for="metrization-weighted-cube">

**解答 10.3.** 三角不等式逐项成立，且不同点的至少一个坐标给出正的距离项。固定 $x$ 时距离函数是连续函数有限部分和的一致极限，故球在积拓扑下开。反之，任意积基邻域只限制有限多个坐标。对每个受限坐标 $n$ 取半径 $\varepsilon_n>0$ 的区间含于要求，取小于全部 $2^{-n}\varepsilon_n$ 的正数作为 $d$-球半径。若没有受限坐标，整个空间即为邻域。

</div>

## 第十一章

<div data-mb-solution="complete-rationals-answer" data-mb-for="complete-rationals">

**解答 11.1.** 有理 Cauchy 序列在实数中有极限，由序列极限定义的等价类映射良定义。两列各自取极限后所得距离等于原度量公式，故是等距嵌入。有理数稠密保证每个实数均为有理数 Cauchy 序列的极限，故满射。

</div>

<div data-mb-solution="baire-countable-answer" data-mb-for="baire-countable">

**解答 11.2.** 若空间可数，则为可数个单点的并。每个单点闭且内部为空，其补集开且稠密。Baire 定理给出这些补集的交稠密，由于空间非空，该稠密交集非空，与这些单点覆盖空间矛盾。

</div>

<div data-mb-solution="ascoli-no-equicontinuity-answer" data-mb-for="ascoli-no-equicontinuity">

**解答 11.3.** 每个值在 $[0,1]$，故一致有界。若在 $1$ 处等度连续，对 $\varepsilon=1/2$ 的等度连续性条件要求所有 $n$ 在某个充分接近 $1$ 的固定 $x<1$ 处满足 $1-x^n<1/2$。然而 $x^n\to0$，故与所要求的等度连续性矛盾。

</div>

<div data-mb-solution="ascoli-incomplete-values-answer" data-mb-for="ascoli-incomplete-values">

**解答 11.4.** 各常值函数在定义域任意两点的振荡均为零。给定 $\varepsilon>0$，指标充分大的 $q_n$ 都与某个固定尾项相距小于 $\varepsilon$，这是实数列的 Cauchy 性。再为剩余有限个取值分别增加一个球，就得到取值集的有限球覆盖。若有一致收敛子列，在固定点取值即得到在 $\mathbb Q$ 中有极限的子列。然而该子列在 $\mathbb R$ 中的极限必为 $\sqrt2\notin\mathbb Q$，与极限唯一性矛盾。故不存在所述一致收敛子列。若取值集在 $\mathbb Q$ 中的闭包紧，则其中的数列应有收敛子列，同样矛盾，故逐点全有界性不足以保证函数族的相对紧致性。

</div>

## 第十二章

<div data-mb-solution="profinite-product-basic-answer" data-mb-for="profinite-product-basic">

**解答 12.1.** 每个纤维均开闭，因而为紧空间的紧闭子集。以包含于该纤维的柱集覆盖它，由紧致性取有限子覆盖。因目标空间有限，共仅需有限多个柱集，依赖的坐标有共同上界 $n$。两个点若在前 $n$ 个坐标相同，对每个所选柱集，要么二者同时属于，要么均不属于，故二者属于同一纤维。

</div>

<div data-mb-solution="profinite-finite-cover-answer" data-mb-for="profinite-finite-cover">

**解答 12.2.** 对每点取开闭邻域包含于某个 $O_i$，再由紧致性取有限子覆盖 $V_j$。这些 $V_j$ 及其补集的所有非空布尔原子（对各成员或其补分别取交）构成分割。每个分割块或者包含于 $V_j$，或者与其不交，由覆盖性，至少包含于一个 $V_j$，得结论。

</div>

<div data-mb-solution="profinite-binary-fibers-answer" data-mb-for="profinite-binary-fibers">

**解答 12.3.** $3/8$ 等于 $2^{-2}+2^{-3}$，故有限二进展开后补零为 $011\,000\ldots$。将第三位的 $1$ 换成 $0$，此后各位均取 $1$，得到 $010\,111\ldots$。第 12.3 节的纤维判据说明不存在第三个不同的原像串。若给定前缀 $w$，在该前缀后分别连接 $0\,111\ldots$ 和 $1\,000\ldots$。两个尾串分别有几何级数和 $1/2$ 与首项 $1/2$，接在 $w$ 后同乘 $2^{-|w|}$，故同像。

</div>

## 第十三章

<div data-mb-solution="stone-finite-atoms-answer" data-mb-for="stone-finite-atoms">

**解答 13.1.** 若 $D$ 为空，它的幂集代数只有一个元素，没有超滤子。否则 $D$ 是有限个单点之并，超滤子的二选一性质保证超滤子包含某个单点，而且只能含一个。这样的超滤子正是对应点的主超滤子，且单点的基开集在 Stone 空间里仍是单点开集。

</div>

<div data-mb-solution="stone-image-function-answer" data-mb-for="stone-image-function">

**解答 13.2.** 逆像 $f^{-1}:\mathcal P(E)\to\mathcal P(D)$ 保并交补与底顶，故 Stone 构造得到从 $\beta D$ 到 $\beta E$ 的连续映射。对于对应于 $d$ 的主超滤子，$A\subseteq E$ 属于像当且仅当 $d\in f^{-1}A$，即 $f(d)\in A$，所以像为 $f(d)$ 的主超滤子。

</div>

<div data-mb-solution="stone-subset-closure-answer" data-mb-for="stone-subset-closure">

**解答 13.3.** 开闭集 $[A]$ 含其全部主超滤子，故闭包包含于 $[A]$。若 $u\in[A]$ 且 $u\in[B]$，则 $A\cap B\in u$，因此非空。取 $d\in A\cap B$，相应主超滤子位于 $[B]$ 且对应于 $A$ 中的点。这对每个基邻域成立，故闭包为 $[A]$。

</div>

## 第十四章

<div data-mb-solution="extremal-cantor-answer" data-mb-for="extremal-cantor">

**解答 14.1.** 令 $U$ 为所有首次出现 $1$ 的位置为偶数的串的并。固定有限前缀所得的集合是开闭柱集，所以 $U$ 开。全零串的每个前缀邻域都同时含有首次 $1$ 位置为偶数和奇数的串，因此全零串在闭包中。首次 $1$ 为奇数的串各有与 $U$ 不交的柱邻域，故不在闭包中。这样全零串没有开邻域包含于闭包，闭包不开。

</div>

<div data-mb-solution="projective-finite-discrete-answer" data-mb-for="projective-finite-discrete">

**解答 14.2.** 对每个 $e\in E$，从满射 $q:Z\to Y$ 中取一个 $z_e$ 映到 $f(e)$。有限选择后得到函数 $e\mapsto z_e$，离散定义域保证连续，并逐点满足提升等式。空空间时取唯一函数。

</div>

<div data-mb-solution="gleason-irreducible-fixed-answer" data-mb-for="gleason-irreducible-fixed">

**解答 14.3.** 本章已证该覆盖是不可约连续满射。对极不连通值域，任何不可约满射是同胚：若同纤维含两点，两个开邻域的整纤维条件确定的两个开集的闭包均包含该共同像，而不交开集的闭包在这种值域中不交。应用第 14.2 节即可。

</div>

## 第十五章

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

**解。** $f$ 连续且严格递增，将实直线双射至 $(-1,1)$，其反函数 $s\mapsto s/(1-|s|)$ 连续。故 $d_1$ 的开集由 $(-1,1)$ 的开集取逆像，恰是 $d_0$ 的开集。若 $0\le x\le y$，则
$$
f(y)-f(x)=\frac{y-x}{(1+x)(1+y)}\le y-x.
$$
两点均非正时利用 $f(-x)=-f(x)$；若两点分别位于 $0$ 的两侧，将两段估计相加，仍得 $d_1(x,y)\le d_0(x,y)$。所以从 $d_0$ 到 $d_1$ 的恒等映射一致连续。反方向上，$d_0(n,n+1)=1$ 不变，而 $d_1(n,n+1)=1/((n+1)(n+2))\to0$。要求像的距离小于 $1/2$ 时，不存在满足一致连续性条件的正源距离阈值，故反向恒等映射不一致连续。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**解。** 任取 $x\in X$。若 $N_1,N_2,\ldots$ 是 $x$ 的可数邻域基，各取有限集 $F_n$，使固定 $x$ 的 $F_n$ 坐标所得的柱邻域含于 $N_n$。选 $\lambda\notin\bigcup_n F_n$，并取仅在该坐标改变 $x$ 得到的 $y$。于是 $y$ 属于每个 $N_n$，却不属于只要求 $\lambda$ 坐标等于 $x_\lambda$ 的开邻域。邻域基应有一个成员含于这个开邻域，矛盾。度量空间的每个点都以半径 $1/n$ 的球作为可数邻域基，故这里排除了任何与积拓扑相容的度量，而不仅排除由单个度量生成给定一致结构。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

**解。** 每项非负，且总和由 $\sum_{n\ge1}2^{-n}=1$ 控制。对非负 $a,b$ 有 $\min(1,a+b)\le\min(1,a)+\min(1,b)$，逐坐标应用三角不等式并求和。对称性逐项成立，若 $d=0$，每项皆为零，所以所有坐标相同，确为度量。给定 $\varepsilon>0$，选 $N$ 使 $2^{-N}<\varepsilon/2$。若前 $N$ 坐标的差均小于 $\min(1/2,\varepsilon/2)$，前 $N$ 项和小于 $\varepsilon/2$，尾和至多为 $2^{-N}$，故 $d<\varepsilon$。反过来，若要求在有限非空的 $F$ 上各自满足 $|x_n-y_n|<\varepsilon_n$，取
$$
r=\min_{n\in F}2^{-n}\min(1,\varepsilon_n)>0 .
$$
$d<r$ 强迫每个指定项的 $2^{-n}\min(1,|x_n-y_n|)$ 都小于 $r$，于是该坐标差必小于 $\varepsilon_n$。空的 $F$ 不加条件。两种邻近标准各自含有对方的基本关系，所以生成同一结构。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

**解。** 若首次不同在第 $m$ 位，则两条序列在 $E_{m-1}$ 中，可直接用价为 $2^{-(m-1)}$ 的一条边。另一方面，无论怎样选中间序列，沿一条有限链从开头到结尾时，第 $m$ 位的值由 $0$ 变到 $1$ 或由 $1$ 变到 $0$，至少有一条边的两个端点在该位不同。此边不能属于任何 $E_k$ 且 $k\ge m$，所以指派给它的代价至少是 $2^{-(m-1)}$，总价也不小于这个数。因此 $d$ 恰为 $2^{-(m-1)}$。这个例子中存在达到最小代价的单边链；定义 (15.4) 并不预设这一点。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

**解。** 自反、对称来自伪度量公理；若 $d(x,y)=d(y,z)=0$，则 $d(x,z)\le d(x,y)+d(y,z)=0$，故传递。设 $x\sim x'$、$y\sim y'$，由两次三角不等式，
$$
|d(x,y)-d(x',y')|\le d(x,x')+d(y,y')=0.
$$
距离因而与代表无关；其余公理沿代表继承，商集上的零距离意味着代表同类，故是真度量。设 $q$ 为商映射。式 $(q\times q)^{-1}(\{d_\sim<r\})=\{d<r\}$ 表明每个基本邻近关系都是商中基本关系的精确原像。一般邻近关系只需**包含**这种原像，不必自身是一个原像。例如 $a,b$ 在同一零距离类中，$c$ 与两者距离均为 $1$；在 $\{d<1/2\}$ 中仅再加入 $(a,c)$ 而不加入 $(b,c)$，仍是邻近关系，但不可能是任何商上关系的原像。

</div>

## 第十六章

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

**解。** $f$ 把 $(\mathbb R,d_1)$ 等距送到通常开区间 $(-1,1)$，该区间在完备的 $[-1,1]$ 中稠密，所以完备化可以取 $[-1,1]$。原空间中的 $n$ 与 $-n$ 在这一模型中分别趋于 $1$ 与 $-1$。若到通常实线的恒等映射能连续延拓，将趋于新点 $1$ 的原序列 $n$ 经连续延拓所得像序列必须收敛至该点的像。但通常度量下 $n$ 不收敛，故连连续延拓也不存在。定理 16.5 在此处不适用，因为这个恒等映射并非一致连续。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

**解。** 包含 $\mathbb Q^I\hookrightarrow\mathbb R^I$ 在每个坐标上保留通常距离，所以有限坐标关系精确拉回为原来的有限坐标关系，是一致嵌入。给定实数组及其积邻域，只需在有限个受限制坐标各选一个落在相应开区间中的有理数；其余坐标可以全为零。故像稠密。$\mathbb R^I$ 完备分离，因而是所求完备化。取 $\lambda\in I$ 并要求 $|x_\lambda-y_\lambda|<1$。任何有限多个中心的这些邻域在 $\lambda$ 坐标上都仅覆盖有限个长度为 $2$ 的区间；选一个足够大的有理数在这些区间之外，即可构造未被覆盖的点。所以原空间并不全有界，完备化也不紧致。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

**解。** 给定仅限制有限集 $F$ 上距离小于相应正数 $\varepsilon_n$ 的基本关系，在每个 $n\in F$ 上选整数 $m_n$ 使 $1/m_n<\varepsilon_n$。取坐标网格 $\{0,1/m_n,\ldots,1\}$，取这些有限网格的积作为各个中心的 $F$ 坐标，其余坐标全为零。每个中心都属于 $X$。任意点的每个指定坐标与一个网格点距离至多 $1/m_n$，各坐标同时选定后，所得点即属于相应中心的邻域，故全有界。任何有限坐标邻域又都能用这种有理坐标近似，故 $X$ 在 $[0,1]^{\mathbb N}$ 稠密；该积完备分离，是原空间的完备化。由定理 16.6 及已证全有界性，此完备化紧致。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

**解。** 对任意 $z,z'\in Z$，从稠密性取 $a_n,a_n'\in A$ 分别趋于这两个点。$F$ 连续且在 $A$ 等于 $f$，故 $d_Y(f(a_n),f(a_n'))\to d_Y(F(z),F(z'))$。源距离同样收敛到 $d_Z(z,z')$。把 $d_Y(f(a_n),f(a_n'))\le Ld_Z(a_n,a_n')$ 取极限即得延拓的 Lipschitz 不等式；若原来是等距，则每步都是等式，取极限也仍为等式。最后若 $Z$ 完备并且 $f(A)$ 稠密，对任意 $y\in Y$ 取一列 $f(a_n)$ 趋近它；由等距性 $(a_n)$ 在 $Z$ 中 Cauchy，收敛到某个 $z$。于是 $F(z)=y$，延拓为满射。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

**解。** 若积全有界，固定任一坐标 $i$ 和该因子的邻近关系 $U_i$。投影是满射，因为积非空；仅约束此坐标的积关系的有限中心覆盖投影后，正给 $U_i$ 的有限中心覆盖。故每个因子全有界。反之，给积的有限坐标关系，对其中的每个因子选一批有限中心。它们在指定坐标上组成有限个元组；每个元组其余坐标取预先固定的积点的相应坐标，成为积中的中心。这有限多个中心覆盖整个积，因为对任一点可在每个指定坐标找到一个合适的中心，所得元组正是已列出的一个。没有指定坐标时只要一个中心。每个二点离散一致空间显然全有界，而且 Cauchy 滤子必含一个单点（取对角关系），所以完备。由命题 16.2 和定理 16.6，不可数积仍紧致。例题 15.2 说明这种紧致不带来可数一致基。

</div>

## 第十七章

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

**解。** 最小指标为 $0$ 的是 $-2<x<2$，为 $1$ 的是 $x\ge2$，为 $2$ 的是 $x\le-2$。当 $3r_n=3/4$ 时，第一组中心须与两端点距离均至少为该值，因此 $C_{0,n}=[-5/4,5/4]$。端点处小球仍在 $U_0$ 里，因为小球不含自己边界。另两组中心都距相应开半轴的端点有至少 $2$，所以 $C_{1,n}=[2,\infty)$、$C_{2,n}=(-\infty,-2]$。分别取以所在集合的点为中心的半径 $1/4$ 的开球，得到 $V_{0,n}=(-3/2,3/2)$、$V_{1,n}=(7/4,\infty)$、$V_{2,n}=(-\infty,-7/4)$。故该层未被覆盖的点集恰为 $[-7/4,-3/2]\cup[3/2,7/4]$，包含四个端点。两段均属于最小指标开集 $U_0$，且各点至 $\mathbb R\setminus U_0$ 的距离至少为 $1/4$。取更细层 $n=4$，即 $r_4=1/16$，有 $3r_4<1/4$，故两段的所有点均属于该细层的中心集 $C_{0,4}$，进而属于对应的开集 $V_{0,4}$。例如 $8/5$ 也满足这一估计。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

**解。** 取 $\{\{1/n\}:n\ge1\}$，每项闭、各点只属于至多一项，但 $0$ 的任何邻域都碰到无穷多项，所以不是局部有限；其并不含自己的极限点 $0$。反过来，对局部有限族，在计算某一点是否落入总闭包时，先取一个仅与有限个成员相交的开邻域 $O$。任何与 $O$ 不交的成员，其闭包也与 $O$ 不交：若在 $O$ 中有闭包点，开集 $O$ 本身就应与原项相交。于是局部只需考虑有限项；如果该点不在这有限个闭包的并中，把这些闭包从 $O$ 中删去，就得到一个与原族任何成员均不交的开邻域。由此得到 (17.1) 的非平凡包含方向。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

**解。** 设 $A$ 为闭子空间，$(U_i)$ 是它的任一相对开覆盖。写 $U_i=A\cap O_i$，$O_i$ 为全空间开集。加入开集 $X\setminus A$，得到 $X$ 的开覆盖；取局部有限开细化，再与 $A$ 相交，并去掉空集。交后的族局部有限且覆盖 $A$，每个非空项不可能包含于 $X\setminus A$，必包含于某个 $O_i$，故限制到 $A$ 后细化相应的 $U_i$。若 $A$ 仅为开子集，$X\setminus A$ 未必开，加入补集之后就未必是可应用仿紧性的开覆盖。这不是说所有开子空间都失败；练习 17.5 给出确实不能一般遗传的例子。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

**解。** 若有可数无穷个不同的非空项 $W_n$ 来自一份局部有限族，取 $x_n\in W_n$。每个点有一个邻域仅与有限项相交，因此只含有限多个指标所对应的点。每一取值只能出现有限次，故可抽取互异子列，以下仍以 $x_n$ 记；这些单点构成的集合族在全空间局部有限。Hausdorff 空间的单点闭，于是由引理 17.1，每个尾部点集 $F_N=\{x_n:n\ge N\}$ 都闭。在互异列上，递减非空闭集 $F_N$ 的交为空；其补集给一个没有有限子覆盖的可数开覆盖，与可数紧致性矛盾。于是任一局部有限的非空项族只能有限。对任意开覆盖用仿紧性细化，得到有限细化，为每个细化成员选取包含它的原开集，便得到有限子覆盖。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

**解。** 序拓扑是 Hausdorff。对任意序数 $\gamma$，给 $[0,\gamma]$ 一份开覆盖。沿 $\beta\le\gamma$ 作超限归纳，证明 $[0,\beta]$ 可由有限个覆盖成员覆盖：$\beta=0$ 明显；后继时再取一个包含新端点的覆盖成员；对非零极限 $\beta$，某个开集含 $\beta$，必含相对 $[0,\beta]$ 的某个末段 $(\eta,\beta]$，而 $[0,\eta]$ 已有有限子覆盖。因而 $[0,\omega_1]$ 紧，$[0,\omega_1)$ 是其开初段。

对 $[0,\omega_1)$，所有 $[0,\beta)$（$\beta<\omega_1$）构成开覆盖，有限多个初段仍只到某个可数序数之前，故不紧。但它可数紧致：若一份可数开覆盖没有有限子覆盖，取 $x_n$ 不在前 $n$ 项之并。$\gamma=\sup_n x_n<\omega_1$，所以所有 $x_n$ 都在紧子区间 $[0,\gamma]$。将原覆盖限制至该区间有有限子覆盖，该有限组均在原序列的前某个 $N$ 项中，矛盾于 $x_N$ 的选取。由上一题，该空间若仿紧则应紧，因此不仿紧。非紧的开子空间未必不仿紧，此例还利用了可数紧致性。

</div>

## 第十八章

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

**解。** $x=1/2$ 离 $0,1$ 都为 $1/2$，其余整数更远。故只有 $\rho_0=\rho_1=1-(4/3)(1/2)=1/3$，归一化后 $\phi_0=\phi_1=1/2$。在 $x=1/4$，$\rho_0=2/3$，而离 $1$ 为 $3/4$，恰在支撑末端，函数值 $\rho_1=0$；故仅有 $\phi_0=1$。原来的较宽三角峰在 $U_n$ 外确实为零，但在 $U_n$ 内任意接近两端点的适当点上仍取正值，两个端点因此进入非零集的闭包。因此开集外取零并不保证支撑包含于开集；后一个条件保证开集外每点有一个权重恒零的开邻域。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

**解。** 在给定参考列坐标中，局部欧氏内积为 $(T_\alpha v)^\mathsf T(T_\alpha w)$，故合成矩阵为
$$
G(x)=\sum_\alpha\phi_\alpha(x)T_\alpha(x)^\mathsf T T_\alpha(x).
$$
其中每一项只在两个坐标图的交集中定义；在权重支撑之外补零。由于支撑包含在对应图内，补零项在图外每点的某个邻域内恒为零；再由局部有限性知矩阵各元连续。对 $v\ne0$，至少一项权重为正且该项 $T_\alpha$ 可逆，所以 $v^\mathsf T Gv=\sum_\alpha\phi_\alpha\|T_\alpha v\|^2>0$。若新坐标为 $v'$ 且原坐标 $v=B(x)v'$，相同内积在新参考图的矩阵变为 $B^\mathsf TGB$，符合双线性型的换基规则。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

**解。** 在 (18.3) 中采样点与权重均不依赖输入函数，逐点有限的凸组合给线性，而在 $A$ 上的限制为原函数，所以映射单射。对补集各点，权重非负且和为一，范数至多 $\|f\|_\infty$；在 $A$ 上保留原函数全部取值，故 $\|Tf\|_\infty=\|f\|_\infty$。因此是等距线性嵌入，非零空间中算子范数为 $1$（可直接用任一非零常值函数核对）。若 $f(A)=\{v,w\}$，每项凸组合都可合并相同采样值，写成 $t v+(1-t)w$，$0\le t\le1$，故仅在线段上取值。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

**解。** 置 $f(0)=-1$、$f(1)=1$。两点的相对拓扑离散，$f$ 连续。若存在取值于 $\{-1,1\}$ 的延拓，则连通区间的像必须连通，但像含目标的两个分离点，矛盾。等价地，将延拓视为实函数，介值定理要求某点取 $0$，不属于给定目标集合。取凸包 $[-1,1]$ 则可直接令 $(Tf)(t)= (1-t)(-1)+t(1)=2t-1$，这是非负权重和为一的插值。凸性保证上述插值始终取值于目标集合。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

**解。** 令峰心 $c_n=1/n$，半宽 $r_n=1/(4n(n+1))$，取
$$
\rho_n(x)=\max\{0,1-|x-c_n|/r_n\}.
$$
相邻峰心间距为 $1/(n(n+1))$，大于 $r_n+r_{n+1}$，故这些闭支撑两两不交，且都不含 $0$。所以每点最多有一项为正，逐点和也定义良好。但 $\sum_n\rho_n(0)=0$，而 $\sum_n\rho_n(c_n)=1$、$c_n\to0$；故和不连续。这是因为 $0$ 的每个邻域均与无穷多个支撑相交，无法在同一个邻域把总和写成有限个连续函数之和。逐点有限性仅保证求和逐点有定义，不能保证其连续性。

</div>

## 第十九章

<div data-mb-solution="ch19-ex01-answer" data-mb-for="ch19-ex01">

**解答 19.1。** 低位在先的 $1110$ 表示 $1+2+4=7$。加一成为 $8$，故低四位为 $0001$，与更高位的取值无关。若原来所有位都为 $1$，则在第 $j$ 层是 $2^j-1$，所以加一后第 $j$ 层为零，且这对所有 $j$ 成立。若零点经过正整数 $t$ 步回到自身，每个 $2^j$ 都要整除 $t$，矛盾。两点位于同一条非周期轨道。

</div>

<div data-mb-solution="ch19-ex02-answer" data-mb-for="ch19-ex02">

**解答 19.2。** 第 $2$ 层模数为 $9$，命中条件是 $5+t\equiv2\pmod9$，即 $t\equiv6\pmod9$。在指定时刻范围内为 $6,15,24$ 三次，频率 $3/25$。不变概率为 $1/9$，实际频率比它高 $3/25-1/9=2/225$。

</div>

<div data-mb-solution="ch19-ex03-answer" data-mb-for="ch19-ex03">

**解答 19.3。** 加 $3$ 时 $\gcd(3,2^j)=1$，故所有有限层的轨道坐标集均为该层全体剩余类，闭包是全空间。加 $6$ 时对每层都由 $\gcd(6,2^j)=2$ 得到其轨道坐标集恰为与起点同奇偶的剩余类；反过来任一这样的读数均属于该层轨道。故每个点的轨道闭包恰为其低位所属的柱集 $C(1,0)$ 或 $C(1,1)$。二者均闭且不变，各块内的每条正向轨道均在该块中稠密。因此这两个就是全部闭的极小子系统，其他非空闭不变集若含某点就须包含该点的轨道闭包。

</div>

<div data-mb-solution="ch19-ex04-answer" data-mb-for="ch19-ex04">

**解答 19.4。** 设 $\pi(x)_j=x_j\bmod 2^j$。因为 $2^j\mid 6^j$，取余有意义；同样 $2^j\mid 6^{j+1}$，所以相邻坐标兼容。这是连续映射，并且逐层与加一交换。每个整数在 $6^j$ 各层的坐标均映至它在 $2^j$ 各层的标签。后者稠密，因为任意一个有限柱含有某个整数对应的点。该映射的像紧且闭，所以满射。另一方面，由中国剩余定理，对每个 $j$ 在 $C_{6^j}$ 取唯一满足模 $2^j$ 为 $0$、模 $3^j$ 为 $1$ 的剩余类。高层的剩余类经模约化后仍满足低层的两个条件，故由唯一性知这些坐标相容。该点非零，但与零点一样映为零，不是单射。

</div>

<div data-mb-solution="ch19-ex05-answer" data-mb-for="ch19-ex05">

**解答 19.5。** 任意开闭集由有限多个柱集覆盖，再共同细化至某一第 $j$ 层，等于该层的若干不交柱之并。若有 $a$ 个柱，其质量就是 $a/2^j$。第 $3$ 层取三个互异的柱集就给出质量 $3/8$。若质量为 $1/3$，则要求 $3a=2^j$，而 $3$ 不整除 $2^j$，故没有这种开闭集。

</div>

[返回第十九章习题](19_odometers_and_uniform_cylindrical_frequencies.md#习题)

## 第二十章

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

**解答 20.1。** 取第一个循环中全部分割块的并，得到非空开闭集 $U$；它是全空间的真子集，因为第二循环的块都不在其中。$T$ 将 $U$ 映至 $U$，故从该集合出发的轨道与第二循环中的开块不交，不稠密。在题给长度下，将三块依次记为 $U_0,U_1,U_2$，四块记为 $V_0,V_1,V_2,V_3$；两组分别构成循环置换。所求开闭不变集就是 $\bigcup_{a=0}^{2}U_a$ 与 $\bigcup_{b=0}^{3}V_b$。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

**解答 20.2。** 记旧编号为 $\Phi(x)_j$，令 $a_j=\Phi(x_\bullet)_j$，则 $a=(a_j)_j$ 是兼容的里程表标签。新编号以旧编号为 $a_j$ 的分割块为零块，沿同一方向依次编号，故新编号是 $\Phi(x)_j-a_j\bmod m_j$。所以新映射是逐层平移 $-a$ 后的旧映射。逐层都是加法群中的固定平移，与逐层加一交换。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

**解答 20.3。** $8=2^3$ 整除第三层，可取第 $3$ 层的投影。$12$ 含因子 $3$，不整除任何 $2^j$，故不存在这一因子。对阶乘链，任意正整数 $d$ 都整除某个 $(j+1)!$，例如取 $j+1\ge d$；所以每个正整数长度均可实现，也包括长度 $1$ 的单点循环。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

**解答 20.4。** $6^j$ 整除 $2^{2j}3^j$，而 $2^{2j}3^j$ 整除 $6^{2j}$，故前两条符合定理 20.2 的双向整除，因而共轭。前两条都有长度 $9$ 的有限因子，而 $2^j3$ 各模数中素因子 $3$ 的指数均为一，故不存在长度 $9$。因子长度在共轭下不变，所以第三条与前二者均不共轭。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

**解答 20.5。** 无限 $Y$ 中，任给整数 $R$，坐标范围 $-R,\ldots,R$ 的中央块仅有有限种取值，所以存在不同的两点在该坐标块上取值相同。其距离至多 $2\sum_{k>R}2^{-k}$，随 $R$ 增大而趋于零；但两点必在某个坐标 $k$ 不同，某次双向移位将该位置移到零，移位后的距离至少 $1$。因此不存在使所有迭代的距离都小于 $1$ 的统一初始距离阈值，不等度连续。共轭和逆共轭在紧空间上一致连续，故等度连续性是共轭不变量，不可能有这种无限子移位与里程表共轭。有限 $Y$ 上的移位是置换，每条轨道就是某个循环；若极小，则只能有一个循环。

</div>

[返回第二十章习题](20_equicontinuous_minimal_systems_and_odometer_classification.md#习题)

## 第二十一章

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

**解。** 记端点最大偏差为 $M=\max\{|a-c|,|b-d|\}$。对任意 $x\in A$，选 $\lambda\in[0,1]$ 使 $x=(1-\lambda)a+\lambda b$。取相同参数得到的 $y=(1-\lambda)c+\lambda d$ 在 $B$ 中，且
$$
|x-y|\le (1-\lambda)|a-c|+\lambda|b-d|\le M.
$$
反向也可从 $y$ 出发选取相应的插值参数，因此 $h(A,B)\le M$；退化区间仍可这样选参数。若 $a<c$，距离 $d(a,B)=c-a$，若 $c<a$ 则 $d(c,A)=a-c$，故 $h(A,B)\ge |a-c|$；对右端点同理，较大的右端点与另一区间的距离恰为 $|b-d|$。结合两向即得等式。平移一个区间不改长度，但若平移量为 $s$，两个端点都移动 $s$，Hausdorff 距离为 $|s|$，所以长度不能确定 Hausdorff 距离。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

**解。** 两种网点都在 $[0,1]$，所以网点集到区间的单向距离是零。对 $A_n$，任一点处于相邻网点间的某闭区间 $[j/n,(j+1)/n]$，到最近端点的距离不超过 $1/(2n)$，而这个区间的中点与网点集的距离恰为该上界。于是 $h(A_n,[0,1])=1/(2n)$。对 $B_n$，内部相邻网点之间仍至多有同一个误差；两端未含网点的区间 $[0,1/n]$ 与 $[(n-1)/n,1]$ 在各自的外侧端点处取得最大距离 $1/n$。对 $n=2$，只有一个内部网点，但上述两端的估计仍适用。因此 $h(B_n,[0,1])=1/n$。两个距离都趋于零，由于定理 21.2 表明 Hausdorff 与 Vietoris 给出同一收敛，所以极限同为 $[0,1]$。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

**解。** 对任意 $x$，对任意 $a\in A$，估计到 $B$ 的距离，得 $d(x,B)\le d(x,a)+d(a,B)\le d(x,a)+h(A,B)$。对 $a$ 取下确界，得 $d(x,B)-d(x,A)\le h(A,B)$；交换 $A,B$ 得反方向。为证反向不等式，在函数差中取 $x=a\in A$ 得到 $d(a,B)$，取 $x=b\in B$ 得到 $d(b,A)$。比较这两族值的上确界就是 $h(A,B)$。

若同心两圆的半径是 $r,R$，当二者均为正时，沿同一径向的点对给出距离 $|R-r|$，而反三角不等式说明跨两圆任一点对的距离均不小于该值，因此两个单向误差都是 $|R-r|$。如果允许半径为零，则对应圆为单点圆心，到另一圆的距离恰为另一半径，结论仍成立。半径 $r$ 的圆包含于其闭圆盘，圆周到圆盘的单向距离为零；圆盘内距中心 $\rho$ 的点，最近到圆周的距离为 $r-\rho$，该函数在圆心处取得最大值 $r$。闭圆盘与圆周的 Hausdorff 距离因而为 $r$。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

**解。** 命题 21.1 给出 $\mathcal K(f)$ 关于 Vietoris 拓扑的连续性，由定理 21.2 得关于 Hausdorff 度量的连续性。取 $n\ge1$，单点集 $\{n\}$ 和 $\{n+1/n\}$ 的距离为 $1/n$，像集也为单点，其距离是
$$
(n+1/n)^2-n^2=2+1/n^2.
$$
单点集对的距离趋于零，而其像集对的距离始终大于 $2$，故一致连续性失败。该反例说明一致连续性要求全定义域的统一距离控制，而普通连续性仅为逐点条件。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

**解。** 在 $X^m$ 上取最大坐标距离。映射 $(x_1,\ldots,x_m)\mapsto\{x_1,\ldots,x_m\}$ 连续：按坐标位置配对两个元组的元素，Hausdorff 距离不超过最大坐标距离。它的像 $F_m$ 正是至多含 $m$ 点的非空有限子集，因为可重复选取元素以构造长度为指定值的元组。有限个连通空间的积连通，故各 $F_m$ 连通。它们嵌套且共享每个单点集，因而 $\bigcup_{m\ge1}F_m$ 连通。

对于任意 $A\in\mathcal K(X)$ 和 $\epsilon>0$，选有限个 $A$ 中的点组成 $\epsilon/2$ 网。它们组成的集合 $F$ 包含在 $A$ 中，而任意 $A$ 中的点到 $F$ 的距离至多 $\epsilon/2$，故 $h(F,A)<\epsilon$。所以这族有限集在整个 $\mathcal K(X)$ 中稠密。连通子集的闭包仍连通，于是 $\mathcal K(X)$ 连通。

</div>

## 第二十二章

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

**解。** 第 $n$ 次迭代所得 $A_n$ 是 $2^n$ 个长 $3^{-n}$ 的闭区间的并，且 $K=\bigcap_jA_j\subset A_n$，所以从 $K$ 到 $A_n$ 的单向距离是零。对 $A_n\setminus K$ 中的点，在某一后续阶段首次落入被删除的开区间；该开区间的两端点在所有后续阶段均保留，故都在 $K$。间隙内任一点到 $K$ 的距离恰是到两端中较近一端的距离。由于考察的是 $A_n$，长度最大的删除区间来自第 $n+1$ 次删除，长 $3^{-(n+1)}$。因此
$$
h(A_n,K)=\frac{1}{2\cdot3^{n+1}}=\frac{3^{-n}}{6},
$$
任一第 $n+1$ 层间隙的中点均达到该上界。通用估计用 $c=1/3$ 与 $h(A_1,A_0)=1/6$，得到 $3^{-n}/4$；该通用上界严格大于此例的精确距离。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

**解。** 两个映射将 $[0,1]$ 分别映至 $[0,1/2]$ 与 $[1/2,1]$，像集之并仍为 $[0,1]$，故由唯一性 $K=[0,1]$。常值码 $000\ldots$ 编码为 $f_0$ 的固定点 $0$，而 $111\ldots$ 编码为 $f_1$ 的固定点 $1$。所以
$$
\kappa(0,1,1,\ldots)=f_0(1)=1/2,\qquad
\kappa(1,0,0,\ldots)=f_1(0)=1/2.
$$
两个映射都单射，不满足的是一层像集两两不交的条件，交点为两个符号序列的共同编码点。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

**解。** 每个非空紧集的两个像都是 $\{0\}$、$\{1\}$，因而一步迭代即得到不变集 $K=\{0,1\}$。任意词的前缀复合等于最外层的常值映射，所以 $\kappa(\xi)=\xi_1$。例如 $000\ldots$ 与 $011\ldots$ 是不同码，但都以 $0$ 开头，均编码为 $0$。两个一层像集虽然不交，两点组成的 $K$ 却被每个 $f_i$ 映成单点集，故不能省略「每个 $f_i$ 在 $K$ 上单射」。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

**解。** 记平移 $T_s(x)=x+s$。因每个 $f_i$ 的斜率为 $1/3$，有 $T_s f_i T_s^{-1}(x)=f_i(x)+(2/3)s$，故取 $s=3\delta/2$ 就得到 $g_i=T_s f_i T_s^{-1}$。于是 $T_s(K)$ 在这组新映射下不变，按唯一性它就是新不变集。任一 $x\in K$ 与 $x+s\in K+s$ 配对，给出 $h(K,K+s)\le |s|$。反向比较最小点：若 $s\ge0$，$\min K$ 到 $K+s$ 的距离正好为 $s$；若 $s<0$，交换两集即可。因此 $h(K,K+s)=3|\delta|/2$，恰等于命题 22.4 的上界 $|\delta|/(1-1/3)$。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

**解。** 若 $A$ 非空紧且 $f(A)=A$，它在实轴中也紧，且有最小点 $a>0$。而 $f(A)$ 的最小点是 $a/2$，与不变性矛盾。给定任意非空紧集 $A_0$，第 $n$ 次迭代为 $A_n=2^{-n}A_0$；由缩放变换下的 Hausdorff 距离公式得 $h(A_{n+1},A_n)=2^{-n}h(A_1,A_0)$。任意两项的距离不超过相应相邻项距离之和，而几何级数的尾和趋于零，所以是 Cauchy 列。将底空间完备化为 $[0,1]$ 后，$h(A_n,\{0\})=2^{-n}\max A_0\to0$，极限为原空间不包含的单点集 $\{0\}$。

</div>

## 第二十三章

<div data-mb-solution="ch23-sol01" data-mb-for="ch23-ex01">

**解。** 若 $X$ 有紧 Hausdorff 紧化 $K$，则 $X$ 同胚于 $K$ 的子空间。$K$ 完全正则，所以对 $X$ 的相对闭集写成 $F\cap X$（$F$ 在 $K$ 中闭），先在 $K$ 中用连续函数分离点与 $F$，限制该函数即得 $X$ 所需的函数。反之，若 $X$ 完全正则，求值映射式（23.1）为嵌入，取闭包式（23.2）得到一个紧 Hausdorff 紧化。若 $X$ 已紧，$e_X(X)$ 在 Hausdorff 积中是紧子集且为闭集，所以闭包等于它本身。

</div>

<div data-mb-solution="ch23-sol02" data-mb-for="ch23-ex02">

**解。** 取 $x_j=2\pi j+\pi/2$ 与 $y_j=2\pi j+3\pi/2$，对应函数值分别恒为 $1$、$0$。在两点紧化中，两列都趋向正无穷端，故该函数不能连续延拓到两点紧化；但它连续有界，可连续延拓至 $\beta\mathbb R$，故两点紧化不能在固定 $\mathbb R$ 的意义下映回 $\beta\mathbb R$。归一化反正切在正负两端极限分别为 $1,0$，所以一点紧化也不存在保持原空间的反向连续映射至两点紧化。正方向是 $\beta\mathbb R\to[-\infty,\infty]\to\mathbb R\cup\{\infty\}$，第一映射由泛延拓性质给出，第二映射识别两个端点。上述两个反向映射均因存在仅在其中一个紧化上可延拓的连续函数而被式（23.3）排除。

</div>

<div data-mb-solution="ch23-sol03" data-mb-for="ch23-ex03">

**解。** 第一坐标嵌入所得的闭包为 $[0,1]$，只添入 $0$。记 $g(x)=(1+\sin(1/x))/2$；由两个坐标的求值映射所得闭包是原来的图像加 $\{0\}\times[0,1]$。若极限点的第一坐标正，因 $g$ 在那里连续，第二坐标必须为该点的 $g$ 值。若第一坐标为零，给定任意 $v\in[0,1]$，选 $\theta$ 使 $\sin\theta=2v-1$，取 $x_j=(\theta+2\pi j)^{-1}$，$j$ 充分大时 $x_j\in X$、$x_j\to0$ 而 $g(x_j)=v$。所以所得闭包包含整条竖直线段。投影到第一坐标将该线段映至单点 $0$，其余各纤维均为单点。

</div>

<div data-mb-solution="ch23-sol04" data-mb-for="ch23-ex04">

**解。** 对 $f:\mathbb N\to[0,1]$，在每个 $[n,n+1]$ 上作线性插值并在 $x\le1$ 取常数 $f(1)$，得到连续 $F:\mathbb R\to[0,1]$。由泛延拓定理，$F$ 可延拓至 $\beta\mathbb R$。对任意两个不同的 $\beta\mathbb N$ 点，积模型中的某个坐标函数 $f$ 的延拓取值不同。若两点具有相同像，延拓后的 $F$ 在两个像处同值，而将这个延拓与包含映射的延拓 $\beta\mathbb N\to\beta\mathbb R$ 复合，得到 $f$ 在 $\beta\mathbb N$ 上的连续延拓（由泛性质的唯一性，它就是相应坐标函数），矛盾。故延拓单射，紧源到 Hausdorff 的连续单射为拓扑嵌入。其像闭且包含 $\mathbb N$；而 $X$ 在 $\beta X$ 稠密，连续像落在 $X$ 的像的闭包中。由两向包含即得所需像闭包等式。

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

**解。** $A\in n+q$ 等价于 $A-n\in q$。另一方面，$D_n(A)=\{k:k+n\in A\}=A-n$，故 $A\in q+n$ 也等价于同一个条件。对有限集合 $A$，每个 $A-n$ 都有限；若 $q$ 自由，$D_q(A)=\varnothing$，所以 $A\notin p+q$，对任意 $p$ 均成立。若 $q=n$ 是主点而 $p$ 自由，则 $D_n(A)=A-n$ 有限，仍有 $A\notin p+n$。正整数上的超滤子是自由的当且仅当不含有限集，因此两种情形都成立。

</div>

<div data-mb-solution="ch24-sol02" data-mb-for="ch24-ex02">

**解。** 取开闭集 $\widehat A$。由构造，$p+q$ 在其中；而对每个主点 $b_j$，由于 $A-b_j$ 与全体 $a_i$ 构成的集合之交为有限集，$A-b_j\notin p$，故 $p+b_j\notin\widehat A$。又因为全体 $b_j$ 的集合属于 $q$，$q$ 的每个基本开邻域 $\widehat B$（$B\in q$）都与这些主点相交：$B$ 与全体 $b_j$ 的交属于 $q$，故非空。因此左平移下 $\widehat A$ 的逆像包含 $q$ 却不包含它的任何开邻域，映射在 $q$ 处不连续。这个论证说明该左平移在指定超滤子处不连续。

</div>

<div data-mb-solution="ch24-sol03" data-mb-for="ch24-ex03">

**解。** 记 $B_k=\{n:n\equiv k\bmod m\}$，其中 $k\in\mathbb Z/m\mathbb Z$。有限划分恰有一个成员 $B_a$ 在 $p$ 中。对任意 $n$，$B_k-n=B_{k-n}$，所以 $D_p(B_k)=B_{k-a}$。由式（24.1），$B_k\in p+p$ 当且仅当 $B_{k-a}\in p$，即 $k=2a$。幂等性迫使 $2a=a$，在循环群中消去 $a$ 得 $a=0$。因此 $p$ 选中的块是 $B_0=m\mathbb N$。上述必要条件并未提供超滤子幂等的充分条件。

</div>

<div data-mb-solution="ch24-sol04" data-mb-for="ch24-ex04">

**解。** 归纳时把尾集合改为 $\{n:n>2\sum_{j=1}^{k}x_j\}$ 即可；这个集合依然余有限，所以与原有的有限个 $A^*$ 条件可以同时满足，也不会破坏有限和同色的归纳不变量。若两个有限指标集不同，令 $i$ 为其对称差的最大元素。两和相减后，绝对值至少为 $x_i-\sum_{j<i}x_j>0$，因为较小指标的系数只能是 $0,\pm1$。故两和不同。此构造仅利用幂等超滤子的自由性，不给出所选整数的统一上界。

</div>

<div data-mb-solution="ch24-sol05" data-mb-for="ch24-ex05">

**解。** 若 $A$ 属于一个幂等 $p$，§24.3 的构造无须重新划分，可直接在给定集合 $A$ 内构造严格递增序列，使其全部非空有限指标和均属于该集合。特别地，$x_1,x_2,x_1+x_2$ 均在 $A$，且 $x_1\ne x_2$，与第一项条件矛盾。如果只排除 $u,2u$，序列的有限和不允许重复同一指标，因此并没有要求 $2x_1$ 落在 $A$。第二项条件确可与超滤子的幂等性相容：将正整数按 $2$ 在其素因子分解中出现的次数之奇偶分为两类。将 $u$ 乘以二必使其属于另一划分块，每一类都不包含一对 $u,2u$；任何幂等超滤子却必选这两类中的一类。这与定理不矛盾。

</div>

## 第二十五章

<div data-mb-solution="ch25-sol01" data-mb-for="ch25-ex01">

**解。** 令 $h(x)=\log(x/(1-x))$，这是从 $(0,1)$ 到 $\mathbb R$ 的严格递增同胚。取 $\rho(x,y)=|h(x)-h(y)|$，则 $h$ 关于新度量为到完备实直线的等距双射，故 $\rho$ 完备且诱导原拓扑。对 $x_n=1/(n+1)$，有 $h(x_n)=-\log n$，所以 $\rho(x_n,x_{2n})=\log2$ 恒定且不趋于零。因此原度量的 Cauchy 序列在新度量下不是 Cauchy 序列。

</div>

<div data-mb-solution="ch25-sol02" data-mb-for="ch25-ex02">

**解。** $C$ 在实线上闭且有界，所以用相对的通常距离是可分、紧且完备的。删去零点后，每个 $1/n$ 都有相对开区间仅包含该点，因而剩余空间带离散拓扑。定义离散度量，任意两个不同点的距离为一，Cauchy 列最终必须恒定，所以该度量相容且完备；空间可数，故 Polish。但是全体单点构成开覆盖，有限个单点只覆盖有限多个点，因此这个无穷离散空间不紧。

</div>

<div data-mb-solution="ch25-sol03" data-mb-for="ch25-ex03">

**解。** 记 $\{x:x_m=1\}$ 为第 $m$ 个坐标取一的开柱集，则
$$
Z=\bigcap_{n\ge1}\bigcup_{m\ge n}\{x:x_m=1\}.
$$
每个内层并都开且稠密，因为任何指定了有限多个坐标的柱都可在编号更大的坐标取一；交集也是稠密的（任何有限坐标约束均可延伸到含无穷多个一的数列）。对 $(k_j)_{j\ge1}\in\mathbb N_0^\mathbb N$，依次写 $k_1$ 个零、一个一、$k_2$ 个零、一个一，如此继续。每个 $Z$ 中的二进制列都能唯一确定相邻一之间及第一个一之前的零的个数，给出双射。确定原列的有限多段即可确定输出的任意给定有限前缀，故编码映射连续；反向映射中只须确定第 $j$ 个一即可确定前 $j$ 段零个数，所以逆映射亦连续。

</div>

<div data-mb-solution="ch25-sol04" data-mb-for="ch25-ex04">

**解。** 开柱是对有限个坐标规定某个值的交。单个坐标在离散空间里既开又闭，所以这类非空柱既开又闭。取未规定的一个坐标，该柱在该坐标上的连续投影是全体 $\mathbb N$，而无穷离散空间不紧，故该柱不紧。若某点有紧邻域 $K$，可在 $K$ 的某个含该点的开集中选取包含于其中的一个开柱。此柱在环境中闭，因而在 $K$ 中也闭，紧集 $K$ 的该闭子集应紧，矛盾。

</div>

<div data-mb-solution="ch25-sol05" data-mb-for="ch25-ex05">

**解。** 非空闭子空间可取原空间相容完备度量的限制，因闭性仍完备；它也可分，因而仍 Polish。若它可数又没有孤立点，每个单点都是闭而无内点，故该子空间为可数个无处稠密集的并，违反 Baire 定理。故必有孤立点。另一方面，通常拓扑下的 $\mathbb Q$ 可数而没有孤立点，同一论证给该空间不是 Polish；枚举其全部点，并以离散空间 $\mathbb N$ 为定义域。离散定义域到任何拓扑空间的函数都连续，枚举给出的确是连续满射，说明一般的连续像并不保 Polish 性。

</div>

## 第二十六章

<div data-mb-solution="ch26-sol01" data-mb-for="ch26-ex01">

**解。** 令 $U=(0,1)\cup(1,2)$，$A$ 与它的对称差为可数有理数集。实直线上每个单点闭且内部为空，因此差集贫。$U$ 的闭包是 $[0,2]$，其内部是 $(0,2)$，严格包含 $U$（其差为单点 $1$），所以 $U$ 不是正则开。按命题 26.3，$(0,2)$ 是唯一的正则开代表。这也可直接看出：将 $U$ 改为 $(0,2)$ 只增加一个单点，故仍与原集合相差贫集。

</div>

<div data-mb-solution="ch26-sol02" data-mb-for="ch26-ex02">

**解。** $\mathbb Q$ 是单点闭集的可数并，故 Borel，其补也 Borel。$f$ 仅取零和一，目标开集的原像只有空集、实线、$\mathbb Q$ 或其补集四种，因此 $f$ 可测。取 $G=\mathbb R\setminus\mathbb Q$，它是稠密 $G_\delta$，且 $f|_G$ 恒为零，所以连续。但在任一实数的任一开邻域中有有理数也有无理数，因而 $f$ 在其中能同时取零和一，振幅不可能小于 $1/2$，所以原函数处处不连续。

</div>

<div data-mb-solution="ch26-sol03" data-mb-for="ch26-ex03">

**解。** 由命题 26.2，每个 $f_j$ 的开集原像具有 Baire 性质；对每个 $j$ 应用定理 26.4 取稠密 $G_\delta$ 集 $G_j$，使相应函数的限制连续。令 $G=\bigcap_jG_j$。它仍是可数个稠密开集的交，由 $X$ 是 Baire 空间知它稠密；由 $G_\delta$ 子空间定理，$G$ 以相对拓扑仍为 Polish。限制到更小的 $G$ 后各坐标映射依旧连续；积拓扑的子基原像只依赖一个坐标，故联合映射亦连续。

</div>

<div data-mb-solution="ch26-sol04" data-mb-for="ch26-ex04">

**解。** Borel 集有 Baire 性质。若 $A$ 不是贫集，由 Pettis 引理，$A-A$ 包含零点的开邻域。$A$ 是子群，故 $A-A=A$；因此存在 $\varepsilon>0$ 使 $(-\varepsilon,\varepsilon)\subset A$。对任意 $x\in\mathbb R$，选正整数 $n$ 使 $|x/n|<\varepsilon$，于是 $x/n\in A$，由加法封闭性 $x=n(x/n)\in A$。故 $A=\mathbb R$。$\mathbb Q$ 是可数个闭单点的并，每个单点都无内点，所以它虽然稠密，仍属于贫集情形，不满足 Pettis 引理的非贫假设。

</div>

<div data-mb-solution="ch26-sol05" data-mb-for="ch26-ex05">

**解。** 实线加法群是 Baire 拓扑群，目标实线第二可数。题设的加法性给出群同态，开集原像的 Baire 性质由题设提供，故推论 26.6 得 $f$ 连续。令 $c=f(1)$，由加法性及取负可知 $f(m)=mc$ 对所有整数 $m$ 成立。若 $n>0$，则 $n f(m/n)=f(m)=mc$，所以 $f(q)=cq$ 对所有有理数 $q$ 成立。任取有理列 $q_j\to x$，由连续性得 $f(x)=\lim_jcq_j=cx$。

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

**解。** 每项是截断的坐标距离；由 $\min(1,a+b)\le\min(1,a)+\min(1,b)$ 可逐项求和得三角不等式。若和为零，每个坐标差都为零；同时平移不改任何坐标差。给定度量球半径 $\varepsilon$，选 $N$ 使 $\sum_{n>N}2^{-n}<\varepsilon/2$，再只限制前 $N$ 个坐标，使这些有限项之和小于 $\varepsilon/2$，即保证点属于指定度量球。反过来，若一个乘积邻域在有限多个坐标 $j$ 要求 $|x_j-y_j|<\delta_j$，取度量半径小于这些 $2^{-j}\min(1,\delta_j)$ 的最小值，即可同时满足要求。对于不限制坐标的积邻域，任意球均满足要求。因此两种拓扑相同。

</div>

<div data-mb-solution="ch27-ex03-answer" data-mb-for="ch27-ex03">

**解。** 取离散拓扑的加法 $\mathbb R$ 仍是 Hausdorff 拓扑群；在零点，$\{0\}$ 已是局部基。取距离 $d(x,y)=\mathbf1_{\{x\ne y\}}$，它左、右不变并诱导离散拓扑。若有可数开集基，那么每个单点开集 $\{x\}$ 都必须包含一个包含 $x$ 的基本开集；该基本开集只可能就是 $\{x\}$。实数不可数，故不存在全空间的可数拓扑基。定理中的条件仅为单位元处可数局部基。

</div>

<div data-mb-solution="ch27-ex04-answer" data-mb-for="ch27-ex04">

**解。** $\sqrt{a+b}\le\sqrt a+\sqrt b$，并且用一截断仍保三角不等式，所以 $d_2$ 是度量。两者都平移不变；对 $0<\varepsilon<1$，$d_1<\varepsilon^2$ 等价于 $d_2<\varepsilon$，故相容且一致等价。若有 $d_2\le C d_1$，取 $|x-y|=t\downarrow0$，比值 $d_2/d_1=t^{-1/2}$ 无界。若有 $d_1\le C' d_2$，取 $t\to\infty$，此时 $d_2=1$ 而 $d_1=t$。所以故不满足双 Lipschitz 等价。

</div>

<div data-mb-solution="ch27-ex05-answer" data-mb-for="ch27-ex05">

**解。** 共同左乘 $a$ 后，每个坐标的像变为 $a(g(i)),a(h(i))$，因为 $a$ 单射，各坐标像的相等关系保持不变，所以 $d_L$ 左不变。单位置换与 $(12)$ 在第一、第二坐标处的像不同，距离为 $1/2+1/4=3/4$。两者右乘 $s=(23)$ 后，像不同的坐标为 $i$ 使 $s(i)\in\{1,2\}$，即第一、第三坐标；距离为 $1/2+1/8=5/8$。这两个距离不同，所以不右不变。

</div>

## 第二十八章

<div data-mb-solution="ch28-ex01-answer" data-mb-for="ch28-ex01">

**解。** 加法群逆元为 $-x$，而 $|-x-(-y)|=|x-y|$，所以 $d_R=d_L=D$。有理数在完备的实数空间中稠密，且加法在该处已经连续，故度量完备化是带通常加法的 $\mathbb R$。例如 $q_n=\lfloor10^n\sqrt2\rfloor/10^n$ 为有理 Cauchy 列，在 $\mathbb R$ 趋于 $\sqrt2$；若它也在有理数中收敛，按实数空间的拓扑，该极限必为同一个 $\sqrt2$，矛盾。

</div>

<div data-mb-solution="ch28-ex02-answer" data-mb-for="ch28-ex02">

**解。** 当 $m>n$，对每个 $i\le n$ 两置换都将该坐标映至 $i+1$。因而 $d_L(g_n,g_m)\le\sum_{i>n}2^{-i}=2^{-n}$。但逆置换在第一坐标的值分别为 $n+1$ 与 $m+1$，所以 $d_R(g_n,g_m)=d_L(g_n^{-1},g_m^{-1})\ge1/2$。这恰好给出左 Cauchy 而非右 Cauchy 的距离估计。

</div>

<div data-mb-solution="ch28-ex03-answer" data-mb-for="ch28-ex03">

**解。** 设已给的有限部分双射为 $f:S\to T$，$S,T$ 同基数。取 $U=S\cup T$。在 $S$ 上保持 $f$ 不变，再用任意双射把 $U\setminus S$ 送到 $U\setminus T$；二者同基数，所以存在所需的有限双射。所得是 $U$ 上的置换，令它在 $U$ 外为恒等便是有限支撑置换。对给定 $g$，取 $S=\{1,\ldots,N\}\cup g^{-1}(\{1,\ldots,N\})$、$T=g(S)$，把 $g|_S$ 按此延拓。这样 $h_N$ 在前 $N$ 个坐标与原置换的像一致，同时每个 $i\le N$ 的 $g^{-1}(i)$ 也在 $S$，故 $h_N(g^{-1}(i))=i$，故逆置换的相应坐标亦一致。

</div>

<div data-mb-solution="ch28-ex04-answer" data-mb-for="ch28-ex04">

**解。** 在加法群中取负不改各坐标绝对差，所以双边度量就是给定度量。若 $(x^{(j)})$ 是 Cauchy 列，则固定第 $n$ 坐标，利用度量阈值 $2^{-n}\varepsilon$（$0<\varepsilon<1$）可知这一坐标是实数 Cauchy 列。令各实极限组成数列 $x$；前 $N$ 个坐标分别收敛，尾部度量总贡献小于或等于 $2^{-N}$，所以全列在乘积度量中趋于 $x$。因此全空间完备。任一数列可由保留前 $N$ 坐标、其余坐标取零的数列在同一度量下逼近，误差至多 $2^{-N}$，所以有限支撑子群稠密，完备化为全空间。

</div>

<div data-mb-solution="ch28-ex05-answer" data-mb-for="ch28-ex05">

**解。** 把 (28.3) 用到整个 $S_\infty$。对其任一 $D$-Cauchy 列，正向与逆向各坐标的取值最终恒定，记极限分别为 $g,h$。例如 $h(j)=i$ 时，最终 $g_n^{-1}(j)=i$，所以最终 $g_n(i)=j$，给 $g(i)=j$。反过来同理，得到 $gh=hg=\mathrm{id}$。因此 $g$ 仍是置换，由有限首项和统一尾和估计可知 $D(g_n,g)\to0$，故 $D$ 是相容的完备度量。
若存在另一个相容且完备的左不变度量，推论 27.3 保证它与 (28.3) 的左度量有同样的 Cauchy 列。例 28.3 的循环置换就会在该完备度量下收敛，却因逐坐标极限不是满射（其值域不含一）而在原拓扑没有置换极限。这是矛盾，所以相容完备的度量不能兼具左不变性。

</div>

## 第二十九章　序列闭包、商拓扑与 Arens 两层空间

<div data-mb-solution="ch29-ex01-answer" data-mb-for="ch29-ex01">

若 $(\alpha_n)$ 各项低于 $\omega_1$，则 $\beta=\sup_n\alpha_n$ 仍是可数序数。邻域 $(\beta,\omega_1]$ 不含该序列的任何项，故它不能趋于 $\omega_1$。但任一包含 $\omega_1$ 的开邻域都含一段尾区间，从而含有低于 $\omega_1$ 的点，所以 $[0,\omega_1)$ 并不闭。取函数 $f(\omega_1)=1$、其余为零。极限低于 $\omega_1$ 的序列最终在开集 $[0,\omega_1)$ 中，而趋于 $\omega_1$ 的序列最终等于 $\omega_1$（否则可抽取所有项均为可数序数的子列，仍须趋于 $\omega_1$）。所以 $f$ 序列连续；$\{1\}$ 的原像不是开集，因而不连续。

</div>

<div data-mb-solution="ch29-ex02-answer" data-mb-for="ch29-ex02">

偶数行各有无穷多个点，奇数行各只有一个，所以以 $B$ 中的点为项的序列所能收敛到的行点恰是 $p_{2k}$。从任一孤立点序列都不能直接收敛至 $p$，因此 $s(B)=B\cup\{p_{2k}:k\ge1\}$。再次取序列闭包，$p_{2k}\to p$，其余奇数行仍只有一个孤立点且不含自己的行点，故 $s(s(B))=B\cup\{p_{2k}:k\ge1\}\cup\{p\}$。

</div>

<div data-mb-solution="ch29-ex03-answer" data-mb-for="ch29-ex03">

将邻域基列为 $W_k$。每个 $W_k$ 含所有足够大的行的某个尾段，因此可递归选取严格递增的行号 $n_k$ 和一个 $p_{n_k,m_k}\in W_k$。定义 $a(n_k)=m_k+1$，其他行的值取一。则 $U(1,a)$ 是 $p$ 的邻域而与所选点集不交，故对每个 $k$ 都有 $W_k\not\subseteq U(1,a)$。这与邻域基的定义矛盾。

</div>

<div data-mb-solution="ch29-ex04-answer" data-mb-for="ch29-ex04">

第零副本的极限映至 $p$，其第 $n$ 个孤立点映至 $p_n$；第 $n$ 副本（$n\ge1$）的极限映至 $p_n$，第 $m$ 个孤立点映至 $p_{n,m}$。若集合的原像在每个副本里开，则凡含 $p_n$ 时，该集合必含第 $n$ 行的某个尾段；凡含 $p$ 时，则该集合还含指标充分大的 $p_n$，每行尾段可有独立阈值。这恰好给出（29.1）及行邻域的开条件。反过来，具备这些条件的集合在每个副本的原像均为开集。上述映射为满射，且已验证集合为开集当且仅当其原像开，故为商映射。

</div>

<div data-mb-solution="ch29-ex05-answer" data-mb-for="ch29-ex05">

若 $Y$ 闭，$Y$ 内任一序列闭集 $B$ 也在全空间中序列闭，因为取 $B$ 中序列的全空间极限仍在 $Y$，且在子空间拓扑中也是极限。于是 $B$ 闭。若 $Y$ 开，取 $B\cup(X\setminus Y)$；某一列若极限在 $Y$，尾部一定进入 $Y$，于是尾部属于 $B$，极限也在 $B$。所以这个并集在全空间序列闭，因而闭；与 $Y$ 取交便得 $B$ 在 $Y$ 内闭。最后取 $Y$ 是 $S_2$ 的孤立点与 $p$ 的并。全体孤立点在 $Y$ 中的相对闭包仍含 $p$，但没有一列孤立点趋于 $p$；它们在 $Y$ 中序列闭而不闭，故 $Y$ 不是序列空间。

</div>

## 第三十章　几乎不交族与紧的两层序列空间

<div data-mb-solution="ch30-ex01-answer" data-mb-for="ch30-ex01">

子空间 $A$ 的各点都孤立，由于该集合无限，单点开覆盖没有有限子覆盖。$p_A$ 的每个邻域均包含 $A$ 中除有限多个之外的全部点，故 $p_A\in\overline A$。对别的新点 $p_B$，可删掉有限交 $A\cap B$ 得到与 $A$ 不交的邻域；对不属于 $A$ 的整数用单点邻域。$\infty$ 也不在闭包，因为 $X_\mathcal A\setminus K_A$ 与 $A$ 不交且含 $\infty$。故闭包恰为 $K_A$。

</div>

<div data-mb-solution="ch30-ex02-answer" data-mb-for="ch30-ex02">

若 $\mathcal A=\{A_1,A_2,\ldots\}$，取 $F_n=\{1,\ldots,n\}$，则 $F_n\cup K_{A_1}\cup\cdots\cup K_{A_n}$ 的补集构成 $\infty$ 处的递减可数基：任一（30.1）型有限并均包含于上述某个紧集。反过来，若有可数邻域基，可先将每项缩小为（30.1）型有限并的补集，仍是可数基。对任意 $p_A$，存在不含它的 $\infty$ 邻域，故必有一个基邻域不含它。于是可数个基邻域的补集之并包含所有附加点 $p_A$。每个补集仅含有限个附加点，所以 $\mathcal A$ 至多可数，矛盾。

</div>

<div data-mb-solution="ch30-ex03-answer" data-mb-for="ch30-ex03">

设 $E$ 为偶数集，$O$ 为奇数集；$O$ 与每个分支不交，故族在全体整数上还可加入 $O$，并不是最大几乎不交族。$E$ 不能被有限分支几乎覆盖，因为存在不属于选定有限分支的分支，其与选定分支之并仅有限交，且包含于 $E$。但是 $E$ 的每个无限子集都与某个分支相交无穷，这是在 $E$ 内的极大性，所以不存在以 $E$ 中点为项的序列收敛至 $\infty$。各分支极限点属于 $E$ 的序列闭包，得到各 $p_A$，再取这些互异附加点的序列得到极限 $\infty$。相比之下，递增枚举 $O$ 时，每个（30.1）的有限并仅与该序列中的有限多个项相交，所以该序列直接收敛至 $\infty$。

</div>

<div data-mb-solution="ch30-ex04-answer" data-mb-for="ch30-ex04">

取互异附加点序列 $p_{A_n}$。整数处有单点邻域，不含任何附加点；任一新点处有只含自身这一个附加点的邻域。因此该互异附加点序列的任意子列在原空间都没有极限，$\Psi(\mathcal A)$ 不序列紧致，并不取决于极大性。加入 $\infty$ 后，该序列最终不属于任一个（30.1）的有限并，故趋于无穷远点。

</div>

<div data-mb-solution="ch30-ex05-answer" data-mb-for="ch30-ex05">

若族极大而连续 $f:\Psi(\mathcal A)\to\mathbb R$ 无界，由每个附加点的基本邻域均含自然数点可知自然数集稠密，因而，每个非空开集 $\{|f|>M\}$ 均包含自然数点。每次选择阈值 $M$ 大于此前所有选点的函数值绝对值及当前步的正整数编号，再取满足该阈值的整数，故可取互异整数 $n_j$ 使 $|f(n_j)|\to\infty$。由极大性存在 $A$ 含无穷多个 $n_j$；由这些项构成的互异子列趋于 $p_A$，由连续性相应函数值序列应趋于实数 $f(p_A)$，矛盾。若族不极大，取一个与每个分支交有限的无限整数集 $D$，枚举为 $\{d_1,d_2,\ldots\}$。定义 $f(d_j)=j$，所有其余点（包括附加点）取零。整数孤立，只需验证函数在各附加点处连续：每个 $p_A$ 的某个基本邻域与 $D$ 不交，故在该邻域 $f$ 恒为零。该函数连续且无界，故空间不伪紧。

</div>

## 第三十一章

<div data-mb-solution="ch31-ex01-answer" data-mb-for="ch31-ex01">

有 $\sup_{n\geq1}(\omega+n)=\omega+\omega$。任给 $\beta<\omega+\omega$，若 $\beta<\omega$，所有序列项都超过它；若 $\omega\leq\beta<\omega+\omega$，则 $\beta=\omega+k$ 对某有限 $k$ 成立，从 $n>k$ 起序列就在 $(\beta,\omega+\omega]$ 内。由极限序数的尾邻域基得到收敛到 $\omega+\omega$。关于极限点 $\omega$，开初段 $[0,\omega+1)$ 是它的邻域，但所有 $n\geq1$ 的 $\omega+n$ 都不属于它，所以并不收敛到 $\omega$。

</div>

<div data-mb-solution="ch31-ex02-answer" data-mb-for="ch31-ex02">

开初段 $[0,\alpha)$（$\alpha<\omega_1$）覆盖整个 $L$，因此若子集紧，则有限个初段覆盖它，由其中最大的初段，得到序数上界。$L$ 为 Hausdorff，紧子集为闭集。反之若 $C$ 闭且 $C\subseteq[0,\beta]$ 对某 $\beta<\omega_1$，则 $C$ 是紧闭段的闭子集，因此紧。例子 $D=[0,\omega)$ 含所有有限序数，是有界但不闭的；其未包含极限点 $\omega$。其所有单点构成无有限子覆盖的开覆盖，亦可直接证明其非紧性。

</div>

<div data-mb-solution="ch31-ex03-answer" data-mb-for="ch31-ex03">

令 $\beta=\sup D$，可数性保证 $\beta<\omega_1$。尾开邻域 $(\beta,\omega_1]$ 与 $D$ 不交，故 $\omega_1$ 不是 $D$ 的闭包点。而每个末端的尾邻域都与整个 $L$ 相交，所以 $\omega_1\in\overline L$。这与可数紧度的定义矛盾，即任一集合的闭包点应属于其某个可数子集的闭包。同时从 $L$ 取出的任何序列值域可数，从前一论证知其不可能收敛到 $\omega_1$。因而 $L$ 在 $K$ 中序列闭却并非闭，违反序列空间的定义。

</div>

<div data-mb-solution="ch31-ex04-answer" data-mb-for="ch31-ex04">

随着 $n\to\infty$，有限偶序数序列 $2n$ 与有限奇序数序列 $2n+1$ 都收敛到 $\omega$。若 $f$ 连续，两列像都应趋于 $f(\omega)$；一列恒零，另一列恒一，矛盾。因此所规定的赋值不能连续延伸。反向的例子取 $f=\mathbf1_{\{0\}}$，即在零处为一，其他点为零。零单点是开闭集（序拓扑中零孤立，Hausdorff 中单点闭），故该函数连续、非恒定，但从序数一开始整段恒零。

</div>

<div data-mb-solution="ch31-ex05-answer" data-mb-for="ch31-ex05">

对每个 $f_k$ 使用定理 31.2，取各函数恒定尾段的下界 $\alpha_k<\omega_1$。由 (31.1)，$\alpha=\sup_k\alpha_k$ 仍小于 $\omega_1$，因此从 $\alpha$ 起所有函数同时恒定。不可数族不一定具有这样的共同尾段：对每个 $\gamma<\omega_1$ 取 $g_\gamma=\mathbf1_{[0,\gamma]}$。这个初段既开（等于 $[0,\gamma+1)$）又闭，所以函数连续，且各自从 $\gamma+1$ 起恒零。但对任意共同下界候选 $\beta$，函数 $g_\beta$ 在 $\beta$ 处为一、在 $\beta+1$ 处为零，故在该尾段还未恒定。

</div>

## 第三十二章

<div data-mb-solution="ch32-ex01-answer" data-mb-for="ch32-ex01">

竖边 $\{\omega_1\}\times S$、横边 $K\times\{\omega\}$ 在 $T$ 中闭；与 $X$ 相交后得到 $A,B$，故相对闭。$A$ 的每个点 $(\omega_1,n)$ 在其子空间中可由 $K\times\{n\}$ 隔离，所以 $A$ 同胚于可数离散集，自身的单点开覆盖可数且无有限子覆盖。因此既不紧也不可数紧。$B$ 由第一坐标同胚于 $L$，据定理 31.1 可数紧但不紧。故两个边集的可数紧性不同。

</div>

<div data-mb-solution="ch32-ex02-answer" data-mb-for="ch32-ex02">

取开集 $U=X\setminus A$，其为开集，因为 $A$ 闭。对每个 $n<\omega$ 再取 $U_n=(K\times\{n\})\cap X$，因为 $n$ 孤立，$U_n$ 也开。这两类集合组成可数覆盖：$U$ 覆盖 $A$ 外的点，$U_n$ 覆盖 $A$ 上相应第 $n$ 点。如果只取有限多个 $U_n$，存在一个自然数 $m$ 未被选取，它对应的 $(\omega_1,m)\in A$ 既不属于 $U$，也不属于所选的 $U_n$，故未被覆盖。这是一个直接证明 $X$ 不可数紧的开覆盖。

</div>

<div data-mb-solution="ch32-ex03-answer" data-mb-for="ch32-ex03">

在第二因子 $S$ 中，有限初段 $[0,m]$ 与它的补 $(m,\omega]$ 都是开闭集。所以可取
$$
U_m=(K\times[0,m])\cap X,\qquad V_m=(K\times(m,\omega])\cap X .
$$
两者开且不交，前者包含 $A_m$，后者包含 $B$。若想对所有 $m$ 使用这对构造，就需要取所有 $U_m$ 的并及所有 $V_m$ 的交；但后一个交仅为 $B$，在 $X$ 中不是开集。任一 $(\beta,\omega)$ 的积邻域都包含 $(\beta,n)$ 对充分大的有限 $n$，因此任何这样的邻域都不能包含于 $B$。由有限初段的分离不能推出整个 $A$ 的分离。

</div>

<div data-mb-solution="ch32-ex04-answer" data-mb-for="ch32-ex04">

对每一有限行，定理 32.2 证明该行连续实函数最终恒定，而末端的连续性迫使其常值等于 $f(\omega_1,n)=1/(n+1)$。取所有行尾段及横边尾段下界的上确界 $\alpha<\omega_1$，再选固定 $\beta>\alpha$。由这条竖列的连续性，
$$
f(\beta,\omega)=\lim_{n\to\infty}f(\beta,n)
=\lim_{n\to\infty}\frac1{n+1}=0.
$$
因该 $\beta$ 属于横边的恒定尾段，所以整条横边的尾常值为零。延拓点的充分小积尾邻域中的值均为趋于零的行常数（或横边常数零），因此唯一连续延拓值为零。

</div>

<div data-mb-solution="ch32-ex05-answer" data-mb-for="ch32-ex05">

积邻域补集按 De Morgan 律为
$$
([0,\alpha]\times S)\ \cup\ (K\times[0,m]).
$$
两项均为紧集的有限积，因此它们的并在 $T$ 中紧，且不含 $p$；看作 $X$ 的子集仍紧。反之若 $C\subseteq X$ 为紧集，它在 Hausdorff 的 $T$ 中闭，且不含角，故 $T\setminus C$ 是 $p$ 的开邻域。由积拓扑基，存在某 $\alpha<\omega_1$、$m<\omega$ 使题中的积尾邻域包含于 $T\setminus C$。取补得到 $C$ 包含于该型紧集内。这证明了所列角邻域与一点紧化的邻域基确实一致。

</div>

## 第三十三章

<div data-mb-solution="ch33-ex01-answer" data-mb-for="ch33-ex01">

三个序列在普通实数轴中全都趋零。对下限拓扑，$1/n\geq0$ 对所有 $n$ 成立，故应收敛到零；$-1/n$ 始终在零左侧，不属于邻域 $[0,1)$，不能收敛。交替的 $(-1)^n/n$ 也有无穷多个负项，故不最终属于该邻域。由命题 33.1 的充分必要条件，故后两个序列均不在下限拓扑中收敛到零。

</div>

<div data-mb-solution="ch33-ex02-answer" data-mb-for="ch33-ex02">

在下限拓扑中，$[a,b)$ 既是基本开集又为闭集，补集 $(-\infty,a)\cup[b,\infty)$ 是开集。因此闭包、内部都等于 $[a,b)$ 本身；普通实数拓扑下闭包是 $[a,b]$，内部是 $(a,b)$。特征函数 $\mathbf1_{[a,b)}$ 只取零和一，任意实开集的原像均为全空间、空集、$[a,b)$ 或补集，四者都开，所以在下限拓扑中连续。因此开闭基本区间的特征函数连续。

</div>

<div data-mb-solution="ch33-ex03-answer" data-mb-for="ch33-ex03">

每个非空下限开集含一个非空的 $[a,b)$，且普通内部 $(a,b)$ 含有理点，故 $\mathbb Q$ 稠密。但若 $x$ 为无理数，考虑下限邻域 $[x,x+1)$。任何包含 $x$ 的有理端点基本区间 $[p,q)$ 必有 $p<x<q$（$p,q$ 有理且 $x$ 无理），于是它包含 $p<x$，不能成为 $[x,x+1)$ 的子集。故由有理端点构成的半开区间族不满足基的局部细化性质。可分性并不蕴含一组可数拓扑基。

</div>

<div data-mb-solution="ch33-ex04-answer" data-mb-for="ch33-ex04">

若 $O=\bigcup_{x\in A}(x,b_x)$ 且 $D=A\setminus O$，对其中两点 $x<y$，若 $y<b_x$ 便会推出 $y\in(x,b_x)\subseteq O$，与 $y\in D$ 矛盾。故 $b_x\leq y$，区间 $(x,b_x)$ 与后一个 $(y,b_y)$ 不交。从每个区间选取一个有理数，不交保证这些有理数各不相同。因此 $D$ 至多可数，但未必为有限集。因而余下点可由可数个对应覆盖项覆盖。

</div>

<div data-mb-solution="ch33-ex05-answer" data-mb-for="ch33-ex05">

在 $[0,1]$ 的下限相对拓扑中，$\{1\}=[1,2)\cap[0,1]$ 是开集，$[0,1-1/n)$（$n\geq2$）也开。这些区间随 $n$ 增大覆盖 $[0,1)$，与该单点合起来覆盖整个闭区间。任取有限多项，若未选取任何区间，则零未被覆盖；否则设所取区间的最大右端为 $b<1$，则 $(b+1)/2$ 没被这些项覆盖，亦不等于一，所以无有限子覆盖。故该闭区间在下限拓扑中非紧。但定理 33.1 与推论 33.1 均对任意子集成立，因此该闭区间仍 Lindelöf 且正规。

</div>

## 第三十四章

<div data-mb-solution="ch34-ex01-answer" data-mb-for="ch34-ex01">

若 $s=x+y>0$，取 $[x,x+1)\times[y,y+1)$ 即可，任一点的两坐标和不小于 $s$，不能在 $D$ 上。若 $s<0$，令 $\varepsilon=-s/3>0$，取 $[x,x+\varepsilon)\times[y,y+\varepsilon)$；其中任意点的坐标和严格小于 $s+2\varepsilon=s/3<0$，不属于 $D$。故每个不属于 $D$ 的点均有与 $D$ 不交的基本开邻域，从而反对角线闭。

</div>

<div data-mb-solution="ch34-ex02-answer" data-mb-for="ch34-ex02">

考虑 $\iota:\mathbb R_\ell\to\Delta$，$\iota(x)=(x,x)$。基本矩形 $[a,b)\times[c,d)$ 与 $\Delta$ 的原像是两半开区间之交，仍为下限开集。反过来第一坐标投影限制在 $\Delta$ 上是 $\iota$ 的连续逆，故 $\Delta$ 同胚于下限直线，不离散。具体地，$(x,x)$ 附近任一右上角局部矩形都含有形如 $(x+\varepsilon,x+\varepsilon)$。反对角线上第一坐标增加时第二坐标必减少，因而右上角矩形只能含本点，故该点是子空间中的孤立点。

</div>

<div data-mb-solution="ch34-ex03-answer" data-mb-for="ch34-ex03">

任一非空基本矩形的两个半开因子各含有理数，故其中有一对有理坐标，$\mathbb Q^2$ 稠密且可数。若两个连续函数在该集上一致，则它们的相等点集是连续映射 $(f,g)$ 到 $[0,1]^2$ 的闭对角线的原像，因而闭；该闭集包含整个稠密集，所以只能是 $P$。对一般连续实函数，类似地用 $\mathbb R^2$ 的闭对角线仍成立，因此限制映射 $C(P,\mathbb R)\to\mathbb R^{\mathbb Q^2}$ 为单射。后者基数是 $\mathfrak c^{\aleph_0}=\mathfrak c$，即所求上界。

</div>

<div data-mb-solution="ch34-ex04-answer" data-mb-for="ch34-ex04">

由命题 34.1，$D$ 闭且离散。任一 $A\subseteq D$ 本身在 $D$ 中闭，又由于 $D$ 在 $P$ 中闭，故 $A$ 在 $P$ 中闭；$D\setminus A$ 同样闭。若 $P$ 正规 Hausdorff，Urysohn 引理给 $f_A:P\to[0,1]$ 使在前一集合上取一、后一集合上取零。对不同 $A,B$，至少有一个点在其对称差中，所以 $f_A\ne f_B$。由 $|D|=\mathfrak c$ 得到至少 $2^{\mathfrak c}$ 个连续函数，而练习 34.3 的上界为 $\mathfrak c$，与 Cantor 定理矛盾。故假设的正规性不成立。

</div>

<div data-mb-solution="ch34-ex05-answer" data-mb-for="ch34-ex05">

覆盖为
$$
\{P\setminus D\}\cup\{[x,x+1)\times[-x,-x+1):x\in\mathbb R\}.
$$
每个矩形按命题 34.1 的证明恰含唯一反对角线点 $(x,-x)$。因此删去索引为 $x_0$ 的矩形则未覆盖 $(x_0,-x_0)$，其他矩形与补集均不含此点。任何子覆盖必须保留所有这些矩形，基数至少为连续统，不可能可数。另一方面，由定理 33.1，两个因子均遗传 Lindelöf。因此 Lindelöf 性对有限积并不封闭。

</div>

## 第三十五章

<div data-mb-solution="ch35-ex01-answer" data-mb-for="ch35-ex01">

由于 $0<a<1$，第一集合非空且不含第一坐标为 $a$ 的点，而投影上确界为 $a$，所以其最小上界是 $a^-$。第二集合已经有最大元素 $a^-$，上确界仍是 $a^-$。若再加入 $a^+$，最大元素改为 $a^+$，故上确界为该元素。三个集合的投影上确界相同，但其字典序上确界可以不同。

</div>

<div data-mb-solution="ch35-ex02-answer" data-mb-for="ch35-ex02">

由 $a^-$ 与 $a^+$ 直接相邻，有 $L_a=\{p:p<a^+\}$、$R_a=\{p:p>a^-\}$，为两个互补的开射线，故都开闭。自然投影下 $[0,a]$ 的原像为所有第一坐标不大于 $a$ 的点，即 $L_a\cup\{a^+\}$；虽然 $a^-$ 已在 $L_a$ 内，$a^+$ 不在其中。任何只依赖第一坐标的集合或者同时包含同一投影的两个点，或者同时排除，不能把这一对分开。因此普通区间的闭初段原像不能表示 $L_a$ 这一开闭切口。

</div>

<div data-mb-solution="ch35-ex03-answer" data-mb-for="ch35-ex03">

当 $x_n<x$ 严格增加且趋于 $x$ 时，任给 $x^-$ 的邻域，它含有某个 $(a^+,x^+)$，其中 $a<x$。充分大的 $n$ 满足 $a<x_n<x$，两种标签点都落在这个区间中，所以两列都趋 $x^-$。若 $x_n>x$ 严格递减趋 $x$，任给 $x^+$ 的邻域，取其中的 $(x^-,b^-)$（$x<b$），充分大的 $n$ 有 $x<x_n<b$，于是两列都趋 $x^+$。两种严格单调列的假设分别排除了相应端点。两种极限的投影相同，但在双箭头区间上是不同点。

</div>

<div data-mb-solution="ch35-ex04-answer" data-mb-for="ch35-ex04">

若每个右孤立点 $x$ 有 $b_x>x$ 使 $[x,b_x)\cap A=\{x\}$，对另一右孤立点 $y>x$ 必有 $y\geq b_x$，故 $(x,b_x)$ 与 $(y,b_y)$ 不相交。因为每个区间含有理数，从每个区间选取一个有理数得到右孤立点集到 $\mathbb Q$ 的单射。作为例子取 $A=\{1/n:n=1,2,\ldots\}$，对 $n\geq2$ 可于 $1/n$ 右侧、$1/(n-1)$ 之前选一个区间只遇到 $1/n$，当 $n=1$ 时由右端的相对基本邻域可知同样右孤立。但在通常实数拓扑中零为该集的极限点，且零不属于 $A$。

</div>

<div data-mb-solution="ch35-ex05-answer" data-mb-for="ch35-ex05">

可取 $a_n=x(1-1/(n+1))$ 与 $b_n=x+(1-x)/(n+1)$（$n\geq1$），由 $0<x<1$ 得 $0<a_n<x<b_n<1$，且分别严格递增至 $x$ 和递减至 $x$。则 $(a_n^+,x^+)$ 组成 $x^-$ 的邻域基，$(x^-,b_n^-)$ 组成 $x^+$ 的邻域基。$0^-$ 是最小点且有直接后继 $0^+$，初始开射线 $\{p:p<0^+\}$ 恰是其单点；$1^+$ 同理为孤立点。所以各点都有可数邻域基。然而若 $\mathcal B$ 是全局基，对每个 $x$ 要从中取 $B_x$ 使 $x^-\in B_x\subseteq L_x$。当 $x<y$，$B_x$ 不含 $y^-$、$B_y$ 却含有它，所以至少有连续统多不同基元。故第一可数性不蕴含第二可数性。

</div>

## 第三十六章

<div data-mb-solution="ch36-ex01-answer" data-mb-for="ch36-ex01">

对互异且有界的实数列 $x_n$，单调子列定理给一条严格递增或严格递减子列，单调性和实数完备性使它收敛到 $x\in[0,1]$。若严格递增，练习 35.3 说明 $x_n^-$ 与 $x_n^+$ 在这条子列上均收敛至 $x^-$；若严格递减，则均收敛至 $x^+$。由连续性，两列函数值收敛至同一个实数，其差绝对值趋零；与下界 $1/5$ 矛盾。因此不可能有无穷多个这样大的相邻跳跃。

</div>

<div data-mb-solution="ch36-ex02-answer" data-mb-for="ch36-ex02">

自然投影同时将 $x^-$、$x^+$ 映成 $x$，故 $J_\pi=\varnothing$。将 $[0,1]\cap\mathbb Q$ 无重复地枚举为 $q_1,q_2,\ldots$，定义 $f(p)=\sum_{n\geq1}2^{-n}\mathbf1_{R_{q_n}}(p)$。各开闭集特征函数连续且级数一致收敛，所以 $f$ 连续。对于有理位置 $q_n$，两侧函数值相差 $2^{-n}>0$；对于任何无理位置，两侧每一项都相等，和也相等。故跳跃集恰为有理点集，而无理点处的跳跃均为零。

</div>

<div data-mb-solution="ch36-ex03-answer" data-mb-for="ch36-ex03">

由定理 36.1，每个 $f_n$ 的非零跳跃位置 $J_{f_n}$ 至多可数。令 $A=\bigcup_n J_{f_n}$，仍可数。因为 $[0,1]$ 不可数，取 $a\notin A$；则 $f_n(a^-)=f_n(a^+)$ 对所有 $n$ 成立。因此这两个不同的相邻点在给定积映射下具有相同坐标，映射不单射。结论适用于任意这样的连续函数序列。

</div>

<div data-mb-solution="ch36-ex04-answer" data-mb-for="ch36-ex04">

当 $a\notin A$，目标点 $z$ 的纤维为 $\{a^-,a^+\}$，其下、上端分别为 $a^-,a^+$。因此目标开射线 $y<z$ 的原像是源空间 $\{p:p<a^-\}$，而 $y>z$ 的原像为 $\{p:p>a^+\}$，既不含 $a^-$，也不含 $a^+$，与纤维的定义一致。若 $a\in A$ 且 $z=(a,1)$，其纤维仅为 $a^+$，两射线原像分别是 $\{p:p<a^+\}$ 与 $\{p:p>a^+\}$。此时左射线原像包含 $a^-$。上述四个原像均为序拓扑中的开射线，这给出了两类纤维对应的开射线原像。

</div>

<div data-mb-solution="ch36-ex05-answer" data-mb-for="ch36-ex05">

定义 $F(p)=\pi(p)+\sum_n w_n h_{a_n}(p)$，其中可和正权重使第二项一致收敛，$F$ 连续。它对同一投影 $x$ 的两点之差恰为 $w_n$ 若 $x=a_n$，否则是零。因此由商分解性质，它诱导一个 $K_A$ 上的连续函数。若两个不同目标点有不同第一坐标 $x<y$，每个 $h_{a_n}$ 都随字典序非递减，而第一项增加 $y-x>0$，故对应像严格递增。若第一坐标相同却为两个不同目标点，此坐标一定在 $A$ 内，差是正权重。故该连续函数为单射；由于 $K_A$ 紧且实数轴 Hausdorff，连续单射到其像是闭的双射，因而为同胚。在每个保留分裂位置 $a_n$，两个相邻像之差为 $w_n$，而保留在目标序空间中的两个相邻点之间无其余点；严格保序性保证实数像中的开区间 $\bigl(F(a_n^-),F(a_n^+)\bigr)$ 不含任何像点，形成长度 $w_n$ 的间隙。

</div>

## 第三十七章

<div data-mb-solution="ch37-ex01-answer" data-mb-for="ch37-ex01">

每个 $1/n$ 都有充分小的开区间使它成为唯一落在 $F$ 内的点，故在第一步删除。零的任何邻域都含无穷多个 $1/n$，故保留。于是
$$
F^{(0)}=F,\qquad F^{(1)}=\{0\},\qquad F^{(2)}=\varnothing .
$$
空集的导集仍为空，所以第二阶段是首次稳定阶段，完美核为空；全部点都属于被删除的可数部分。

</div>

<div data-mb-solution="ch37-ex02-answer" data-mb-for="ch37-ex02">

设 $C$ 为中间三分之一 Cantor 集，即第 $k$ 轮保留下来的有限闭区间之并 $C_k$ 的交。给 $x\in C$ 和任意 $\varepsilon>0$，选正整数 $k$ 使 $3^{-k}<\varepsilon$（因为第 $k$ 阶段每个闭区间长度为 $3^{-k}$）。第 $k$ 阶段有一个长度 $3^{-k}$ 的保留闭区间含 $x$，它的两个端点在后续各阶段均被保留，故属于 $C$。任选其中一个不同于 $x$ 的端点 $y$，则 $0<|x-y|\leq3^{-k}<\varepsilon$，所以 $x$ 非孤立。因 $C$ 闭，每个导集点仍属 $C$，故 $C'=C$。此证明只使用 Cantor 集的构造，不依赖维数理论。

</div>

<div data-mb-solution="ch37-ex03-answer" data-mb-for="ch37-ex03">

设 $Y\subseteq X$ 为任意子空间，$D$ 是它的孤立点集，$\mathcal B$ 为 $X$ 的可数基。对每个 $x\in D$，有环境开集 $U$ 满足 $U\cap Y=\{x\}$，所以可取 $B_x\in\mathcal B$ 使 $x\in B_x\subseteq U$，得到 $B_x\cap Y=\{x\}$。对不同孤立点 $x,y$，$B_x$ 不可能等于 $B_y$，否则交 $Y$ 后会同时等于两个不同单点。于是 $x\mapsto B_x$ 为到可数基的单射，$D$ 至多可数。这里使用相对拓扑的基本邻域定义，不要求 $Y$ 为闭集。

</div>

<div data-mb-solution="ch37-ex04-answer" data-mb-for="ch37-ex04">

$F$ 在实轴上闭，因为额外的 $1+1/n$ 只有极限点一，已在闭区间内。每个 $1+1/n$ 在 $F$ 中孤立；闭区间内包括两个端点的每一点都非孤立。因此 $F'=[0,1]$，而闭区间再次取导集仍是自身。故完美核为 $[0,1]$，被删部分恰是 $\{1+1/n:n\geq1\}$，第一阶段达到稳定。取非空子空间 $[0,1]$，它没有孤立点，故 $F$ 不是散射空间。

</div>

<div data-mb-solution="ch37-ex05-answer" data-mb-for="ch37-ex05">

对任意有理数 $q$，序列 $q+1/n$ 由不同于 $q$ 的有理数构成并趋 $q$，所以 $\mathbb Q$ 的每一点在自身空间里非孤立。以它为原闭集（环境也为 $\mathbb Q$）时，$\mathbb Q'=\mathbb Q$，从第零阶段便稳定，完美核是自身。然而通常度量下 $\mathbb Q$ 不完备，例如收敛到无理数 $\sqrt2$ 的有理 Cauchy 列在 $\mathbb Q$ 中没有极限；若改环境为完备的 $\mathbb R$，$\mathbb Q$ 又不是闭集。因此都不满足命题 37.1 的假设，且 Cantor 二进制空间不可数，不可能单射入可数的 $\mathbb Q$。

</div>

## 第三十八章

<div data-mb-solution="ch38-ex01-answer" data-mb-for="ch38-ex01">

首次删除零与所有后继序数，余下非零极限序数正是
$$
K_2'=\{\omega,\omega\cdot2,\omega\cdot3,\ldots,\omega^2\}.
$$
这对应正左 $\omega$ 倍数中指标 $1,2,3,\ldots,\omega$ 的闭段。各有限指标为孤立点，唯一非零极限指标为末端，所以第二导集是 $\{\omega^2\}$。再删一次得到空集。前三个导集依次如上，首次空的高度为三，即定理 38.1 的 $2+1$。

</div>

<div data-mb-solution="ch38-ex02-answer" data-mb-for="ch38-ex02">

$\xi$ 的 Cantor 标准形最后指数为一，故按 (38.5) 它留在第一导集，但不留在第二导集，在第二次删点时消失。$\eta=\omega^3\cdot2$ 的最后指数为三，所以仍属于第三导集，在第四次删除时消失。虽然两点的最高指数均为三，删除阶段却分别是一和三。两点都小于 $\omega^4$，确实是题设闭段中的点。

</div>

<div data-mb-solution="ch38-ex03-answer" data-mb-for="ch38-ex03">

每个有限 $n$ 都有 $\ell(\omega^\omega)=\omega\geq n$，故最大点 $\omega^\omega$ 一直留在各有限导集里。对任意 $0<\xi<\omega^\omega$，其 Cantor 标准形的全部指数都为有限序数，因而 $\ell(\xi)$ 也是某个有限序数。取 $n>\ell(\xi)$，该点在第 $n$ 个导集已不存在；零也在第一步消失。所以全部有限导集的交恰为 $\{\omega^\omega\}$，即第 $\omega$ 个导集。随后一个点的导集为空，首次空的高度为 $\omega+1$，严格大于每个有限序数，不能由有限次导集迭代替代。

</div>

<div data-mb-solution="ch38-ex04-answer" data-mb-for="ch38-ex04">

第一个点的最后指数为零（有限常数项五），故依据 (38.2) 不是正左 $\omega$ 倍数。第二个点最后指数为一，可提取公共左因子 $\omega$ 得
$$
\omega^2+\omega\cdot3=\omega\,(\omega+3).
$$
所以它的正左 $\omega$ 商为 $\omega+3$。但最后指数一小于二，由同一判据，它不是正左 $\omega^2$ 倍数。这里公共因子必须放在左边；序数乘法并不服从交换律，不能交换两个序数乘法因子。

</div>

<div data-mb-solution="ch38-ex05-answer" data-mb-for="ch38-ex05">

$\alpha$ 可数时，超限归纳表明 $\omega^\alpha$ 可数：后继阶段是可数个较短序数段的拼接，极限阶段是可数族可数序数的上确界。因此 $[0,\omega^\alpha]$ 的所有顺序区间端点只有可数多个，其拓扑基可数。命题 31.1 给紧 Hausdorff，因此按 Urysohn 度量化定理为紧度量空间。定理 38.1 给它的导集到 $\alpha+1$ 时首次空，此时也首次稳定；若更早稳定就永不能再次删点。这说明它散射，并且高度为 $\alpha+1$。

对于不可数指数，已不能保证端点集合为可数集；例如 $\alpha=\omega_1$ 时，由连续性 $\omega^{\omega_1}=\sup_{\beta<\omega_1}\omega^\beta$，且 $\omega^\beta\geq\beta$ 对所有序数 $\beta$ 由超限归纳成立，故 $\omega^{\omega_1}\geq\omega_1$，并且闭段包含第三十一章的 $[0,\omega_1]$ 作为子空间（自然嵌入）。后者在 $\omega_1$ 处不第一可数，若整个空间第二可数，其子空间必第二可数、从而第一可数，矛盾。因此序数闭段的紧性仍在，但不能从上述可数性证明推出可度量化。

</div>

## 第三十九章

<div data-mb-solution="ch39-ex01-answer" data-mb-for="ch39-ex01">

由于 $2^n-1$ 与 $-1$ 模 $2^n$ 同余，在第 $n$ 层的圆坐标是 $e^{2\pi\mathrm i(2^n-1)/2^n}=e^{-2\pi\mathrm i/2^n}$，并且第零坐标为一。相邻坐标满足 $z_{n+1}^2=z_n$，故确是纤维点。这个点等于 $\iota(-1)$，对应 $\mathbb Z_2$ 中经各模剩余类嵌入的整数 $-1$；虽然它用无穷个一数位表示，仍对应普通整数的剩余类嵌入。

</div>

<div data-mb-solution="ch39-ex02-answer" data-mb-for="ch39-ex02">

每个坐标 $t\mapsto e^{2\pi\mathrm i t/p^n}$ 连续，所以按积拓扑定义 $\iota$ 连续。若 $\iota(s)=\iota(t)$，有 $(s-t)/p^n\in\mathbb Z$ 对每个 $n$ 成立，只有 $s=t$ 可能，故单射。对给定非空有限坐标基本邻域，选其中一点 $z$，记限制的最大指标为 $n$，取任意 $t$ 满足 $e^{2\pi\mathrm i t/p^n}=z_n$；由逐层取幂关系，$\iota(t)$ 所有较早的受限坐标也一致，因此落在该邻域。再取 $t_k=p^k$，对于固定 $n$，只要 $k\geq n$，第 $n$ 坐标就等于一，所以 $\iota(t_k)\to\iota(0)$。可是 $t_k$ 在实轴趋无穷，并不趋零，故 $\iota^{-1}$ 在其像上不连续。

</div>

<div data-mb-solution="ch39-ex03-answer" data-mb-for="ch39-ex03">

若采用另一实角分支 $\widetilde\theta=\theta+m$，则同一个 $z$ 在原图的纤维坐标为 $f=\iota(-\theta(\pi_0z))z$，在新图为
$$
\widetilde f=\iota(-\widetilde\theta(\pi_0z))z
=\iota(-m)f.
$$
由于 $m$ 是整数，其 $\iota$ 像的第零坐标为一，$\iota(-m)\in F$，故这只是纤维群中的固定平移。按 $\mathbb Z_p$ 剩余类识别，对应将每一层加上 $-m$ 的剩余类。圆弧坐标 $\pi_0z$ 不变。

</div>

<div data-mb-solution="ch39-ex04-answer" data-mb-for="ch39-ex04">

普通非负整数的二进制数位只有有限多个非零项，所以在 $\mathbb Z_2$ 中其高位从某一位起全为零。若普通整数为负数 $-m$（$m>0$），对充分大的 $n$，其模 $2^n$ 的代表是 $2^n-m=(2^n-1)-(m-1)$。因此代表的二进制高位（超过 $m-1$ 的有限位数）全为一，由各层相容性数位从某一位起全为一。交替零一的数位序列既不从某一位起全为零，也不从某一位起全为一，不可能来自普通整数。定理 39.2 说明纤维中属于单位分支的点恰是 $\iota(\mathbb Z)$，故该纤维点不在单位分支。

</div>

<div data-mb-solution="ch39-ex05-answer" data-mb-for="ch39-ex05">

在任意局部图 $I\times F$ 中，若一个子集连通，则其第二坐标投影连通。由于 $F$ 全不连通，第二投影必仅为一个点。然而任何非空相对开集都含某个积基集 $J\times U$，其中 $J$ 为圆弧上的非空开集、$U$ 为 $F$ 中非空开集。$F$ 无孤立点，所以 $U$ 有至少两个点，第二投影也多于一点。故局部图没有非空且连通的开子集。每点都有这样的开局部图；如果空间在该点局部连通，则能在此图内找到更小的连通开邻域，矛盾。这否定每一点的局部连通性，却不否定定理 39.1 已经证明的全局连通性。事实上整个 $\Sigma_p$ 自身是非空连通开集，故上述不存在非空连通开子集的结论仅限于包含在所述开局部图内的开子集，不能删去这一限定。

</div>

## 第四十章

<div data-mb-solution="ch40-ex01-answer" data-mb-for="ch40-ex01">

在 $p=2$ 时，$\pi_3^6$ 的分数为 $6/2^3=3/4$，而 $\pi_2^3$ 的分数为 $3/2^2=3/4$，所以同伦。其实由 $\pi_2=\pi_3^2$，这两个映射完全相同。另一方面 $\pi_0$ 代表 $1/2^0=1$，与 $3/4$ 不等，所以不同伦。不能直接比较层号不同的两个整数绕数，必须先换到同一层或同一分数。

</div>

<div data-mb-solution="ch40-ex02-answer" data-mb-for="ch40-ex02">

各 $\pi_j^{d_j}$ 分别代表 $d_j/p^j$，逐点相乘对应度数相加。因此所求分数为
$$
\sum_{j=0}^k \frac{d_j}{p^j}=\frac{\sum_{j=0}^k d_jp^{k-j}}{p^k}.
$$
也可以将每个 $\pi_j$ 改写成 $\pi_k$ 的 $p^{k-j}$ 次幂，直接在第 $k$ 层求普通整数度数。给定例子为 $2-1/3+4/9=19/9$。负指数对应圆周群中的逆元，所以度数也按负数计入。

</div>

<div data-mb-solution="ch40-ex03-answer" data-mb-for="ch40-ex03">

设 $f,g$ 圆周值且 $\|f-g\|_\infty<1$。对任意点与 $s\in[0,1]$，有 $|f+s(g-f)|\geq1-s|g-f|>0$，所以
$$
H_s=\frac{f+s(g-f)}{|f+s(g-f)|}
$$
给连续圆周值同伦。若只对原同伦的时间两端分别近似，仅可知各端点与各自的近似映射同伦；未得到连接两个近似端点的有限层同伦。而普通圆映射之间的度数比较需要这样的同伦（或另外证明度数相等）。定理 40.1 在整个参数区间一致近似原同伦，把两端包含在同一有限层的圆周值同伦中，由此可应用度数不变量。

</div>

<div data-mb-solution="ch40-ex04-answer" data-mb-for="ch40-ex04">

设 $\gamma$ 是从点 $a$ 出发且回到 $a$ 的闭路径。它的像在分支 $C=a\,\iota(\mathbb R)$ 内。对标准一维单纯形（区间），命题 40.2 给出唯一连续实参数 $t(s)$，使 $\gamma(s)=a\,\iota(t(s))$。因两端都为 $a$ 且 $\iota$ 单射，$t(0)=t(1)=0$。令 $H(s,u)=a\,\iota((1-u)t(s))$，这是保持两端为 $a$ 的连续同伦，从原闭路径同伦至常值路径。因此每个以 $a$ 为基点的闭路径类都平凡，基本群为平凡群。这里不需要实线参数化在整个分支上有连续逆，只需要沿该路径的实升角连续。

</div>

<div data-mb-solution="ch40-ex05-answer" data-mb-for="ch40-ex05">

连通性描述空间不能分为两个不交的非空开集；零阶奇异同调则用奇异一单纯形的边界确定各点所属的道路分支。这里道路分支有连续统多个，故由定理 40.2，
$$
H_0^{\rm sing}(\Sigma_p;\mathbb Z)
\cong\bigoplus_{C\in\mathcal P}\mathbb Z
$$
（直和表达的是每个零链仅含有限多个点）。道路分支集合基数为连续统，而所得自由 Abel 群具有以道路分支为指标的一组基，故其基数不可数，不与 $\mathbb Z$ 同构。另一方面 $\pi_0$ 在 (40.1) 中代表 $1$，给非零的圆周映射同伦类。正次数奇异同调仍为零，因为每个单纯形只能落在一个道路分支，且这些单纯形都能提升到可缩的实线。圆周值函数可同时反映所有分支之间的局部靠近和有限层粘合，不能仅由这种道路内的奇异链关系描述，故这两个不变量并不矛盾。

</div>

## 第四十一章

<div data-mb-solution="ch41-ex01-answer" data-mb-for="ch41-ex01">

同时在两圆上的点满足 $x^2+y^2=2r_n x$ 及 $x^2+y^2=2r_mx$。相减得到 $2(r_n-r_m)x=0$，由 $n\ne m$ 得 $x=0$，再代任一式得 $y=0$。所以交集仅为 $o$。在第 $n$ 圆上，参数式给距离平方
$$
|c_n(t)|^2=r_n^2[(1-\cos2\pi t)^2+\sin^2 2\pi t]
=4r_n^2\sin^2(\pi t).
$$
最大距离为 $2r_n=2/n$，在 $t=1/2$ 处取得。这一距基点的上界用于证明无限路径接合时的连续性。

</div>

<div data-mb-solution="ch41-ex02-answer" data-mb-for="ch41-ex02">

令 $W=C_1\cup\cdots\cup C_k$，定义 $R:E\to W$ 在 $W$ 上为恒等、在其余圆上恒为 $o$。非原点附近是单一圆的开弧，所以在那里映射是恒等限制或常值限制，连续。在原点有 $|R(x)|\leq |x|$，故也连续，并为退缩。对前 $k$ 圆中任一原环，$R$ 保留此环；再将其他保留圆压回基点，就得到原圆的一周，绕数非零，故原环在 $E$ 中不可缩。对第 $k+1$ 圆，$R$ 却把它整个映到一点，像为零同伦不能推出原环为零同伦。事实上应用 $\rho_{k+1}$ 可判定此环非零同伦。

</div>

<div data-mb-solution="ch41-ex03-answer" data-mb-for="ch41-ex03">

在第 $n$ 时间段重新参数化为 $s\in[0,1]$，用 $c_n((-1)^n n!\,s)$。因圈数是整数，每段始末都返回 $o$，相邻区间在共同端点处连续接合。接近时间一时，所属时间段的指标 $n$ 越来越大。给 $\varepsilon>0$，选 $N$ 使所有 $n\geq N$ 有 $2/n<\varepsilon$，则时间进入第 $N$ 段后整个像始终距 $o$ 小于 $\varepsilon$，不依赖绕行次数的增长速度，故在末端连续。复合 $\rho_j$ 后，所有其他段恒为 $o$，第 $j$ 段的实角提升的增量为 $(-1)^j j!$，其他时间段均常值，故绕数为该整数。

</div>

<div data-mb-solution="ch41-ex04-answer" data-mb-for="ch41-ex04">

记第一、二圆的正向一周为 $u,v$。交换子闭环 $uvu^{-1}v^{-1}$ 在第一圆的绕数是 $1-1=0$，第二圆同样为零，其他圆压缩为常路径也为零。但是退缩到前两圆所成的楔和后，仍然得到两个自由生成元构成的词 $uvu^{-1}v^{-1}$。有限两圆楔和的基本群为秩二自由群，所写词约化后仍有四个字母，非空，故代表非平凡元素。如果原环可缩，其退缩像也必可缩，矛盾。所以该元素在 $w$ 的核中却不等于单位元；这证明的是基本群绕数映射的非单射。

</div>

<div data-mb-solution="ch41-ex05-answer" data-mb-for="ch41-ex05">

任意含 $o$ 的相对开集 $U$ 都包含某个足够小的 $E\cap B_\varepsilon(o)$。取 $n$ 使 $2/n<\varepsilon$，则完整 $C_n$ 落在 $U$ 内。其一周环仍不能在 $E$ 内缩掉，因为 $\rho_n$ 把它保留为一个度数一的圆环。若存在单连通的普通覆盖空间，取 $o$ 的一个均匀覆盖邻域并在其中选上述小环。将它沿覆盖片同胚逆映射提升，得到覆盖空间的闭环；单连通性使之零同伦，覆盖投影又将此零同伦投影至原空间。于是原小环为零同伦，与退缩所得非零同伦矛盾，故普通万有覆盖不存在。

</div>

## 第四十二章

<div data-mb-solution="ch42-ex01-answer" data-mb-for="ch42-ex01">

取含 $f(o)$ 的真开圆弧 $I$。由 $f$ 连续，有 $E$ 中 $o$ 的开邻域被送入 $I$，其中包含半径 $\varepsilon$ 的相对开球。因 $C_n$ 上所有点到 $o$ 的距离至多 $2/n$，充分大的 $n$ 使整个圆都在该球中，于是 $f(C_n)\subset I$ 对所有这些 $n$ 同时成立。真开圆弧可缩，故每个圆到该弧的映射与圆弧到圆周的包含映射复合总是零同伦，其圆周度数也必为零。

</div>

<div data-mb-solution="ch42-ex02-answer" data-mb-for="ch42-ex02">

在第一圆定义 $f(c_1(t))=e^{2\pi\mathrm i(2t)}$，在第二圆定义 $f(c_2(t))=e^{-2\pi\mathrm i(3t)}$，其他圆恒为一。因为整数指数保持参数一周期，定义在每个圆上良好，且所有规定在公共点都取一。在第一、二圆上，函数在 $o$ 连续，故可选两个适当的环境开球半径确保在这两个圆的该邻域内函数值足够接近一；取其最小值即可同时控制前两圆上的函数值。其余圆的函数值恒为一，所以公共点连续。非原点连续性由单圆局部弧得到。第一、二圆的度数分别为二、负三，其余均为零。

</div>

<div data-mb-solution="ch42-ex03-answer" data-mb-for="ch42-ex03">

由 (42.4) 计算得
$$
\operatorname{wind}(f\circ\gamma)=2\cdot 1^2-3\cdot2^2=-10 .
$$
所有 $n\geq3$ 处的 $d_n(f)$ 均为零，因此它们在有限支撑的配对和中没有贡献。也可直接验证，练习 42.2 的函数就是分别经两个圆退缩所得圆周值映射的乘积；沿闭道路作复合后，两项分别有绕数二和负十二，乘积绕数为和。无需对无限多个绕行次数作级数求和。

</div>

<div data-mb-solution="ch42-ex04-answer" data-mb-for="ch42-ex04">

令 $h=f/g$。它的每圆度数均零，所以由定理 42.1 给连续实角提升 $\theta$。给定一个 $\theta_0$ 满足 $e^{2\pi\mathrm i\theta_0}=h(o)=f(o)/g(o)$，使提升在 $o$ 处取 $\theta_0$。同伦
$$
H(x,s)=g(x)e^{2\pi\mathrm i(1-s)\theta(x)}
$$
在 $s=0$ 时为 $f$、$s=1$ 时为 $g$。公共点的值沿圆周按 $g(o)e^{2\pi\mathrm i(1-s)\theta_0}$ 变化，从 $f(o)$ 连续变化到 $g(o)$；若初值实角加上整数，该路径可能增加整圈，但仍有相同起终点。普通同伦不要求固定基点值，因此这一变化不影响同伦存在性。

</div>

<div data-mb-solution="ch42-ex05-answer" data-mb-for="ch42-ex05">

绕数映射是从基本群到 Abel 群 $\prod_n\mathbb Z$ 的群同态，因此通过基本群的 Abel 化得到一个仍满的同态。由道路连通空间的一阶 Hurewicz 结论，该 Abel 化等于奇异 $H_1(E;\mathbb Z)$。因整数无限序列的基数为连续统，这给出 $H_1$ 基数至少连续统；它又是基数为连续统的基本群的商，故基数恰为连续统。然而只得到这个满射并未证明其核为零，也未确定核的群结构；不能据此断言同调群与直积同构。而，(42.3) 已完整分类圆周值函数的同伦群：有限支撑的整数直和为可数无限群，与不可数的无限直积本身不同。

</div>

## 第四十三章

<div data-mb-solution="ch43-ex01-answer" data-mb-for="ch43-ex01">

取充分大的正整数 $n$。当 $y=0$ 时可取 $x_n=(2\pi n)^{-1}$，当 $y=1/2$ 时可取 $x_n=(\pi/6+2\pi n)^{-1}$，当 $y=-1$ 时可取 $x_n=(3\pi/2+2\pi n)^{-1}$。相应正弦值分别恒为零、二分之一、负一。三种第一坐标均为正，最终小于等于一且趋零，所以 $(x_n,y)$ 分别是图像点并趋于 $(0,y)$。

</div>

<div data-mb-solution="ch43-ex02-answer" data-mb-for="ch43-ex02">

记第一坐标为 $a(t)$，固定第一坐标为正的一个时刻 $T$，在闭区间 $[0,T]$ 的非空闭零集取最大元素 $t_0$，且 $t_0<T$。从该时刻之后到达到指定正坐标的时刻，$a$ 始终为正。不要求第一坐标单调，对任意足够近的时刻 $t_0+\delta$ 都仍有 $a(t_0+\delta)>0$。在零和这一正值之间，取充分小的 $u=(\pi/2+2\pi m)^{-1}$ 和 $v=(3\pi/2+2\pi l)^{-1}$。介值定理保证 $a$ 在 $[t_0,t_0+\delta]$ 中分别取到。相应第二坐标分别为 $1,-1$，因点仍在图像。取 $\delta\to0$ 得到两列时刻趋向 $t_0$，两列的第二坐标分别恒为这两个不同值，与连续性矛盾。证明确只利用介值性质，无须第一坐标的单调性。

</div>

<div data-mb-solution="ch43-ex03-answer" data-mb-for="ch43-ex03">

$G$ 与 $(0,1]$ 同胚，所以连通；由闭包连通性，$S=\overline G$ 仍连通，恰有一个连通分支。定理 43.1 已证明在 $S$ 中没有道路连接 $G$ 和 $V$，而两者自身均道路连通，所以恰有两个道路分支。整数零阶奇异同调由点的自由 Abel 群对奇异一链的边界取商得到；每条道路的边界为其终点与起点的形式差，同一道路分支内任两点因该关系相等；而任何一链的边界在每个道路分支内系数和为零，不产生跨分支的识别。因此零阶同调由两个道路分支自由生成。因此 $H_0(S;\mathbb Z)\cong\mathbb Z^2$。闭包连通的论证仅否定全空间可分为两个不交的非空开部分，不保证不同点之间存在道路，因而不强制道路分支的计数为一。

</div>

<div data-mb-solution="ch43-ex04-answer" data-mb-for="ch43-ex04">

例如取 $U=S\cap\{x<1/2,\ |y|<1/2\}$，这是 $(0,0)$ 的相对开邻域。如果有含 $(0,0)$ 的连通邻域 $W\subseteq U$，由 $G$ 的稠密性，$W$ 含一个第一坐标 $b>0$ 的图像点。因此 $W$ 的第一坐标投影必须包含 $[0,b]$。现在取足够大的 $n$，使 $x_*=(\pi/2+2\pi n)^{-1}<b$，其对应图像高度为一，不属于 $U$，而 $x_*>0$ 的位置不存在其他第一坐标相同的空间点。这与投影必含 $x_*$ 矛盾。

对 $(0,1)$ 可改用 $y>1/2$ 的高度带（例如同时取 $y<3/2$ 使其明确是开区间），在 $(0,b)$ 内选正弦高度为负一的第一坐标，得到同样的投影矛盾。

</div>

<div data-mb-solution="ch43-ex05-answer" data-mb-for="ch43-ex05">

取 $p_n=((2\pi n)^{-1},0)$，第二坐标恒为零，故 $p_n\in G$ 且 $p_n\to(0,0)\in V$。但是定理 43.1 证明任何图像点都不能沿 $S$ 内的道路到达任何竖段点，因此该序列的各项均与极限不在同一条道路分支。$G$ 同胚于一个通常拓扑下的实区间，处处局部道路连通；其闭包 $S$ 在新增的每个竖段点均不局部连通，更不局部道路连通。这说明取闭包可保留连通性却失去局部道路连通性，也可以失去道路连通性本身。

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
第一段当 $y>0$ 时始终沿同一竖齿向下；若点在底边则不动。第二段沿底边收缩至原点。两段都连续，且在 $t=1/2$ 都等于 $(x,0)$，故按闭子集上的粘合引理，分段定义的映射连续。$t=0$ 得恒等映射，$t=1$ 得常值原点，从而是从恒等映射到常值映射的同伦。

</div>

<div data-mb-solution="ch44-ex02-answer" data-mb-for="ch44-ex02">

对 $(0,1/2)$，取相对开矩形限制 $x<\varepsilon$、$1/4<y<3/4$。它与底边不相交，第一坐标只取 $D$ 中的值，所以其中任一连通子集的第一投影必为单点。若一个连通子集还是 $(0,1/2)$ 的邻域，必须包含指标充分大的 $(1/n,1/2)$，其第一坐标投影至少包含零与一个正数 $1/n$，不可能为单点零，矛盾。对 $(0,0)$，取限制 $x<\varepsilon$、$y<\varepsilon$ 的相对开矩形，其中各点可在同一竖齿沿高度连续降为零，再沿底边的水平线段连接到原点，这两段路径均位于所给矩形内。这些矩形随 $\varepsilon$ 缩小构成邻域基，且都道路连通。区别在于前一邻域与底边不交，而后一邻域可利用底边连接不同竖齿。

</div>

<div data-mb-solution="ch44-ex03-answer" data-mb-for="ch44-ex03">

$C_+\subseteq C$，后者在平面中闭。每个被删去的 $(0,y)$（$y>0$）是 $C_+$ 中 $(1/n,y)$ 的极限，故闭包恰为 $C$。由于该集合不包含这些极限点，不是平面中的闭集；若该集合紧，则在 Hausdorff 的平面中为闭集，矛盾。收缩同伦的第一步不改变正高度点的第一坐标，故仍属于 $C_+$；第二步都在底边，所以它仍可缩。正高度点只在孤立的某条竖齿上，有小线段邻域；底边点的小矩形邻域仍道路连通。因此 $C_+$ 局部道路连通。闭包 $C$ 紧，保留可缩与道路连通，但在新增的正高度极限竖齿上失去局部连通和局部道路连通。

</div>

<div data-mb-solution="ch44-ex04-answer" data-mb-for="ch44-ex04">

设 $q:Y\to Z$ 是商映射，$Y$ 局部道路连通。取 $Z$ 的开集 $U$ 与其中任一道路分支 $B$。$q^{-1}(U)$ 在 $Y$ 中开；其任一道路分支 $A$ 也是开集，因为每个点都有落在 $q^{-1}(U)$ 中的道路连通开邻域，由分支极大性，该邻域包含于 $A$ 内。若该 $A$ 与 $q^{-1}(B)$ 相交，则它的连续像道路连通并包含于 $U$ 中，与 $B$ 相交，由道路分支的极大性，其像包含于 $B$。因此 $q^{-1}(B)$ 是与该原像相交的各开道路分支的并，故开。由商拓扑的定义，$B$ 必开。此结论对任意开集的各道路分支成立，故 $Z$ 局部道路连通。

</div>

<div data-mb-solution="ch44-ex05-answer" data-mb-for="ch44-ex05">

若有连续满射 $f:[0,1]\to C$，由于源空间紧而目标 Hausdorff，任闭集为紧集、其连续像在 Hausdorff 目标中闭，故它是闭的连续满映射，因而是商映射。源空间 $[0,1]$ 局部连通，定理 44.2 蕴含目标 $C$ 也局部连通。但定理 44.1 已证明在 $(0,1/2)$ 等处不局部连通，所以满射不存在。可缩性要求的是一个定义在 $C\times[0,1]$ 上、将空间中每点连续变形到同一点的同伦，而不要求存在从区间到该空间的连续满射。二者定义不同，因此不存在区间满射与 $C$ 可缩并不矛盾。

</div>

## 第四十五章

<div data-mb-solution="ch45-ex01-answer" data-mb-for="ch45-ex01">

**解 45.1。** 对固定坐标 $n$，$2^{-m}e_m$ 的第 $n$ 坐标从 $m>n$ 起为零，故逐坐标趋于零，在积拓扑中收敛。然而取
$$
U=\prod_{n\geq1}(-2^{-n-1},2^{-n-1}),
$$
每个 $2^{-m}e_m$ 的第 $m$ 坐标等于 $2^{-m}>2^{-m-1}$，故任一序列项均不属于 $U$，盒拓扑收敛不成立。对另一点列 $2^{-m}e_2$，只有第二坐标可能非零且趋于零；其余坐标一直为零。因此对任意盒邻域，第二坐标最终进入指定的开区间，其他坐标均与极限相同。两种拓扑下均收敛到零。

</div>

<div data-mb-solution="ch45-ex02-answer" data-mb-for="ch45-ex02">

**解 45.2。** 取开盒
$$
W=\prod_{n\geq1}(-1/(2n),1/(2n)).
$$
对任意 $m\geq1$，向量 $(3/(4m))e_m$ 的所有坐标绝对值都小于 $1/m$，故属于 $B_m$，但其第 $m$ 坐标严格大于 $1/(2m)$，不在 $W$。因此这些 $B_m$ 可作为一致距离拓扑的零点邻域基：当 $1/m<1$ 时，它包含该半径的一致开球，且所含向量的坐标绝对值上确界至多 $1/m$，因此可细化任意一致开球。但它们不是盒拓扑的零点局部基。命题 45.1 进一步证明任何可数局部基都不存在，而非仅这一具体选择失败。

</div>

<div data-mb-solution="ch45-ex03-answer" data-mb-for="ch45-ex03">

**解 45.3。** 在实数盒空间中，集合 $\{0,1\}^{\mathbb N}$ 的补集内任一点都有一坐标不是零或一。只限制该坐标到 $\mathbb R\setminus\{0,1\}$，所得开盒与原集合不交，故该集合闭。对 $x$ 在原集合中，在各坐标选 $(x_n-1/3,x_n+1/3)$，该盒与原集合的交为单点 $x$。故子空间离散，同时包含无限多个不同的 $e_n$。

在 $[0,1]$ 的盒积中，取各坐标开区间与 $[0,1]$ 的交，由相同方法得到相对盒积中的闭性和离散性。若此盒积紧，则此闭离散子集也紧。但所有单点组成的开覆盖无有限子覆盖，矛盾。

</div>

<div data-mb-solution="ch45-ex04-answer" data-mb-for="ch45-ex04">

**解 45.4。** 对固定 $n$，当 $m\geq n$ 时，$x_n^{(m)}=2^{-n}=x_n$，因此积拓扑下收敛。若盒拓扑下收敛到某点 $y$，通过每个连续坐标投影得 $y_n=x_n$，从而 $y=x$。然而每个序列项 $x^{(m)}$ 都在全部 $n>m$ 的无穷多个坐标与 $x$ 不同，与定理 45.1 的固定有限坐标条件矛盾。因此它不在盒拓扑中收敛到任何点。亦可直接指定盒半宽 $\varepsilon_n=2^{-n-1}$；每项都在至少第 $m+1$ 坐标超出其对应的盒宽度。

</div>

<div data-mb-solution="ch45-ex05-answer" data-mb-for="ch45-ex05">

**解 45.5。** 令 $I=(0,\infty)^{\mathbb N}$，定义 $\varepsilon\preceq\delta$ 当且仅当对每个 $n$ 有 $\delta_n\leq\varepsilon_n$，即该偏序使较大的指标对应较窄的开盒。该关系自反、传递、反对称，且指标集非空。任意两个指标有共同上界，其第 $n$ 坐标取两者第 $n$ 坐标的较小值，仍为正数。因此这是有向偏序集。

以 $z^{(\varepsilon)}_n=\varepsilon_n/2$ 定义网。每个坐标均非零，所以每项支集都是 $\mathbb N$。给定零点开盒 $B(0;\eta)$，取起始指标 $\eta$；当 $\eta\preceq\varepsilon$ 时，
$$
0<z_n^{(\varepsilon)}=\varepsilon_n/2
\leq\eta_n/2<\eta_n,\qquad n\geq1.
$$
故该网最终属于该开盒。由于中心开盒构成局部基，该网收敛到零。该有向集不能替换为自然数的递增指标而保持所述构造的收敛性；定理 45.2 已经说明从 $A$ 内出发的点列不可能趋于零。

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

## 第一百一十七章

<div data-mb-solution="ch117-ex01-answer" data-mb-for="ch117-ex01">

**117.1** 设 $\mathcal B=(B_n)$ 为一个可数开集基。对于一族两两不交的非空开集 $\mathcal U$，每个 $U\in\mathcal U$ 都包含某个非空基成员，这是因为任选一个点，再按基的定义取得包含该点且包含于 $U$ 的基成员。给 $U$ 赋予满足 $\varnothing\ne B_n\subseteq U$ 的最小编号 $n$。如果两个不同的开集有相同编号，则该非空基成员同时包含于两者，从而它们相交，与假设矛盾。因此该赋值是到自然数的单射，故开集族至多可数，空间满足可数链条件。

</div>

<div data-mb-solution="ch117-ex02-answer" data-mb-for="ch117-ex02">

**117.2** 设 $(V_\alpha)$ 是 $D$ 中两两不交的非空相对开集族。按子空间拓扑定义可取原空间开集 $U_\alpha$ 使 $V_\alpha=D\cap U_\alpha$。由于每个 $V_\alpha$ 非空，$U_\alpha$ 非空。如果不同 $\alpha,\beta$ 对应的原开集有非空交，则其交也是非空开集。因 $D$ 稠密，这个交必碰到 $D$，即 $V_\alpha\cap V_\beta=D\cap U_\alpha\cap U_\beta\ne\varnothing$，矛盾。因此原开集族两两不交且各不同，由 $X$ 的可数链条件得至多可数，所以相对开集族也至多可数。稠密性正用于从原开集的非空交推出相对开集非空交。

</div>

<div data-mb-solution="ch117-ex03-answer" data-mb-for="ch117-ex03">

**117.3** 对任意 $\alpha\ne\beta$，$a_\alpha$ 与 $a_\beta$ 不同且两者不属于 $R$，所以
$$
F_\alpha\cap F_\beta
=(R\cup\{a_\alpha\})\cap(R\cup\{a_\beta\})=R.
$$
这恰是 Delta 系统定义。其中每个独有部分 $F_\alpha\setminus R=\{a_\alpha\}$，不同部分两两不交。当这些集合被当作开柱集的限制支集时，两个柱集只需在 $R$ 上满足共同坐标条件；在两个不同的独有坐标上可分别取符合各自限制的值。只要共同根限制相容且各单独限制非空，就能拼成同时满足两者要求的坐标组。

</div>

<div data-mb-solution="ch117-ex04-answer" data-mb-for="ch117-ex04">

**117.4** 两支集的交为 $\{2\}$。若它们均要求第二坐标取一，则此坐标条件相容；第一、第四坐标只受前柱集限制，第三、第六只受后柱集限制，所以可分别取其要求的零或一（若允许两者任取之一即可）。第五坐标不受任何限制，任取零即可得到一组同时满足两柱集的点，因此交非空。若第二坐标要求相反，则任何同时属于两柱集的点在第二坐标必须既为零又为一，不可能。故交为空。这清楚表明有限共同根是两个柱集发生冲突的唯一可能位置。

</div>

<div data-mb-solution="ch117-ex05-answer" data-mb-for="ch117-ex05">

**117.5** 实数空间可分，例如有理数集合是可数稠密集。任意有限组实数因子的积仍可分，因为有限个有理数集合的积至多可数，并且每个非空开矩形都含某组有理数坐标。因此所有有限实数子积均满足可数链条件。定理117.3 直接给任意指标集合的全积 $\mathbb R^I$ 满足可数链条件。证明只在有限支集上选坐标，并借助 Delta 系统处理原不可数柱集族，不需要枚举全部 $I$，所以 $I$ 的基数可以远超连续统。

</div>

## 第一百一十八章

<div data-mb-solution="ch118-ex01-answer" data-mb-for="ch118-ex01">

**118.1** 前两位时 $s_1$ 和 $s_4$ 的前缀都为 $00$，故长度二或更短不可能分辨全部四者。取长度三，它们的前缀依次为
$$
000,\quad100,\quad010,\quad001,
$$
四个字符串两两不同，所以三是满足要求的最短长度。也可以按命题118.1 的证明观察不同位：$s_1$ 与 $s_4$ 必须看第三位才能区分，而对其余任意一对序列，前三位已能找到不同的坐标。

</div>

<div data-mb-solution="ch118-ex02-answer" data-mb-for="ch118-ex02">

**118.2** 四个指定前缀两两不同，所以函数可在它们的取值上独立指定。可把未指定位置统一取零，得到按字典序列出的表
$$
\begin{array}{c|cccccccc}
u&000&001&010&011&100&101&110&111\\ \hline
g(u)&2&4&1&0&4&0&0&0
\end{array}
$$
对于四个指标，代入公式 (118.1) 分别读出编号二、四、一、四的稠密点。即使第二和第四个指标恰要求相同编号，也没有问题；函数定义只要求同一前缀不能被指定不同值，而这里四个前缀互异。其他前缀的值不会影响给出的四个坐标限制。

</div>

<div data-mb-solution="ch118-ex03-answer" data-mb-for="ch118-ex03">

**118.3** 对每个 $i\in I$，将它在 $D$ 的 $m$ 个点上的坐标值按某个固定顺序排成 $m$ 位二进制字符串。若两个不同指标所得字符串相同，则 $D$ 上这两个坐标总相等，从而没有任何 $D$ 中的点能同时满足两个坐标取零和一的开柱集要求。该柱集非空，与稠密性矛盾。故所有指标得到不同字符串，而长度为 $m$ 的二进制字符串恰有 $2^m$ 个，得到 $|I|\le2^m$。因此当指标集合无限，或者当给定有限指标数超过这个界时，该大小的有限点集不可能稠密。

</div>

<div data-mb-solution="ch118-ex04-answer" data-mb-for="ch118-ex04">

**118.4** 无限二进制序列全体具有基数 $\mathfrak c$，其幂集基数为 $2^{\mathfrak c}$。Cantor 定理给 $2^{\mathfrak c}>\mathfrak c$，因此 $|I|>\mathfrak c$。由定理118.3，$2^I$ 不可分。另一方面每个二点离散因子都是可分的，推论117.4 给任意多个这样的因子的全积都满足可数链条件，所以这里仍然 ccc。它们不矛盾：可分空间必满足可数链条件，但该蕴含不是等价，这个空间正提供了反向失败的具体例子。

</div>

<div data-mb-solution="ch118-ex05-answer" data-mb-for="ch118-ex05">

**118.5** 取 $D=\{x\in2^{\mathbb N}:\{i:x_i=1\}\text{ 有限}\}$。每个这样的点由有限支集唯一确定，而自然数的全部有限子集为可数个有限笛卡尔幂的像之并，故至多可数。对任意非空基本开柱集，仅在有限集合 $F$ 上有要求；在要求一的地方置一，其余全部置零，即得到满足柱集条件的有限支集点。因此 $D$ 在积拓扑中稠密。在盒拓扑中每个单点开，例如恒取一的序列之单点为非空开集，而该序列不属于 $D$，故其开单点避开 $D$。所以 $D$ 在盒拓扑中不稠密。

</div>

## 第一百一十九章

<div data-mb-solution="ch119-ex01-answer" data-mb-for="ch119-ex01">

**119.1** 上集在包含某点时还需包含该点以上的一切点。故三元素链的上集恰为
$$
\varnothing,\quad\{2\},\quad\{1,2\},\quad\{0,1,2\}.
$$
各点的最小开邻域分别是 $U_0=\{0,1,2\}$、$U_1=\{1,2\}$、$U_2=\{2\}$。闭包可直接由特化预序求得：$x\in\overline{\{1\}}$ 当且仅当 $x\le1$，所以闭包恰为 $\{0,1\}$。它是一个下集，其补集 $\{2\}$ 在所列拓扑中开。

</div>

<div data-mb-solution="ch119-ex02-answer" data-mb-for="ch119-ex02">

**119.2** 拓扑中唯一含任一给定点的开集为全空间，所以任何含 $a$ 的开集都含 $b$，任何含 $b$ 的开集也含 $a$。因此 $a\preceq b$、$b\preceq a$，再加上自反比较，特化预序包含全部四个有序点对。由于 $a\ne b$，而两个方向均可比较，它不满足反对称性，故不是偏序。按照 $T_0$ 的定义，不同两点应至少可用一个开集区分，但这里没有这样的开集，所以该空间不满足 $T_0$。

</div>

<div data-mb-solution="ch119-ex03-answer" data-mb-for="ch119-ex03">

**119.3** 四个映射分别是常值零、常值一、恒等、交换。前两个常值映射对目标开集的原像总为全空间或空集，故连续；恒等映射原像就是原开集，也连续。交换映射将唯一非平凡开集 $\{1\}$ 拉回 $\{0\}$，而后者不为开集，所以不连续。保序性上，两个常值映射和恒等满足 $f(0)\le f(1)$，交换映射给 $f(0)=1>0=f(1)$，不满足该条件。因此连续映射集合正与保序映射集合一致。

</div>

<div data-mb-solution="ch119-ex04-answer" data-mb-for="ch119-ex04">

**119.4** 将三元素链的全部开集分别与 $\{0,2\}$ 求交，所得不同交为 $\varnothing,\{2\},\{0,2\}$，就是该子空间的全部开集。任意含 $0$ 的开集均含 $2$，故 $0\preceq2$；但 $\{2\}$ 为含 $2$ 不含 $0$ 的开集，所以 $2\not\preceq0$。再加入两点自反比较，得到的正是原链偏序限制在 $\{0,2\}$ 上的两元素链。由此直接核验了子空间的特化预序不因删除中间点而丢失两端比较关系。

</div>

<div data-mb-solution="ch119-ex05-answer" data-mb-for="ch119-ex05">

**119.5** 恒零点属于所有自身开邻域。如果 $y$ 不是恒零点，则至少某个坐标 $i$ 为一。要求第 $i$ 坐标为零的基本开柱集含恒零点但不含 $y$，故 $y$ 不能属于所有开邻域的交。因此交恰为恒零点单点。若该单点开，则会包含一个含恒零点的基本开柱集。该柱集仅限制有限多个坐标，尚有某个未限制坐标可改为一，仍在该柱集中却不是恒零点，矛盾。因此单点不开，整个空间不是 Alexandroff 空间。

</div>

## 第一百二十章

<div data-mb-solution="ch120-ex01-answer" data-mb-for="ch120-ex01">

**120.1** 可比较图有边 $a-c$ 和 $b-c$，但无 $a-b$ 直接边。边链 $a,c,b$ 从 $a$ 经 $c$ 到 $b$。前一段可取从 $a$ 到 $c$ 的函数：参数起点为 $a$，其余时刻为 $c$；由 $a<c$ 与第120.1节，该路径连续。后一段从 $c$ 到 $b$ 可将从 $b$ 到 $c$ 的类似路径反向参数化。将两段分别重新参数化到 $[0,1/2]$、$[1/2,1]$，在公共端点 $1/2$ 两者均为 $c$，因此由闭集拼接引理得到连续路径。这说明两点虽不可比较，却道路连通。

</div>

<div data-mb-solution="ch120-ex02-answer" data-mb-for="ch120-ex02">

**120.2** 可比较图只有两个独立边 $a-b$、$c-d$，无跨组边。所以两个图分支为 $C_1=\{a,b\}$ 和 $C_2=\{c,d\}$。由定理120.1，它们也恰为拓扑连通分支及道路连通分支。直接看，任何属于 $C_1$ 的点的上下方可比较点也都在 $C_1$ 中，故 $C_1$ 同时为上集和下集。同理 $C_2$ 也同时为上集和下集。在上集拓扑中，上集为开集，下集的补集为上集，所以下集为闭集。于是两个分支都开且闭。

</div>

<div data-mb-solution="ch120-ex03-answer" data-mb-for="ch120-ex03">

**120.3** 中间点 $1$ 的严格下方集合只有 $\{0\}$，其最大元素为零，所以 $1$ 是下拍点。定义 $r(0)=0,r(1)=0,r(2)=2$，输出集合为 $\{0,2\}$，且在该集合上保持恒等。源链的两个相邻比较 $0<1$ 与 $1<2$ 在映射后分别成为 $0\le0$、$0<2$，且 $0<2$ 也保持，因此 $r$ 保序，连续。若 $j:\{0,2\}\hookrightarrow P$ 为包含，$jr(0)=0,jr(1)=0,jr(2)=2$，逐点均不大于相应原点，所以 $jr\le\operatorname{id}_P$。两者在 $0,2$ 上相同，由命题120.2 得固定这两点的同伦。

</div>

<div data-mb-solution="ch120-ex04-answer" data-mb-for="ch120-ex04">

**120.4** 对 $a$，严格下方集合为 $\{0\}$、严格上方集合为 $\{1\}$，分别拥有最大元和最小元，因此 $a$ 同时为上下拍点。对 $b$ 同理。先删除 $a$，所得偏序是链 $0<b<1$，其中 $b$ 的严格下方集合拥有最大元素零，故可再次删去 $b$。余下链是 $0<1$，此时 $1$ 是下拍点，严格下方最大元素为零，所以可删去 $1$，最终留下单点 $\{0\}$。每一步都由定理120.3 提供强变形退缩，因此原菱形空间与单点同伦等价，即可缩。

</div>

<div data-mb-solution="ch120-ex05-answer" data-mb-for="ch120-ex05">

**120.5** 最大点满足 $p\le t$ 对每个 $p$ 成立。取 $f(p)=p$、$g(p)=t$，两者保序且 $f\le g$。定义 $H(p,0)=p$，$H(p,s)=t$ 对 $0<s\le1$ 成立。任意非空开上集 $U$ 必含最大点 $t$，所以其原像为
$$
H^{-1}(U)=(U\times[0,1])\cup(P\times(0,1]).
$$
它在积拓扑中开；若 $U=\varnothing$，原像也为空。故 $H$ 连续，端点为恒等映射及常值 $t$ 的映射，构成所需同伦。这里用到的是上集性质和给定最大元素，并未涉及点数，因此该证明适用于任意非空偏序空间。

</div>

## 第一百二十一章

<div data-mb-solution="ch121-ex01-answer" data-mb-for="ch121-ex01">

**121.1** 非空零维单纯形为三个顶点 $\{a\},\{b\},\{c\}$；一维单纯形为 $\{a,c\}$、$\{b,c\}$。由于 $a,b$ 不可比较，$\{a,b\}$ 不是边，包含全部三个点的集合也不构成链，所以没有二阶以上的非空单纯形。几何实现由两条在顶点 $c$ 相交的线段组成，因而道路连通。偏序中 $c$ 为最大元素；每个点的支持链加入 $c$ 仍成链，故可以把所有几何点沿线段连续收缩到顶点 $c$，由命题121.1 知该空间可缩。

</div>

<div data-mb-solution="ch121-ex02-answer" data-mb-for="ch121-ex02">

**121.2** 三元素链的所有非空子集都是链，所以零维单纯形有 $\binom31=3$ 个，一维单纯形有 $\binom32=3$ 个，二维单纯形有 $\binom33=1$ 个，没有更高维单纯形。按照 (121.1)，任意非负重心坐标 $(t_0,t_1,t_2)$ 且总和为一的点的支持集合都构成链，因此整个二维标准单纯形都属于几何实现。特别地，坐标均为 $1/3$ 的重心也属于它，而该点不在三角形边界上。因此几何实现是完整三角形（含内部与边界），并非仅三条边。

</div>

<div data-mb-solution="ch121-ex03-answer" data-mb-for="ch121-ex03">

**121.3** 保序映射将源顶点零与一送到目标顶点零，将源顶点二送到目标顶点一。由 (121.2)，在目标顶点零处的坐标为原坐标零、一之和，即 $1/4+1/4=1/2$；在目标顶点一处的坐标为原坐标二，即 $1/2$。所以
$$
|f|(1/4,1/4,1/2)=(1/2,1/2).
$$
这里两个源顶点在目标中重合，仿射延拓将它们对相同目标单位向量的系数求和，因此不是抛弃其中一个重心坐标，而是进行合并。

</div>

<div data-mb-solution="ch121-ex04-answer" data-mb-for="ch121-ex04">

**121.4** 将边的两端记为 $u,v$，面偏序的非空元素为 $\{u\},\{v\},\{u,v\}$，严格比较只有 $\{u\}<\{u,v\}$、$\{v\}<\{u,v\}$。二者单点面不可比较，故序复形有三个顶点及两条边，无二维单纯形。将三个顶点分别映到 $u,v$ 和该边中点，即原各面的重心。第一条新边从 $u$ 连到中点，第二条从 $v$ 连到中点，两边并起来恰是原线段，并且交为中点，所以这一序复形的实现就是原边的一次重心细分。

</div>

<div data-mb-solution="ch121-ex05-answer" data-mb-for="ch121-ex05">

**121.5** 中间点 $1$ 的严格下方最大元素为零，故退缩 $r$ 将其映到 $0$，其他两点保持。对源三角形的坐标 $(a,b,c)$，几何映射将前两个坐标合并，给出剩余边上的坐标 $(a+b,c)$；重新嵌回原三角形成为 $(a+b,0,c)$。因此插值同伦为
$$
H((a,b,c),t)=(a+tb,(1-t)b,c).
$$
各系数非负且和为一，所以始终在三角形内；在 $b=0$ 时所有时刻坐标不变，即固定顶点零与二所成的边。两端分别是恒等映射和该边上的退缩，满足强变形条件。

</div>

## 第一百二十二章

<div data-mb-solution="ch122-ex01-answer" data-mb-for="ch122-ex01">

**122.1** 按零、一、二排列，累积矩阵与逆矩阵为
$$
Z=\begin{pmatrix}1&1&1\\0&1&1\\0&0&1\end{pmatrix},
\qquad Z^{-1}=\begin{pmatrix}1&-1&0\\0&1&-1\\0&0&1\end{pmatrix}.
$$
相乘可直接核对乘积为单位矩阵：非对角位置的相邻值因 $1-1=0$ 消去，而最右上位置同样由 $0-1+1=0$ 消去。因此 $\mu(0,1)=-1,\mu(1,2)=-1,\mu(0,2)=0$。对于后三点远端区间，严格链有一步链与两步链各一条，其交替数 $-1+1=0$ 也与矩阵答案一致。

</div>

<div data-mb-solution="ch122-ex02-answer" data-mb-for="ch122-ex02">

**122.2** 由递推式先得 $\mu(0,0)=1$，且 $\mu(0,a)=\mu(0,b)=-1$，因为从零到两个中间点的开区间均空。再计算
$$
\mu(0,1)=-\bigl(\mu(0,0)+\mu(0,a)+\mu(0,b)\bigr)
=-(1-1-1)=1.
$$
开区间 $(0,1)$ 由两个不可比较的元素 $a,b$ 组成，序复形仅有两个零维顶点，无任何边。于是 Euler 特征为二，约化 Euler 特征为 $2-1=1$，与 Möbius 函数的递推结果吻合。

</div>

<div data-mb-solution="ch122-ex03-answer" data-mb-for="ch122-ex03">

**122.3** 菱形中的零到中间点及中间点到一的 Möbius 系数均为 $-1$；对角系数全为一，零到一的系数为上一题所求一。因此反演得到
$$
f(0)=2,\quad f(a)=5-2=3,\quad f(b)=7-2=5,
\quad f(1)=16-5-7+2=6.
$$
重新累积：零下方只有自身，得二；$a$ 下方的值和为 $2+3=5$；$b$ 下方的值和为 $2+5=7$；一以下包含全体四点，和为 $2+3+5+6=16$。四个结果均与给定 $g$ 一致，反演确实恢复了原函数。

</div>

<div data-mb-solution="ch122-ex04-answer" data-mb-for="ch122-ex04">

**122.4** 由幂集偏序的乘积公式，$\mu(\varnothing,A)=(-1)^3=-1$。开区间由 $A$ 的所有非空真子集构成，包括三个单元素子集、三个二元素子集，共六个顶点。严格比较只可能是某个单元素集合包含于某个二元素集合；每个二元素子集含两个单元素子集，所以共有 $3\cdot2=6$ 条边。不存在三个不同非空真子集的严格嵌套链，故无二维单纯形。因此 $\chi=6-6=0$，约化 Euler 特征为 $-1$，与上述乘积公式结果一致。

</div>

<div data-mb-solution="ch122-ex05-answer" data-mb-for="ch122-ex05">

**122.5** 开区间含 $m\ge1$ 个点且全序，所以每个非空子集都成链，序复形是一个包含全部面的 $(m-1)$ 维单纯形。其 $j$ 维面数为 $\binom m{j+1}$，$0\le j\le m-1$。由二项式定理，
$$
\chi=\sum_{j=0}^{m-1}(-1)^j\binom m{j+1}
=1-(1-1)^m=1.
$$
故约化 Euler 特征为零，依定理122.3 得 $\mu(x,y)=0$。这是由完整区间的几何组合计数导出的结论，不需要逐级解递推；若开区间为空，此二项式求和则没有非空面项，约化值为负一，属于不同情形。

</div>

## 第一百二十三章

<div data-mb-solution="ch123-ex01-answer" data-mb-for="ch123-ex01">

**123.1** 空集保持由定义成立；若 $A$ 非空，则 $A\subseteq X=k(A)$，空集情形也显然，所以有扩张性。若输入为空，两次运算始终为空；若输入非空，第一次给 $X$，由于 $X$ 非空，第二次仍为 $X$，故幂等。对两个集合，若两者都为空，则并保持等式双方均为空；若至少一个非空，则并非空，左边为 $X$，右边至少有一个 $X$ 因而也为 $X$。所以四公理均成立。固定点只可能是空集和 $X$，故相应闭集只有这两个，取补所得开集相同，即平凡拓扑。

</div>

<div data-mb-solution="ch123-ex02-answer" data-mb-for="ch123-ex02">

**123.2** 取 $A=\{a\}$，它非空且不等于 $X$，由定义 $k(A)=\varnothing$，所以 $A\not\subseteq k(A)$，违反扩张性。再取 $A=\{a\},B=\{b\}$，则 $k(A\cup B)=X$，但 $k(A)\cup k(B)=\varnothing$，还违反有限并保持。拓扑闭包必须包含被闭包集合本身，且两个闭包之并等于并的闭包；其中任何一条失败都足以说明给定子集运算不能成为某一拓扑的闭包。因此这个运算虽空集保持并幂等，仍然不合格。

</div>

<div data-mb-solution="ch123-ex03-answer" data-mb-for="ch123-ex03">

**123.3** 开集为 $\varnothing,\{1\},X$，闭集为 $\varnothing,\{0\},X$。于是对按次序列出的四个子集 $\varnothing,\{0\},\{1\},X$，其闭包依次为 $\varnothing,\{0\},X,X$；内部依次为 $\varnothing,\varnothing,\{1\},X$。例如 $\{0\}$ 的内部为空，因为唯一含零的开集是 $X$，并不包含于单点集；另一方面其补集 $\{1\}$ 的闭包为 $X$，再取补为 $\varnothing$，两种算法相同。对 $\{1\}$，其补集 $\{0\}$ 闭，取闭包仍为 $\{0\}$，再取补得 $\{1\}$，也吻合内部计算。空集和全空间两种边界情形同样满足对偶关系。

</div>

<div data-mb-solution="ch123-ex04-answer" data-mb-for="ch123-ex04">

**123.4** 离散拓扑中每个集合闭，所以闭包运算 $k_d(A)=A$，所有集合都是固定点。平凡拓扑的闭集只有空集与全空间，所以 $k_t(\varnothing)=\varnothing$，非空集合均取闭包 $X$；固定点也恰为这两个集合。对任意集合 $A$ 显然 $k_d(A)\subseteq k_t(A)$，故命题123.3 给平凡拓扑包含于离散拓扑，即平凡拓扑较粗（当 $X$ 只有一点时两者相等）。这，与通过开集数量直接比较所得结果一致。

</div>

<div data-mb-solution="ch123-ex05-answer" data-mb-for="ch123-ex05">

**123.5** 实数通常拓扑为 $T_1$，所以每个单点 $A_n=\{1/n\}$ 都闭，因而
$$
\bigcup_{n\ge1}k(A_n)=\{1,1/2,1/3,\ldots\}.
$$
由于数列 $1/n$ 趋于零，该集合的闭包还包含零；并且除零外，不存在其他额外聚点：对任意非零数，可在远离零的小区间中将可能的 $1/n$ 限制为有限个，再排除不等于该点的那些项。因此 $k(\bigcup_n A_n)=\{0,1,1/2,\ldots\}$，严格大于前一集合。闭包没有保持这次可数并，故由命题123.4 实数通常拓扑不是 Alexandroff 拓扑。

</div>

## 第一百二十四章

<div data-mb-solution="ch124-ex01-answer" data-mb-for="ch124-ex01">

**124.1** 运算词可分组为 $(kiki)ki$。由命题124.1，$kiki=ki$，故
$$
kikiki=(kiki)ki=(ki)ki=kiki.
$$
再应用同一个恒等式得 $ki$，这是七个标准形式之一。两次约化都使用对所有拓扑空间及所有子集成立的运算恒等式，不依赖某个具体集合，也不要求该集合有空内部或已闭等特殊条件。因此这是运算本身的等式，而非仅在任意一个例子上巧合相等。

</div>

<div data-mb-solution="ch124-ex02-answer" data-mb-for="ch124-ex02">

**124.2** $A$ 本身开，闭包为 $[0,1]$，其内部仍为 $(0,1)$。因而在七种标准词中只有两种结果 $A$ 和 $kA$：分别在这两个集合间取内部与闭包时，内部给 $A$、闭包给 $kA$。定理124.2的约化形式再取补集，得到完整集合族
$$
(0,1),\quad[0,1],\quad
(-\infty,0]\cup[1,\infty),\quad
(-\infty,0)\cup(1,\infty).
$$
原两个集合不同且有界，后两个不同且无界，所以恰四个；由于任何运算结果必归于七种形式或其补集，故没有第五个。

</div>

<div data-mb-solution="ch124-ex03-answer" data-mb-for="ch124-ex03">

**124.3** 有理数在实数中稠密但内部为空，所以 $kA=\mathbb R$、$iA=\varnothing$。由此 $kiA=\varnothing$、$ikA=\mathbb R$、$kikA=\mathbb R$、$ikiA=\varnothing$。连同原集合，七种标准形式的不同结果仅有 $\mathbb Q,\mathbb R,\varnothing$ 三个。它们的补集分别是 $\mathbb R\setminus\mathbb Q,\varnothing,\mathbb R$。因为有理数与无理数都非空且不是全实数，所以这两个集合与空集、全空间均不同，彼此也不同。因此所有闭包与补集操作的结果恰为这四个集合。

</div>

<div data-mb-solution="ch124-ex04-answer" data-mb-for="ch124-ex04">

**124.4** 正则开条件 $ikU=U$ 已说明 $U$ 开，所以 $iU=U$。因此 $kiU=kU$，又 $kikU=k(ikU)=kU$，$ikiU=i(k(iU))=ikU=U$。连同原来的 $1,k,i,ik$，七种标准形式在该输入上的取值只可能是 $U$ 与 $kU$。取补后多出来的可能值为 $cU$ 与 $c(kU)$，所以全集至多四个：
$$
U,\quad kU,\quad X\setminus U,\quad X\setminus kU.
$$
若其中有重合，例如 $U$ 同时闭，那么上界还会再减小。

</div>

<div data-mb-solution="ch124-ex05-answer" data-mb-for="ch124-ex05">

**124.5** 按给出的点顺序记归属向量，每个点若在集合中取一，否则为零。注意 $9/2$ 是 $(4,5)$ 中的有理数，而 $\sqrt{21}$ 是区间内的无理数。逐项代入例中的七行公式，得到
$$
\begin{array}{c|cccccc}
&0&1&3&4&9/2&\sqrt{21}\\ \hline
A&0&0&1&0&1&0\\
kA&1&1&1&1&1&1\\
iA&0&0&0&0&0&0\\
kiA&1&1&0&0&0&0\\
ikA&0&1&0&0&1&1\\
kikA&1&1&0&1&1&1\\
ikiA&0&1&0&0&0&0
\end{array}
$$
七行两两不同，说明仅这六个测试点就足以分辨原七个集合。但第三行全零并不表示 $iA$ 为空，只表示本题所选测试点均不在其内。再利用原七个集合有界、补集无界，可区分它们与相应补集的全部十四种结果。

</div>

## 第一百二十五章

<div data-mb-solution="ch125-ex01-answer" data-mb-for="ch125-ex01">

**125.1** 离散二点空间的全部开集为 $\varnothing,\{0\},\{1\},Y$。沿 $f$ 的原像依次为 $\varnothing,\{a,b\},\{c\},X$，它们本身对任意并和有限交封闭，所以正是初始拓扑。对应对角映射只有一个坐标，就是 $f$；不同点 $a,b$ 的坐标均为零，因此 $f$ 不单射，也就不是拓扑嵌入。但它仍然连续且对其像开放，这里像为全体 $Y$；初始拓扑保留了所有由函数 $f$ 观测到的开集信息，却无法用该函数分辨 $a,b$ 两点。

</div>

<div data-mb-solution="ch125-ex02-answer" data-mb-for="ch125-ex02">

**125.2** 沿 $g$ 取单点开集的原像得到 $\{a\}$ 与 $\{b,c\}$，沿 $f$ 取原像得到 $\{a,b\}$、$\{c\}$。两个子基成员 $\{a,b\}$、$\{b,c\}$ 的交为 $\{b\}$，所以三个单点均开，初始拓扑必为离散拓扑。对角映射 $e=(f,g)$ 的像为
$$
\{(0,1),(0,0),(1,0)\},
$$
分别来自 $a,b,c$。三个坐标组均不同，故映射单射，而且目标二点离散积为离散拓扑，其像也离散。因此 $e$ 与其像同胚，吻合命题125.2。

</div>

<div data-mb-solution="ch125-ex03-answer" data-mb-for="ch125-ex03">

**125.3** 在平凡二点空间中，唯一开集是空集与全空间，所以 $g^{-1}(U)$ 开当且仅当目标集合 $U$ 同时含有 $a,b$ 或同时不含二者。点 $c$ 不在像中，因此它是否包含于 $U$ 不影响任何原像条件。由此终拓扑为
$$
\{\varnothing,\{c\},\{a,b\},Y\}.
$$
单点 $\{c\}$ 及其补集 $\{a,b\}$ 都开，故 $c$ 是开闭孤立点。但 $a,b$ 从来同时出现于任何开集，所以二者无法被这个空间的开集区分，整体空间不是 $T_0$。

</div>

<div data-mb-solution="ch125-ex04-answer" data-mb-for="ch125-ex04">

**125.4** 若目标集合只含 $a$ 或只含 $b$，它沿 $g_1$ 的原像分别为 $\{0\}$ 或 $\{1\}$，在平凡拓扑下皆不开。空集与全目标的两个原像均开，因此终拓扑只能是 $\{\varnothing,Y\}$；第二片的原像总是开，不能解除第一片的条件。对不交并 $X_1\sqcup X_2$ 的映射 $q$，每个原像开当且仅当它逐片开放，而这正是前述终拓扑条件。又两片的像共同覆盖 $Y$（第一片已经覆盖），所以 $q$ 是满射并满足商判据，确为商映射。

</div>

<div data-mb-solution="ch125-ex05-answer" data-mb-for="ch125-ex05">

**125.5** 离散源空间中每个子集都开，所以通常实线的任何开集的原像都开，恒等映射连续。它是集合上的双射，当然也分离点。但是单点 $\{0\}$ 在离散源中开，在目标通常实线中不开；由于映射为集合恒等，其像也是该单点。故映射不是对其像开放，不能是拓扑嵌入。该函数作为唯一函数所诱导的初始拓扑其实正是通常实线拓扑，因为所有开集原像就是通常开集本身。离散源比其严格更细，因此不满足命题125.2 的初始拓扑假设；该例说明这一条件不可省略。

</div>

## 第一百二十六章

<div data-mb-solution="ch126-ex01-answer" data-mb-for="ch126-ex01">

**126.1** 按 $\{1\},S$ 的顺序排列坐标，零属于第二个基成员但不属于第一个，故求值为 $(0,1)$；一属于两个基成员，故求值为 $(1,1)$。像中第二坐标恒为一，所以限制在第二坐标的非平凡开柱集碰到整个像。第一坐标要求为一的开柱集恰与像相交于 $\{(1,1)\}$。因此相对拓扑恰由空集、这一单点和整个像组成，与原两点 Sierpiński 空间的拓扑对应，直接确认其求值映射是嵌入。

</div>

<div data-mb-solution="ch126-ex02-answer" data-mb-for="ch126-ex02">

**126.2** 按所给三基成员依次记录归属，得到
$$
e(a)=(0,0,1),\qquad e(b)=(0,1,1),\qquad e(c)=(1,1,1).
$$
三个向量不同，因此分离点。原空间的开集 $\{b,c\}$ 对应第二坐标取一的基本开柱集，它与像之交为 $\{(0,1,1),(1,1,1)\}$，恰是 $e(\{b,c\})$。同理第一坐标取一恰对应 $\{c\}$，第三坐标取一对应全空间。基成员都由这些柱集恢复，故这个具体例子同时验证了分离点与源拓扑的恢复。

</div>

<div data-mb-solution="ch126-ex03-answer" data-mb-for="ch126-ex03">

**126.3** 对原全部开集，$a,b$ 的归属完全相同：两者均不属于 $\{c\}$，又均属于 $X$。点 $c$ 可由单点开集与它们区分。因此商集合恰有两个元素 $\alpha=\{a,b\}$、$\gamma=\{c\}$，并且 $q(a)=q(b)=\alpha,q(c)=\gamma$。由商拓扑定义，$\{\gamma\}$ 的原像 $\{c\}$ 开，而 $\{\alpha\}$ 的原像 $\{a,b\}$ 不开；空集与全空间的原像当然开。因此商拓扑为 $\{\varnothing,\{\gamma\},\{\alpha,\gamma\}\}$，即 Sierpiński 空间，满足 $T_0$。

</div>

<div data-mb-solution="ch126-ex04-answer" data-mb-for="ch126-ex04">

**126.4** 若连续映射 $f$ 的像含两个不同点 $f(x),f(y)$，由于目标为 $T_0$，有开集含其中一个而不含另一个。它的原像便是源中的非空真开集，与平凡拓扑只有全空间和空集开矛盾。故映射必常值。另一种解释是源中任意两点拥有完全相同的开集归属，所以 Kolmogorov 商只有一个点。定理126.3 表明任何到 $T_0$ 空间的连续映射都唯一通过这个单点商分解，而从单点出发的映射复合商映射必为常值。

</div>

<div data-mb-solution="ch126-ex05-answer" data-mb-for="ch126-ex05">

**126.5** 离散二点空间 Hausdorff，任意积也是 Hausdorff：两个不同积点可以在某个不同坐标上用不交开集区分；任意子空间又继承 Hausdorff 性。但 Sierpiński 空间中零的唯一开邻域是全空间，不能与一点的任何开邻域分开，故其不是 Hausdorff，不能嵌入离散二点积。另一方面 Sierpiński 空间满足 $T_0$，确实可嵌入一个同类 $S$ 的积，例如只取一个因子时恒等映射就是嵌入。因此两种立方体目标不同，所能表示的空间类型也不同，并没有与定理126.1 矛盾。

</div>

## 第一百二十七章

<div data-mb-solution="ch127-ex01-answer" data-mb-for="ch127-ex01">

**127.1** 两点 Sierpiński 空间的开集为 $\varnothing,\{1\},\{0,1\}$，所以任意含零的开集都含一，即 $0\preceq1$。但 $\{1\}$ 开且不含零，所以 $1\not\preceq0$。连同自反比较，可比较图的两个顶点由一条边相连。任何具有闭等价类的关系都会包含这对可比较点，因为闭类若含一点一，就必须含其闭包中的零。因此最细闭类等价关系也必须把两个点识别，商只有一个点，满足 $T_1$。这也与有限 Alexandroff 空间的图分支判据一致。

</div>

<div data-mb-solution="ch127-ex02-answer" data-mb-for="ch127-ex02">

**127.2** 可比较图只有边 $a-b$、$c-d$，故两个图分支为 $C_1=\{a,b\}$、$C_2=\{c,d\}$。每个分支都是上集和下集，既开又闭；所以图分支等价关系属于闭类关系族，且任意闭类关系都必须至少识别每一组中的对应两点。由命题127.3，最细关系恰是这两个分支。商集合有两个点 $\alpha=C_1$、$\beta=C_2$；由于两个原像类都开，两个商单点都开。因此商拓扑是两点离散拓扑，且它具有到任意 $T_1$ 空间的唯一连续因子分解性质。

</div>

<div data-mb-solution="ch127-ex03-answer" data-mb-for="ch127-ex03">

**127.3** $T_1$ 性等价于每个单点闭。因而相等关系的全部等价类 $\{x\}$ 都闭，它属于 $\mathcal E_1$。任意等价关系又必须包含相等关系，所以在所有闭类等价关系中，相等关系本身最细；所有这些关系的交仍恰为相等关系。因此自然商映射为一一对应，其商拓扑与原拓扑一致。Hausdorff 空间必为 $T_1$，故同样适用：在已为 Hausdorff 的空间上施加 $T_1$ 反射不会合并任何原有点，也不会改变开集信息。

</div>

<div data-mb-solution="ch127-ex04-answer" data-mb-for="ch127-ex04">

**127.4** 每个自然数显然在 $\overline{\mathbb N}$ 内，而每个含 $p$ 的开邻域都包含一个非空尾部，故也碰到 $\mathbb N$，所以 $p\in\overline{\mathbb N}$。于是 $\overline{\mathbb N}=X$。另一方面 $X\setminus\{p\}=\mathbb N=U_0$ 是开集，所以 $\{p\}$ 闭，闭包为自身。若仅将两个比较图分支 $\mathbb N$ 与 $\{p\}$ 各自压成一点，则对应前一分支的商单点原像不闭。因此该商未满足 $T_1$ 性，必须继续识别两类，最终得到单点空间。

</div>

<div data-mb-solution="ch127-ex05-answer" data-mb-for="ch127-ex05">

**127.5** 由定理127.2，$X_1$ 满足 $T_1$，所以也满足 $T_0$；而 $q_1$ 是从 $X$ 出发的连续映射。对这个目标直接使用定理126.3，存在唯一连续映射 $p:X_0\to X_1$ 使 $q_1=pq_0$。任给 $y\in X_1$，因 $q_1$ 满射可取 $x\in X$ 使 $q_1(x)=y$，于是 $p(q_0(x))=y$，故 $p$ 满射。这说明 $T_1$ 反射可以在先完成 $T_0$ 商之后继续进行点识别，不能从 $T_1$ 的更强分离条件反推出两个反射总保持相同数量的点。

</div>

## 第一百二十八章

<div data-mb-solution="ch128-ex01-answer" data-mb-for="ch128-ex01">

**128.1** 余有限拓扑中的任一单点都闭，因为它的补集为余有限开集。因此 $T_1$ 反射是原空间本身。另一方面任何两个非空开集的补集都有限，它们的有限并不可能覆盖整个无限集合，因此两非空开集必有交。由命题128.2，Hausdorff 反射必为单点空间。前者有无限多个点，后者只有一个点，二者甚至不存在集合双射，当然不可能同胚。这说明 $T_1$ 性并不能保证经 Hausdorff 反射后保持原有各点。

</div>

<div data-mb-solution="ch128-ex02-answer" data-mb-for="ch128-ex02">

**128.2** 由命题127.3，$T_1$ 商在 Alexandroff 情形恰为可比较图分支集合，并且配离散拓扑。离散空间当然 Hausdorff，因此产生这一商的关系 $E_1$ 属于 $\mathcal E_H$，由定义 $E_H\subseteq E_1$。另一方面任意 Hausdorff 商为 $T_1$，所以 $E_1\subseteq E_H$。两边包含推出关系相同，其商集合和商拓扑都相同，因此两反射同胚。一般空间不一定 Alexandroff，此时 $T_1$ 商可能尚不 Hausdorff；习题128.1的无限余有限拓扑即给两个反射不同的例子。

</div>

<div data-mb-solution="ch128-ex03-answer" data-mb-for="ch128-ex03">

**128.3** 两端点合并，而其他点除自身外不与任何点等价，因此
$$
E=\Delta_{[0,1]}\cup\{(0,1),(1,0)\}.
$$
通常实区间 Hausdorff，所以其对角线为闭集；两个额外点各为闭单点，有限并仍闭，故整个 $E$ 在积空间中闭。由于 $[0,1]$ 是紧 Hausdorff 空间，应用定理128.4，所得商空间紧且 Hausdorff。此处只需关系的闭性就能判断商的分离性质，而不必先明确构造一个与该商同胚的圆周模型。

</div>

<div data-mb-solution="ch128-ex04-answer" data-mb-for="ch128-ex04">

**128.4** 等价类有 $\{0\}$ 及 $(0,1]$。前者闭，后者不闭，因为正数序列 $1/n$ 趋于零且零未被合并到其中。由命题127.1，商空间不是 $T_1$，所以不可能 Hausdorff。整个关系为
$$
E=\{(0,0)\}\cup((0,1]\times(0,1]).
$$
取 $((1/n),1)$，这些点对全部属于 $E$，但它们在 $[0,1]^2$ 中趋于 $(0,1)$，该点对不属于 $E$。所以 $E$ 也不闭，由定理128.4 同样得商不是 Hausdorff。两个判据分别体现单个等价类闭性和整个关系闭性的失败。

</div>

<div data-mb-solution="ch128-ex05-answer" data-mb-for="ch128-ex05">

**128.5** 关系可写为 $E=\Delta_X\cup(F\times F)$。由于 $X$ Hausdorff，对角线闭；又 $F$ 闭，故 $F\times F$ 闭，所以 $E$ 为闭集。由定理128.4，商紧 Hausdorff。设 $q:X\to X/E$ 为商映射，开子空间 $U=X\setminus F$ 由单点等价类组成，所以限制 $q|_U$ 单射并与其像双射、连续。若 $V\subseteq U$ 在相对拓扑下开，由于 $U$ 在 $X$ 中开，$V$ 在 $X$ 中亦开；同时它是饱和集，因为其所有点都是单点等价类。于是 $q^{-1}(q(V))=V$ 开，商定义给 $q(V)$ 开，特别在 $q(U)$ 中相对开。因此限制映射是连续开双射，即拓扑嵌入。

</div>

## 第一百二十九章

<div data-mb-solution="ch129-ex01-answer" data-mb-for="ch129-ex01">

**129.1** 每个区间 $[-n,n]$ 在实线通常拓扑下闭且有界，所以紧。其下一层内部为 $(-n-1,n+1)$，显然包含 $[-n,n]$，且所有区间的并覆盖全体实数，所以满足紧穷竭定义。任取实线中的紧子集 $C$，由紧致性知其有界，例如存在 $M\ge0$ 使 $|x|\le M$ 对所有 $x\in C$ 成立。选整数 $n\ge\max(1,M)$ 即得到 $C\subseteq[-n,n]$。这也直接验证了定理129.3 关于任意紧集被某层包含的结论。

</div>

<div data-mb-solution="ch129-ex02-answer" data-mb-for="ch129-ex02">

**129.2** 可取闭区间 $K=[-2,3]$，它闭且有界，故紧。在通常实线中其内部为 $(-2,3)$，于是各包含关系为
$$
[-1,1]\subseteq(-2,3)\subseteq[-2,3]\subseteq(-3,4).
$$
这些包含分别给 $C\subseteq\operatorname{int}K$、内部包含于本身、$K$ 完全落在给定的开集 $U$ 中。特别地不能只取 $K=C$ 来完成命题，因为这会使 $C$ 的端点不属于 $\operatorname{int}K$，而这里明确为 $C$ 保留了两边的开邻域余量。

</div>

<div data-mb-solution="ch129-ex03-answer" data-mb-for="ch129-ex03">

**129.3** 对 $\mathbb N=\{0,1,\ldots\}$，令 $K_n=\{0,1,\ldots,n\}$，$n\ge1$。有限离散集合紧且开，所以 $K_n\subseteq\operatorname{int} K_{n+1}=K_{n+1}$，各层并为整个自然数集合。离散空间的紧集恰为有限集，故无穷远任一开邻域在一点紧化中形如补去一个有限子集 $C$。由于 $C$ 有限，可取 $n$ 使 $C\subseteq K_n$，于是 $\mathbb N^+\setminus K_n\subseteq\mathbb N^+\setminus C$。因此这一列余有限邻域是所需可数开邻域基。

</div>

<div data-mb-solution="ch129-ex04-answer" data-mb-for="ch129-ex04">

**129.4** 整数集合的补集是全部 $(k,k+1)$（$k\in\mathbb Z$）的并，故 $\mathbb Z$ 在实线中闭。将 $K_n=[-n,n]$ 限制到 $F$，得到
$$
C_n=\mathbb Z\cap[-n,n]=\{-n,-n+1,\ldots,n\}.
$$
每个集合有限所以紧，也可看作紧区间的闭子集。任意整数都落在某个 $C_n$ 中，故它们的并为 $\mathbb Z$，得到 $\sigma$ 紧性。事实上 $\mathbb Z$ 是离散子空间，所列每个 $C_n$ 在其中还开，因此这列集合自身也满足紧穷竭的内部条件。

</div>

<div data-mb-solution="ch129-ex05-answer" data-mb-for="ch129-ex05">

**129.5** 在 $D^+$ 中，任何含无穷远点的开集都可写为补去一个有限集，因为 $D$ 中紧集只有有限集。若存在可数邻域基 $(V_n)$，写 $V_n=D^+\setminus C_n$，其中 $C_n$ 有限。其可数并至多可数，由 $D$ 不可数可选一点 $x\in D\setminus\bigcup_n C_n$。于是所有 $V_n$ 都包含 $x$，但 $D^+\setminus\{x\}$ 是一个无穷远开邻域，不包含 $x$，所以没有任何 $V_n$ 包含于其中，矛盾。因此无穷远点无可数邻域基，与 $D$ 不能被可数个有限紧集覆盖、定理129.4 的等价结论吻合。

</div>

## 第一百三十章

<div data-mb-solution="ch130-ex01-answer" data-mb-for="ch130-ex01">

**130.1** 可取
$$
u(x)=
\begin{cases}
1,&|x|\le1,\\
2-|x|,&1<|x|<2,\\
0,&|x|\ge2.
\end{cases}
$$
各分段在边界 $|x|=1,2$ 处的极限与相邻取值相同，故连续。所有函数值均在 $[0,1]$，且在指定紧集 $[-1,1]$ 上为一。非零集合为 $(-2,2)$，支集按定义为其闭包 $[-2,2]$，这是闭有界区间，因而紧，并严格包含于给出的开集 $(-3,3)$。故该具体函数满足要求的三个条件。

</div>

<div data-mb-solution="ch130-ex02-answer" data-mb-for="ch130-ex02">

**130.2** 对 $\varepsilon>1$，$|f(x)|\le1<\varepsilon$，相应水平集为空而紧。对 $0<\varepsilon\le1$，不等式 $1/(1+x^2)\ge\varepsilon$ 等价于 $x^2\le\varepsilon^{-1}-1$，所以水平集为
$$
[-\sqrt{\varepsilon^{-1}-1},\sqrt{\varepsilon^{-1}-1}].
$$
这是紧区间，包含 $\varepsilon=1$ 时的单点情形。故每个正阈值水平集均紧，$f\in C_0(\mathbb R)$。但 $f$ 在每个实数处严格为正，其非零集合为全实线，闭包也是全实线而不紧，所以它不属于 $C_c(\mathbb R)$。

</div>

<div data-mb-solution="ch130-ex03-answer" data-mb-for="ch130-ex03">

**130.3** 离散空间中的所有函数连续，且其紧集恰为有限集。函数 $f$ 在无穷远处消失，等价于对每个 $\varepsilon>0$，自然数指标中满足 $|f(n)|\ge\varepsilon$ 的只有有限多个。这恰是数值序列 $f(n)\to0$ 的定义：有限例外可被一个足够大的自然数编号覆盖；反向若数列趋零，超过某个编号后绝对值均小于阈值，故例外有限。在离散空间非零集合本身闭，因此 $\operatorname{supp}f=\{n:f(n)\ne0\}$，它紧当且仅当该集合有限。所以紧支函数恰是只有有限项非零的数列。

</div>

<div data-mb-solution="ch130-ex04-answer" data-mb-for="ch130-ex04">

**130.4** 令 $r=|x|$。若 $0\le r\le1$，则每个 $u_n(x)=1$，所以 $F=0$。若 $r>1$，写 $r=m+s$，其中 $m=\lfloor r\rfloor\ge1$、$0\le s<1$。当 $1\le n\le m-1$ 时 $n+1-r\le0$，故 $u_n=0$；当 $n=m$ 时 $u_m=1-s$；当 $n\ge m+1$ 时 $u_n=1$。因而
$$
F(x)=(m-1)+s=r-1,
$$
两情形合并为 $F(x)=\max(0,|x|-1)$。它连续且非负，对任意 $a\ge0$ 的子水平集恰为 $[-(a+1),a+1]$，紧，故是真函数。注意题给截断支集可触及 $K_{n+1}$ 的端点，并未满足定理130.4证明中较强的内部包含要求；这里直接计算仍验证真性。

</div>

<div data-mb-solution="ch130-ex05-answer" data-mb-for="ch130-ex05">

**130.5** 若存在非负真函数 $F$，则所有 $\{x:F(x)\le n\}$（$n\ge1$）均紧。在离散空间紧集只能有限，因此这些子水平集均有限。但每点的函数值是有限实数，所以它们的可数并必须等于全体 $D$，这与 $D$ 不可数矛盾。另一方面给定任意有限子集 $C\subseteq D$，定义 $u(x)=1$ 若 $x\in C$，否则取零。因 $D$ 离散而连续，非零集合恰为 $C$，又 $C$ 有限且闭，故支集就是 $C$ 并且紧。于是局部紧支截断仍然存在，只是不能靠一列紧集形成全空间的真函数。

</div>

## 第一百三十一章

<div data-mb-solution="ch131-ex01-answer" data-mb-for="ch131-ex01">

**131.1** 当 $n=3$ 时，闭层从 $K_3=[-3,3]$ 中去掉 $K_2$ 的内部 $(-2,2)$，故
$$
L_3=[-3,-2]\cup[2,3].
$$
开带用 $K_4$ 的内部 $(-4,4)$ 去掉 $K_1=[-1,1]$，所以
$$
W_3=(-4,-1)\cup(1,4).
$$
闭层为两个闭有界区间的有限并，因而紧；开带为两个开区间的并，因而开。分别检查负半轴和正半轴，两个闭区间都包含于对应开区间中，所以 $L_3\subseteq W_3$。这样就能用开带内的开覆盖对紧闭层取有限子覆盖。

</div>

<div data-mb-solution="ch131-ex02-answer" data-mb-for="ch131-ex02">

**131.2** 对任意实数 $x$，可选有界邻域 $(x-1,x+1)$；若某个 $V_n$ 与它相交，则中心 $n$ 必位于有界区间 $(x-7/4,x+7/4)$ 内，所以整数下标只有有限多个，证明局部有限。闭包为 $[n-3/4,n+3/4]$。不同的 $\overline{V_n},\overline{V_m}$ 相交当且仅当 $|m-n|\le3/2$，在不同整数中即 $|m-n|=1$。因此闭包相交图是以全体整数为顶点、相邻整数相连的双向无穷链。任意两个整数通过有限个相邻步可达，所以它只有一个图分支。事实上这些 $V_n$ 也共同覆盖实线。

</div>

<div data-mb-solution="ch131-ex03-answer" data-mb-for="ch131-ex03">

**131.3** 固定顶点 $v$，记 $B_k$ 为通过至多 $k$ 条边可以从它到达的顶点集合。$B_0=\{v\}$ 有限。若 $B_k$ 有限，则 $B_{k+1}$ 包含于 $B_k$ 与所有 $w\in B_k$ 的邻点集合之并。每个邻点集合有限，且 $B_k$ 有限，所以这些集合的并有限，从而 $B_{k+1}$ 有限。由归纳，对每个自然数 $k$ 均成立。图连通分支按定义恰为存在有限边链可到达的顶点集合，也即 $\bigcup_{k\ge0}B_k$，故是可数个有限集之并而至多可数。即使图的全体顶点不可数，单个分支仍至多可数。

</div>

<div data-mb-solution="ch131-ex04-answer" data-mb-for="ch131-ex04">

**131.4** 不交并的每一片均为开闭子空间，并同胚于通常实线，故局部紧 Hausdorff；因此每点可在所属开片内取得紧邻域，整个不交并局部紧 Hausdorff。每份实线均 $\sigma$ 紧，由定理131.3 的反向结论，整空间仿紧。若 $K$ 是该不交并中的任意紧子集，用所有片作为开覆盖，按紧致性只需有限片就能覆盖 $K$。因此任意可数列紧集的并至多碰到可数多片。因为 $I$ 不可数，全空间包含不可数多非空片，所以不可能是这些紧集的可数并，故不 $\sigma$ 紧。

</div>

<div data-mb-solution="ch131-ex05-answer" data-mb-for="ch131-ex05">

**131.5** 定理131.3 给一族两两不交的开闭 $\sigma$ 紧区块覆盖 $X$。去掉所有空区块后，这些非空区块构成一族两两不交的非空开集。由于 $X$ 满足可数链条件，它们至多可数。每一区块又是可数个紧子集的并，而区块作为子空间包含到 $X$ 的映射连续，其中紧集也是 $X$ 中紧集。将可数区块各自的可数紧覆盖取并，仍是可数族紧集，并且覆盖全部 $X$。因此全空间 $\sigma$ 紧。这说明可数链条件在此恰限制了开闭区块的数目。

</div>

## 第一百三十二章

<div data-mb-solution="ch132-ex01-answer" data-mb-for="ch132-ex01">

**132.1** 可取
$$
f(x)=\max(0,1-|x|).
$$
绝对值、最大值运算连续，所以 $f$ 连续且非负。在 $|x|<1$ 时严格为正；在 $|x|\ge1$ 时为零，故余零集恰为 $(-1,1)$。若 $\varepsilon>1$，阈值水平集为空；当 $0<\varepsilon\le1$ 时，
$$
\{f\ge\varepsilon\}=[-(1-\varepsilon),1-\varepsilon].
$$
这是闭有界区间，故紧（$\varepsilon=1$ 时退化为一个单点）。因此函数属于 $C_0(\mathbb R)$。事实上它甚至具有紧支集 $[-1,1]$，但本题只要求无穷远消失。

</div>

<div data-mb-solution="ch132-ex02-answer" data-mb-for="ch132-ex02">

**132.2** 指数函数 $e^{-|x|}$ 连续且对每个实数严格为正。若 $\varepsilon>1$，水平集为空；对 $0<\varepsilon\le1$，不等式 $e^{-|x|}\ge\varepsilon$ 等价于 $|x|\le-\log\varepsilon$，因此水平集为闭有界区间 $[\log\varepsilon,-\log\varepsilon]$，紧，得 $f\in C_0(\mathbb R)$。倒数为 $G(x)=e^{|x|}$。对 $0\le a<1$，其子水平集为空；对 $a\ge1$，子水平集为
$$
\{G\le a\}=[-\log a,\log a],
$$
仍为紧集。因此 $G$ 是非负连续真函数，与严格正无穷远消失函数的倒数判据一致。

</div>

<div data-mb-solution="ch132-ex03-answer" data-mb-for="ch132-ex03">

**132.3** 非负性意味着 $f(x)+g(x)>0$ 当且仅当至少有一个函数值严格正，故非零集合为两者非零集合之并。取闭包并利用有限并保持，得到
$$
\operatorname{supp}(f+g)=\operatorname{supp}f\cup\operatorname{supp}g.
$$
右边是有限个紧集之并，紧，所以和紧支，且余零集正为并。对积，$f(x)g(x)>0$ 当且仅当两者均正，故余零集为交，其闭包包含于两支集的交，从而是紧集中的闭子集，亦紧。因此这一题所述非负假设下，和的支集确实等于支集并；若没有此假设，例如取 $g=-f$，就可能因抵消使和的支集严格缩小。

</div>

<div data-mb-solution="ch132-ex04-answer" data-mb-for="ch132-ex04">

**132.4** 由于 $D$ 离散，其紧集只能有限。$f\in C_0(D)$ 意味着每个 $K_n=\{x:|f(x)|\ge1/n\}$ 都紧，故有限。任何非零函数值的绝对值至少为某个 $1/n$，所以非零集合恰为 $\bigcup_{n\ge1}K_n$，是可数个有限集之并，最多可数点。若存在处处严格正的 $f$，那么它的非零集合就是整个 $D$，但 $D$ 不可数，矛盾。因此没有这样的函数，正与 $D$ 非 $\sigma$ 紧及推论132.2 相符。

</div>

<div data-mb-solution="ch132-ex05-answer" data-mb-for="ch132-ex05">

**132.5** 若 $\{\infty\}=\bigcap_{n\ge1}V_n$，其中 $V_n$ 均开，则每个 $V_n$ 含无穷远，必可写作 $D^+\setminus C_n$，其中 $C_n\subseteq D$ 紧，因而有限。取补得 $D=\bigcup_{n\ge1}C_n$，右方至多可数，与不可数性矛盾。故该单点不是 $G_\delta$ 集。另一解释是其补集 $D$ 为开集，若单点为 $G_\delta$，取补后的 $D$ 就是 $F_\sigma$。由于 $D^+$ 紧 Hausdorff，命题132.4 给连续函数 $f$ 使 $\operatorname{coz}(f)=D$。但它的余零集必为 $\sigma$ 紧，而不可数离散 $D$ 并非如此，故同样矛盾。

</div>

## 第一百三十三章

<div data-mb-solution="ch133-ex01-answer" data-mb-for="ch133-ex01">

**133.1** 实线中函数到闭区间 $F=[-1,1]$ 的距离为 $\max(0,|x|-1)$。因此可取
$$
f(x)=\min(1,\max(0,|x|-1)).
$$
绝对值、最大值和最小值连续，所以 $f$ 连续且值域包含于 $[0,1]$。当且仅当 $|x|\le1$ 时函数为零，所以零集恰为 $F$。例如令开邻域 $U_n=(-1-1/n,1+1/n)$（$n\ge1$），求交得到 $[-1,1]$：区间内任意点满足每个开邻域条件，而区间外点到相应端点有正距离，取充分大的 $n$ 即被排除。

</div>

<div data-mb-solution="ch133-ex02-answer" data-mb-for="ch133-ex02">

**133.2** 对每个 $x$，有 $0\le2^{-n}f_n(x)\le2^{-n}$。因为 $\sum_n2^{-n}$ 收敛，所以原函数级数一致收敛，有限部分和连续，一致极限 $f$ 也连续。若 $x$ 属于所有 $Z(f_n)$，则各项为零，故 $f(x)=0$。反过来若存在某个 $j$ 使 $f_j(x)\ne0$，由于非负性它必严格正，所以 $f(x)\ge2^{-j}f_j(x)>0$。因此
$$
Z(f)=\bigcap_{n\ge1}Z(f_n).
$$
此处非负条件正保证了不同级数项不会相互抵消而产生额外零点。

</div>

<div data-mb-solution="ch133-ex03-answer" data-mb-for="ch133-ex03">

**133.3** 在通常实线中 $\overline A=[0,1]$，$\overline B=[1,2]$。由于 $1$ 不属于 $A$ 或 $B$，有 $A\cap\overline B=\varnothing$、$\overline A\cap B=\varnothing$，所以两集合按 (133.1) 分离。另一方面 $\overline A\cap\overline B=\{1\}$，闭包并不分离。然而题目要求的是原集合的开邻域，直接取 $U=(0,1)$、$V=(1,2)$ 即可，二者恰为开且不交，并分别包含 $A,B$。这说明分离子集的开邻域分隔与要求两闭包不交不是同一条件。

</div>

<div data-mb-solution="ch133-ex04-answer" data-mb-for="ch133-ex04">

**133.4** 按相对闭集定义，可取 $X$ 中闭集 $A$ 使 $F=A\cap Y$，例如取 $A=\overline F^{\,X}$ 便有该等式。$X$ 为完美正规，由推论133.3 得连续 $u:X\to[0,1]$，零集恰为 $A$。其限制函数 $v=u|_Y$ 连续且非负，并满足
$$
Z(v)=Z(u)\cap Y=A\cap Y=F.
$$
因此对任意相对闭集都存在这样的函数。此构造没有要求 $F$ 在整个 $X$ 中闭；使用的环境闭集是选出的 $A$，这正是遗传完美正规性的关键所在。

</div>

<div data-mb-solution="ch133-ex05-answer" data-mb-for="ch133-ex05">

**133.5** 若 $U=\mathbb R$，它本身闭，直接为 $F_\sigma$；若 $U$ 为真开子集，令 $F=\mathbb R\setminus U$，它非空且闭。取
$$
C_n=\{x:d(x,F)\ge1/n\}\qquad(n\ge1).
$$
距离函数连续，所以每个 $C_n$ 闭。若 $x\in U$，由于 $U$ 开存在以 $x$ 为中心的小开区间包含于 $U$，因此到 $F$ 的距离严格正，可以选充分大的 $n$ 使它至少为 $1/n$。反过来若 $x\in C_n$，其到补集的距离非零，所以不在 $F$ 中，必属于 $U$。故 $U=\bigcup_n C_n$，得到可数个闭集之并。空开集同样适用，所有 $C_n$ 均为空。

</div>

## 第一百三十四章

<div data-mb-solution="ch134-ex01-answer" data-mb-for="ch134-ex01">

**134.1** 闭区间的指示函数只取零和一。对 $0<a\le1$，集合 $\{\mathbf1_A<a\}=\mathbb R\setminus[0,1]$ 开；当 $a\le0$ 或 $a>1$ 时分别为空或全实线，所以总开，证明上半连续。对开区间的指示函数，若 $0\le a<1$，则 $\{\mathbf1_U>a\}=(0,1)$ 开，其他阈值为空或全实线，故下半连续。然而 $\mathbf1_A$ 的集合 $\{\mathbf1_A>1/2\}=[0,1]$ 不开，因此不是下半连续；$\mathbf1_U$ 的集合 $\{\mathbf1_U<1/2\}=\mathbb R\setminus(0,1)$ 不开，故不是上半连续。两函数均不连续。

</div>

<div data-mb-solution="ch134-ex02-answer" data-mb-for="ch134-ex02">

**134.2** 对任意实数 $a$，条件 $\max(f(x),g(x))<a$ 当且仅当 $f(x)<a$ 且 $g(x)<a$，所以
$$
\{\max(f,g)<a\}=\{f<a\}\cap\{g<a\}.
$$
若两函数上半连续，右边两个集合均开，其有限交开，故最大值上半连续。类似地，
$$
\{\min(f,g)>a\}=\{f>a\}\cap\{g>a\},
$$
在两函数下半连续时，右边仍为两个开集之交，故最小值下半连续。这些运算保留的是相应一侧的半连续性，不意味着运算后必连续。

</div>

<div data-mb-solution="ch134-ex03-answer" data-mb-for="ch134-ex03">

**134.3** 阈值为 $1/4,1/2,3/4,1$，$\delta=1/4$。因为 $f(x)=0.6$，前两个阈值不超过它，所以 $u_1(x)=u_2(x)=1$。第三个开阈值条件是 $g(x)>r_3-\delta=1/2$，成立；第四个条件为 $g(x)>3/4$，不成立，所以 $u_4(x)=0$。第三项未被强制为一，但允许取 $[0,1]$ 中的值。因此
$$
h(x)=\tfrac14(2+u_3(x))\in[1/2,3/4].
$$
引理给出的上下误差范围为 $[f(x)-1/4,g(x)+1/4]=[0.35,0.95]$，上述更精确区间包含于它，所以在这一点上两边近似不等式均成立。

</div>

<div data-mb-solution="ch134-ex04-answer" data-mb-for="ch134-ex04">

**134.4** 由相邻差界及三角不等式，对每个 $x$，
$$
|h_m(x)-h_n(x)|\le
\sum_{k=n}^{m-1}|h_{k+1}(x)-h_k(x)|
\le\sum_{k=n}^{m-1}(2^{-k}+2^{-(k+1)}).
$$
后者不超过延伸到无穷的几何级数之和
$$
\sum_{k=n}^{\infty}2^{-k}+
\sum_{k=n}^{\infty}2^{-(k+1)}
=2^{1-n}+2^{-n}=3\cdot2^{-n}.
$$
因为上界与 $x$ 无关，取上确界得到题设的一致范数估计。右端趋零，因而这是一致 Cauchy 的明确误差证书，而不只是逐点收敛。

</div>

<div data-mb-solution="ch134-ex05-answer" data-mb-for="ch134-ex05">

**134.5** 单点 $\{0\}$ 为闭集，所以其指示函数 $f$ 上半连续；$(-1,1)$ 为开集，所以其指示函数 $g$ 下半连续。由于 $\{0\}\subset(-1,1)$，有 $f\le g$。两者均在零和一之间，实线正规，故适用插入定理。可明确取
$$
h(x)=\max(0,1-|x|).
$$
它连续，在 $x=0$ 时等于一，满足两个界；在 $0<|x|<1$ 时有 $f=0,g=1$ 而 $h$ 介于零、一；在 $|x|\ge1$ 时两个界及 $h$ 都等于零。因此 $f\le h\le g$，提供一个具体的连续插入。

</div>

## 第一百三十五章

<div data-mb-solution="ch135-ex01-answer" data-mb-for="ch135-ex01">

**135.1** 函数在非零点附近恒为一，故那里连续。零处取零，而任一开邻域中都存在非零点，其值为一，因此 $f$ 在零处不是上半连续：例如 $\{f<1/2\}=\{0\}$ 不开。另一方面 $\{f>a\}$ 在 $0\le a<1$ 时为 $\mathbb R\setminus\{0\}$，在其他阈值处为空或全空间，皆开，所以它下半连续。对非零点可以取避开零的小邻域，两包络均为一；零点每个邻域同时包含值零和一，邻域上确界总为一、下确界总为零。所以 $f^+(x)=1$ 对所有 $x$ 成立，而 $f^-(x)=f(x)$。

</div>

<div data-mb-solution="ch135-ex02-answer" data-mb-for="ch135-ex02">

**135.2** 有理数与无理数都在通常实线中稠密。因此对任意点 $x$ 和任意开邻域 $U$，$U$ 中存在 $f=1$ 的有理点，也存在 $f=0$ 的无理点。故每个邻域的上确界恒为一、下确界恒为零。依 (135.1)，
$$
f^+(x)=1,\qquad f^-(x)=0\qquad(x\in\mathbb R).
$$
两者在任一点都不同，而连续性需要两包络均等于函数在该点的值。也可直接见到每个邻域都同时包含两个彼此相差一的函数值，所以无论点在有理数集合中还是无理数集合中，都不满足通常连续性的局部要求。

</div>

<div data-mb-solution="ch135-ex03-answer" data-mb-for="ch135-ex03">

**135.3** 闭集 $[0,1]$ 的指示函数上半连续，因为 $\{f<a\}$ 在 $0<a\le1$ 时为闭区间的开补集，而其余阈值给空集或全空间。由命题135.1，下图闭。它并不下半连续，因为 $\{f>1/2\}=[0,1]$ 不是开集，所以其上图不闭。具体取 $x_n=-1/n$、$t_n=0$，每个点对都满足 $t_n\ge f(x_n)=0$，故属于上图，但其极限 $(0,0)$ 不属于上图，因为 $f(0)=1>0$。这也为不闭性提供了一个直接的点列见证。

</div>

<div data-mb-solution="ch135-ex04-answer" data-mb-for="ch135-ex04">

**135.4** 对非零点函数局部等于恒等实函数，所以连续。零处函数值为二，而整个空间其他值均不超过一，所以对任何大于二的实数阈值，整个 $[0,1]$ 都在该阈值开下方集合中；对不大于二的阈值，该集合不含零且在 $(0,1]$ 上相对开。因此函数上半连续。最大值为二且在零达到，符合定理135.4。另一方面所有非零点的值 $x$ 都严格正且可任意接近零，零点自身却取二。因此下确界为零而没有任何点达到，不存在最小值。这说明上半连续只保证最大值方向。

</div>

<div data-mb-solution="ch135-ex05-answer" data-mb-for="ch135-ex05">

**135.5** 对每个 $n$，$f_n$ 连续，所以由定理135.2 的直接推论，有 $f_n^+=f_n^-=f_n$。令 $\delta_n=\|f_n-f\|_\infty$，由一致收敛 $\delta_n\to0$，且 $f$ 有界（可与某个有界 $f_n$ 作一致误差比较）。命题135.3 给
$$
\|f^+-f_n^+\|_\infty\le\delta_n,\qquad
\|f^--f_n^-\|_\infty\le\delta_n.
$$
结合 $f_n^+=f_n^-=f_n$，由三角不等式得到 $\|f^+-f\|_\infty\le2\delta_n$，下包络同样。令 $n$ 趋于无穷即两包络均等于 $f$，所以 $f$ 同时上下半连续，故连续。

</div>

## 第一百三十六章

<div data-mb-solution="ch136-ex01-answer" data-mb-for="ch136-ex01">

**136.1** 给任意实线开集 $U$。若 $U$ 同时含零和一，则每个值集均包含于 $U$，所以 $F^\Box(U)=\mathbb R$；若 $U$ 含零但不含一，则只有非零输入的值集包含于 $U$，故 $F^\Box(U)=\mathbb R\setminus\{0\}$；若不含零，则所有输入均失败，原集为空。这三个可能结果都是开集，故 $F$ 上半连续。反过来取只含一而不含零的开邻域 $U=(1/2,3/2)$，则 $F^\Diamond(U)=\{0\}$，它不开放，所以对应在零处不下半连续。

</div>

<div data-mb-solution="ch136-ex02-answer" data-mb-for="ch136-ex02">

**136.2** 对开集 $U$，若含零，则所有值集都与之相交，命中原集为全空间；若只含一而不含零，则命中原集为 $\mathbb R\setminus\{0\}$；若两点都不含则为空。故所有命中原集开，$G$ 下半连续。取 $U=(-1/2,1/2)$，包含零但不含一，只有 $G(0)$ 全部落在 $U$ 中，所以 $G^\Box(U)=\{0\}$ 不开，上半连续失败。此外每个点对 $(1/n,1)$ 属于图，而它们趋于 $(0,1)$，后者不属于 $\Gamma_G$，因为 $G(0)=\{0\}$。故图不闭，与上半连续对应的闭图必要性不矛盾。

</div>

<div data-mb-solution="ch136-ex03-answer" data-mb-for="ch136-ex03">

**136.3** 当 $x>0$，目标函数 $xy$ 对 $y$ 严格递增，唯一最大点为 $y=1$，值为 $x$。当 $x<0$，它严格递减，唯一最大点为 $y=0$，值为零。当 $x=0$，全部允许点的目标值均为零，所以
$$
v(x)=\max(x,0),\qquad
M(x)=\begin{cases}\{0\},&x<0,\\{[0,1]},&x=0,\\\{1\},&x>0.\end{cases}
$$
值函数连续。若取开集 $(1/3,2/3)$，则 $M$ 只在参数零时与该开集相交，命中原集为不开放的单点零。因此 $M$ 不下半连续，虽符合 Berge 定理给出的上半连续性。

</div>

<div data-mb-solution="ch136-ex04-answer" data-mb-for="ch136-ex04">

**136.4** 在参数空间 $[0,1]$ 中，若 $F(x_0)\subseteq U$，因 $U$ 是开集且包含紧集 $[0,x_0]$，特别地在 $x_0$ 右边存在一个小区间仍在 $U$ 中。所以对充分靠近 $x_0$ 的 $x$，$[0,x]\subset U$，即包含测试的原集开。若 $F(x_0)$ 与 $U$ 相交，选一点 $t\in[0,x_0]\cap U$。如果 $t<x_0$，所有足够靠近的 $x$ 仍满足 $x\ge t$。若 $t=x_0>0$，因为 $U$ 开可先改选略小于 $x_0$ 的非负点 $t'$ 仍属于 $U$，回到前一情形。若 $t=x_0=0$，则所有值集都含零。三者均说明命中测试原集开。因此上下半连续都成立。目标 $u=y$ 的最大值是 $x$，且唯一最大点为 $y=x$，故 $M(x)=\{x\}$。

</div>

<div data-mb-solution="ch136-ex05-answer" data-mb-for="ch136-ex05">

**136.5** 对习题136.1的 $F$，零处可选择一，所以 $v_F(0)=1$；非零处只允许零，所以 $v_F(x)=0$ 对 $x\ne0$ 成立。其最大值函数为闭单点零的指示函数，上半连续但不连续。对习题136.2中的 $G$，情形反过来：$v_G(0)=0$、$v_G(x)=1$ 对 $x\ne0$，是开集 $\mathbb R\setminus\{0\}$ 的指示函数，下半连续但不连续。两个对应的目标函数均连续，且值集均非空紧。这表明 Berge 定理中使用上下两种半连续性构造连续最大值的条件不是可以直接省略其中任一半的形式假设。

</div>

## 第一百三十七章

<div data-mb-solution="ch137-ex01-answer" data-mb-for="ch137-ex01">

**137.1** 因每个区间 $[0,|x|]$ 均包含零且全部非负，点 $v=-1$ 到它的最近距离正为一，故 $d(-1,F(x))=1$，是常值连续函数。对 $v=1$，若 $|x|\ge1$，则一属于区间，距离为零；若 $|x|<1$，则最近点为右端点 $|x|$，距离为 $1-|x|$。因此
$$
d(1,F(x))=\max(0,1-|x|).
$$
绝对值、减去和取最大值均连续，所以第二个距离函数也连续，包含边界 $x=\pm1$ 两处。

</div>

<div data-mb-solution="ch137-ex02-answer" data-mb-for="ch137-ex02">

**137.2** 点 $v_1=-1/10$ 到闭区间 $[0,1]$ 的最近点为零，距离 $1/10$；点 $v_2=11/10$ 的最近点为一，距离亦 $1/10$。加权平均为
$$
\tfrac13(-1/10)+\tfrac23(11/10)
=\tfrac{-1+22}{30}=\tfrac7{10}.
$$
它属于 $[0,1]$，所以其到凸集的距离为零，比两个原候选距离都小。这说明凸组合误差界可以只是上界，不必等号成立；对本题可用最近点零和一的凸组合估算误差，也能得到一个不超过 $1/10$ 的界。

</div>

<div data-mb-solution="ch137-ex03-answer" data-mb-for="ch137-ex03">

**137.3** 因为 $w_1,w_2,w_3\in C$ 且 $C$ 凸，权重非负并且总和一，所以 $w=\sum_{i=1}^3\lambda_i w_i$ 属于 $C$。于是距离定义及三角不等式给
$$
d\!\left(\sum_i\lambda_i v_i,C\right)
\le\left\|\sum_i\lambda_i(v_i-w_i)\right\|
\le\sum_i\lambda_i\|v_i-w_i\|
\le\sum_i\lambda_i a_i.
$$
因此误差可以用各项个别上界的凸组合控制。若某权重为零，其对应误差也不会贡献任何影响，这恰与单位分解中只须考虑正权重候选的思想一致。

</div>

<div data-mb-solution="ch137-ex04-answer" data-mb-for="ch137-ex04">

**137.4** 对应图为
$$
\Gamma_F=\{(x,y):x<y<x+2\}
=\{(x,y):0<y-x<2\}.
$$
差值函数 $(x,y)\mapsto y-x$ 连续，而 $(0,2)$ 开，所以图是开集。每个允许值集 $(x,x+2)$ 非空且为区间，因此凸。通常实线仿紧 Hausdorff，满足命题137.4的假设。直接定义 $s(x)=x+1$，这是连续函数，且对每个 $x$ 都有 $x<x+1<x+2$，即 $s(x)\in F(x)$。因此它是明确的连续选择；此处可以直接选中点，不必实际运行单位分解构造。

</div>

<div data-mb-solution="ch137-ex05-answer" data-mb-for="ch137-ex05">

**137.5** 任选 $v\in F(x)\cap U$。因为 $U$ 在赋范空间中开，存在 $\delta>0$ 使 $B(v,\delta)\subseteq U$。由于 $v\in F(x)$，有 $d(v,F(x))=0<\delta$。由固定候选点距离函数的上半连续性，
$$
O=\{z:d(v,F(z))<\delta\}
$$
是含 $x$ 的开集。对任意 $z\in O$，距离严格小于阈值意味着存在 $w\in F(z)$ 使 $\|w-v\|<\delta$，故 $w\in B(v,\delta)\subseteq U$。于是每个 $z\in O$ 的值集均碰到 $U$，这是所要求的输入开邻域。

</div>

## 第一百三十八章

<div data-mb-solution="ch138-ex01-answer" data-mb-for="ch138-ex01">

**138.1** 依引理138.1，令 $r=1/4$，$\eta=1/16$，得到新的连续函数 $t$ 使 $d(t(x),F(x))<1/16$ 对每个 $x$ 成立。同时相邻函数差满足
$$
\|t(x)-s(x)\|<r+\eta
=\tfrac14+\tfrac1{16}=\tfrac5{16}.
$$
这个估计统一适用于每个输入点。因此一致距离的上确界至多为 $5/16$（逐点严格小于不必使上确界严格小于）。这样在提高近似精度的同时还能限制新版选择相对于旧版移动的距离。

</div>

<div data-mb-solution="ch138-ex02-answer" data-mb-for="ch138-ex02">

**138.2** 由于 $\varepsilon_k=2^{-k}$，根据几何级数公式，
$$
\sum_{k=n}^\infty(\varepsilon_k+\varepsilon_{k+1})
=2^{1-n}+2^{-n}=3\cdot2^{-n}.
$$
对 $m>n$，相邻差估计与三角不等式给 $\|s_m(x)-s_n(x)\|$ 不超过从 $k=n$ 到 $m-1$ 的相邻误差之和，因而不超过这个无限尾和。令 $m\to\infty$ 得 $\|s(x)-s_n(x)\|\le3\cdot2^{-n}$。右侧与 $x$ 无关，所以
$$
\sup_{x\in X}\|s(x)-s_n(x)\|\le3\cdot2^{-n}.
$$
这提供极限选择与第 $n$ 次近似间的明确一致误差界。

</div>

<div data-mb-solution="ch138-ex03-answer" data-mb-for="ch138-ex03">

**138.3** 闭区间是度量空间且仿紧 Hausdorff，$\mathbb R$ 为实 Banach 空间。常值对应的每个值集 $[-1,1]$ 非空闭凸，并且对任意开集 $U$，命中原集不是全空间就是空集，所以该对应下半连续。端点集合 $A$ 闭，其相对拓扑离散，因此指定的两个值组成连续选择。可以直接写出
$$
s(x)=2x-1,\qquad x\in[0,1].
$$
它连续，值域在 $[-1,1]$ 内，且 $s(0)=-1,s(1)=1$，所以是所需延拓选择，验证了相对选择定理的结论。

</div>

<div data-mb-solution="ch138-ex04-answer" data-mb-for="ch138-ex04">

**138.4** 因 $g$ 在闭子空间 $A$ 上连续，可取一个含 $a$ 的原空间开邻域 $V$，使 $g(V\cap A)\subseteq U$。又 $g(a)\in F(a)\cap U$，由 $F$ 下半连续可取含 $a$ 的开邻域 $W$，其中每个 $z$ 均满足 $F(z)\cap U\ne\varnothing$。令 $O=V\cap W$。对 $O$ 中属于 $A$ 的点，新对应值为 $\{g(z)\}\subseteq U$；对不属于 $A$ 的点，新对应值为原 $F(z)$，与 $U$ 相交。所以整个 $O$ 都属于新对应命中 $U$ 的原集。在 $X\setminus A$ 上因闭集补集开，可直接沿原 $F$ 的下半连续性取邻域，因此新对应整体下半连续。

</div>

<div data-mb-solution="ch138-ex05-answer" data-mb-for="ch138-ex05">

**138.5** 假设选择 $s$ 连续且 $s(z)^2=z$，令 $r(t)=s(e^{it})e^{-it/2}$。它是连续函数，并且
$$
r(t)^2=s(e^{it})^2e^{-it}=e^{it}e^{-it}=1.
$$
所以 $r(t)$ 只能为一或负一。这两值组成离散子空间，而 $[0,2\pi]$ 连通，因此连续像只能是一个点，$r$ 必恒定。另一方面 $e^{i0}=e^{2\pi i}=1$，故
$$
r(0)=s(1),\qquad r(2\pi)=-s(1).
$$
由于 $s(1)^2=1$，前后端点值是非零且互为相反数的不同值，与恒定性矛盾。故不存在连续选择，虽该对应的各值集为两个闭点且下半连续。

</div>

## 第一百三十九章

<div data-mb-solution="ch139-ex01-answer" data-mb-for="ch139-ex01">

**139.1** 枚举全部点为 $q_0,q_1,\ldots$，允许重复。由于空间为 $T_1$，每个单点 $\{q_n\}$ 闭，所以 $G_n=X\setminus\{q_n\}$ 开。又没有孤立点，意味着任一非空开集不可能只含 $q_n$，故每个 $G_n$ 稠密。I 第一项选 $G_0$，此后对任意 II 的回应 $V_{n-1}$ 都选 $U_n=V_{n-1}\cap G_n$。稠密性保证交非空，开性保证合法。任何共同点必须属于所有 $G_n$，却没有任何点能同时避开全部已枚举点，所以交为空。无孤立点的条件正用于确保每次删去一点后，当前非空开集仍至少有一个点。

</div>

<div data-mb-solution="ch139-ex02-answer" data-mb-for="ch139-ex02">

**139.2** 当 I 首次选非空开集 $U_0$ 时，II 任选 $x\in U_0$ 并回应 $V_0=\{x\}$。由离散性，单点是非空开集，所以合法。下一轮 I 的选择必须是 $V_0$ 的非空开子集，而唯一这样的集合是 $\{x\}$ 本身，故只能取它。之后 II 仍取 $\{x\}$，重复便知每一轮两方都只能保留这个单点。最终交恰为 $\{x\}$，非空，所以 II 必胜。初始点可由固定选择规则选出，后续对方没有其他合法选择能破坏此结果。

</div>

<div data-mb-solution="ch139-ex03-answer" data-mb-for="ch139-ex03">

**139.3** 假设所选极大不交子族 $(U'_j)$ 的并不在 $U$ 中稠密，则存在相对非空开集 $W\subseteq U$ 与该并不交。因为 $U$ 本身开，$W$ 在全空间中也开，于是它可以作为当前 II 的合法回应。既定策略 $\sigma$ 接收到此回应后，产生一个非空开集 $U'$，且 $U'\subseteq W$。于是 $U'$ 与原子族中的所有 $U'_j$ 不交，且是符合同一个固定历史的候选。增添它会构成更大的两两不交候选族，与极大性矛盾。故并必在 $U$ 中稠密。

</div>

<div data-mb-solution="ch139-ex04-answer" data-mb-for="ch139-ex04">

**139.4** 因 $O$ 是原空间开集，$G_n$ 在 $O$ 中相对开便也在 $X$ 中开。定义
$$
H_n=G_n\cup(X\setminus\overline O).
$$
两部分都开，所以 $H_n$ 开。$G_n$ 在 $O$ 中稠密，故其在 $X$ 中的闭包包含 $O$ 及 $\overline O$；另一部分覆盖 $X\setminus\overline O$。因此 $\overline{H_n}=X$，即其稠密。由 $X$ 的 Baire 性，$\bigcap_n H_n$ 在 $X$ 中稠密，故碰到每个 $O$ 中的非空开集。这样的交点在 $O$ 中，不能属于 $X\setminus\overline O$，所以必属于所有 $G_n$。因此 $\bigcap_nG_n$ 在 $O$ 中稠密。

</div>

<div data-mb-solution="ch139-ex05-answer" data-mb-for="ch139-ex05">

**139.5** 若两方都有预先确定的必胜策略，则先由 I 的策略给出第一项，再由 II 的策略针对历史作合法回应，继续递归执行两者，便构成一个完整的合法对局。遵循 I 的必胜策略要求最终开集交为空，而遵循 II 的必胜策略又要求同一个交非空，矛盾。因此两方不可能同时拥有必胜策略。然而这个论证只排除了两个命题同时为真，没有排除它们同时为假的情形。逻辑上不能仅由“两者不同时成立”推出“至少一个成立”，所以它没有证明该无限博弈一定存在某方必胜策略。

</div>

## 第一百四十章

<div data-mb-solution="ch140-ex01-answer" data-mb-for="ch140-ex01">

**140.1** 指定点一到左右边界距离分别为 $1/2$ 和 $1/4$，所以若闭球半径严格小于 $1/4$，闭球就包含于所给开区间。可取
$$
r_n=\min(1/8,2^{-n-3}).
$$
它严格正，且 $r_n\le1/8<1/4$、$r_n\le2^{-n-3}<2^{-n-2}$。回应 $V_n=(1-r_n,1+r_n)$ 含指定点一，闭包 $[1-r_n,1+r_n]$ 完全落在 $(1/2,5/4)$ 内，且直径 $2r_n<2^{-n-1}$，因此满足定理140.2中的全部要求。

</div>

<div data-mb-solution="ch140-ex02-answer" data-mb-for="ch140-ex02">

**140.2** 固定任意自然数 $n$。由 $x\in\bigcap_j\overline{V_j}$，尤其有 $x\in\overline{V_{n+1}}$；而题设给 $\overline{V_{n+1}}\subseteq V_n$，所以 $x\in V_n$。对每个 $n$ 都成立，得到 $x\in\bigcap_nV_n$。注意博弈的胜负要求开集本身的交非空，而不是闭包之交非空。如果缺失嵌套闭包条件，闭包的共同点可能位于开集边界且不属于任何对应开集，因此这个从下一层闭包进入本层开集的步骤是实质性的。

</div>

<div data-mb-solution="ch140-ex03-answer" data-mb-for="ch140-ex03">

**140.3** 序列 $x_n=1/(n+2)$ 取值都在 $(0,1)$ 中且在通常距离下 Cauchy，因为它在环境实线趋于零；但零不属于 $(0,1)$，所以没有在相对度量中收敛到该空间内部点。故这个给定度量不完备。另一方面 $(0,1)$ 在完全度量的实线中是开集，可写成同一个开集的可数次交，因此是 $G_\delta$ 子空间。由定理140.4，在其相对拓扑下具有强 Choquet 性。具体策略可要求环境中所选闭球都缩进 $(0,1)$，因而不允许极限落到两个缺失端点。这表明强 Choquet 性是拓扑性质，而不要求某个指定相对度量本身完备。

</div>

<div data-mb-solution="ch140-ex04-answer" data-mb-for="ch140-ex04">

**140.4** 第一轮 I 选定 $x_0\in U_0$，II 在离散空间中可回应 $V_0=\{x_0\}$。此回应开、非空且含指定点，符合强博弈额外条件。随后 I 必须在这个单点开集中另选非空开集和其中的指定点，因此只能继续选择 $x_0$ 与 $\{x_0\}$。II 一直回应同一个单点，最终交为该点，非空。这个策略与弱博弈一样利用单点开放性；区别在于弱博弈第一轮可由 II 任意选择候选点，而强博弈直接保留 I 已指定的点即可。

</div>

<div data-mb-solution="ch140-ex05-answer" data-mb-for="ch140-ex05">

**140.5** 枚举有理数为 $q_0,q_1,\ldots$，每个单点闭，所以 $G_n=\mathbb R\setminus\{q_n\}$ 是开集，并且
$$
Y=\bigcap_{n\ge0}G_n.
$$
环境实数通常度量完备，故定理140.4 适用。在第 $n$ 轮，指定点无理且不等于 $q_n$，可选足够小的环境闭球使它包含于 $G_n$，并缩进上一轮环境开球及当前邻域中。完备性所得极限属于每个环境闭包，特别属于 $G_n$ 对全部 $n$ 成立，所以不可能是任何一个已枚举的有理数。它因而为无理点，并借下一层闭包缩进同时属于所有相对开响应。

</div>

## 第一百四十一章

<div data-mb-solution="ch141-ex01-answer" data-mb-for="ch141-ex01">

**141.1** 平移 $f(x)=x+a$ 连续且是开映射，其逆 $g(x)=x-a$ 同样连续且开。因此由命题141.1，任何目标中的无处稠密集经 $f$ 取原像仍无处稠密。再对可数并及补集取原像，依据推论141.2，贫集和余贫集均保持。对于像，任意集合 $A$ 满足 $f(A)=g^{-1}(A)$，而 $g$ 同样满足命题141.1，所以像也分别保持无处稠密、贫和余贫性。这是同胚的一个特例；一般连续映射即使原像保持这些性质，也不一定对像有相同结论。

</div>

<div data-mb-solution="ch141-ex02-answer" data-mb-for="ch141-ex02">

**141.2** 取目标单点 $A=\{0\}$，它闭且没有非空内部，因此无处稠密。但是 $f(x)=\max(0,x)$ 在所有 $x\le0$ 时取零，故
$$
f^{-1}(A)=(-\infty,0].
$$
该闭集包含非空开区间 $(-1,0)$，所以不无处稠密。另一方面直接取源开集 $U=(-1,0)$，有 $f(U)=\{0\}$，其闭包内部为空，违反命题141.1的精确条件。这个例子中连续性的失败不在原像闭性（原像仍为闭集），而是整块开区域被压缩到了一个极薄的值集。

</div>

<div data-mb-solution="ch141-ex03-answer" data-mb-for="ch141-ex03">

**141.3** 设 $(G_n)$ 为 $Y$ 中稠密开集，连续性使 $f^{-1}(G_n)$ 开。若 $U$ 是 $X$ 中任意非空开集，由开映射性其像 $f(U)$ 非空开，故与稠密集 $G_n$ 相交。取对应的原像点，便知 $U\cap f^{-1}(G_n)\ne\varnothing$，所以每个原像稠密。由 $X$ 的 Baire 性，$H=\bigcap_n f^{-1}(G_n)$ 稠密。现在取 $Y$ 中任意非空开集 $V$，因满射且连续，$f^{-1}(V)$ 为非空开集，故与 $H$ 相交。该交中一点的像属于 $V$ 及每个 $G_n$，所以 $V\cap\bigcap_nG_n\ne\varnothing$，证明目标交集稠密。

</div>

<div data-mb-solution="ch141-ex04-answer" data-mb-for="ch141-ex04">

**141.4** 实线中任意非空开区间都含无理数，所以 $D$ 在实线中稠密。其补集 $\mathbb Q$ 为可数多个单点之并。实线中的每个单点都闭且无内部，因而无处稠密，所以 $\mathbb Q$ 是贫集，$D$ 余贫。通常实线是完全度量空间，因此是 Baire 空间。命题141.4的第二部分恰适用：它的稠密余贫子空间 $D$ 为 Baire 空间。这一验证说明它并不需要在原实线度量下本身已经完备，Baire 性可通过本章的范畴论证得到。

</div>

<div data-mb-solution="ch141-ex05-answer" data-mb-for="ch141-ex05">

**141.5** 有理数集合可数，每个有理单点在实线中闭而内部为空，因此无处稠密，整个 $\mathbb Q$ 为实线中的贫集。在 $\mathbb Q$ 的相对拓扑中，每个单点仍闭；由于每个有理数的任意相对开邻域还含其他有理数，单点相对内部也是空，所以单点在子空间里同样无处稠密。把这些单点作可数并，得到整个 $\mathbb Q$ 在其自身拓扑中也是贫集。它是实线中的稠密子空间，故这两种结论恰吻合定理141.3及公式 (141.1) 关于稠密子空间中贫性的等价传递。

</div>

## 第一百四十二章

<div data-mb-solution="ch142-ex01-answer" data-mb-for="ch142-ex01">

**142.1** 通常实平面中的函数 $(x,y)\mapsto x-y$ 连续，故对角线作为其零集而闭。任一个非空开矩形 $U\times V$ 中，先取 $x\in U$，再在非空开区间 $V$ 中选 $y\ne x$，就得到不属于对角线的点。因此任何非空开集均不可能包含于对角线，对角线内部为空；结合闭性，得它无处稠密。固定任意 $x$，截面为
$$
\Delta_x=\{y:x=y\}=\{x\},
$$
这是实线中闭无处稠密的单点。本例每个参数都给无处稠密截面，比定理只要求余贫参数更强。

</div>

<div data-mb-solution="ch142-ex02-answer" data-mb-for="ch142-ex02">

**142.2** 枚举有理数为 $(q_n)$，则 $A=\bigcup_n(\{q_n\}\times\mathbb R)$。每项为闭集，且任何非空开矩形的第一坐标开放部分都含有不同于 $q_n$ 的点，所以不包含于该项；因此各项内部为空，均无处稠密。这给整体贫性。对固定 $x$，
$$
A_x=\begin{cases}
\mathbb R,&x\in\mathbb Q,\\
\varnothing,&x\notin\mathbb Q.
\end{cases}
$$
通常实线为非空 Baire 空间，故全空间不是贫集；空集则是贫集。所以不具贫截面的参数恰是 $\mathbb Q$，在实线中贫。其补集（余贫参数集）中截面均贫，完全符合定理142.2。

</div>

<div data-mb-solution="ch142-ex03-answer" data-mb-for="ch142-ex03">

**142.3** 令 $E=\{x:\{x\}\times V\subseteq A\}$。对于每个固定 $y\in V$，集合 $E_y=\{x:(x,y)\in A\}$ 是闭集，因为 $x\mapsto(x,y)$ 连续且 $A$ 闭。因此
$$
E=\bigcap_{y\in V}E_y
$$
为闭集，这里任意多个闭集取交仍闭，不需要对 $V$ 作可数枚举。若 $E$ 有非空内部，则存在非空开区间 $U\subset E$，便得 $U\times V\subseteq A$，这是非空开矩形，与 $A$ 的无处稠密性矛盾。因此 $E$ 内部为空，结合已证明的闭性，$E$ 无处稠密。

</div>

<div data-mb-solution="ch142-ex04-answer" data-mb-for="ch142-ex04">

**142.4** 实数空间是完全度量空间，故为 Baire 空间，并由有理端点开区间组成可数基。给定的 $X$ 又为非空 Baire 空间，于是推论142.3 的全部条件满足，得 $X\times\mathbb R$ 为 Baire。其证明中，若积内有非空开贫矩形 $U\times V$，只需在第二坐标用可数基建立贫截面的正向定理；之后从第一坐标的非空开集 $U$ 中排除一个贫集，借助 $X$ 的 Baire 性取得参数，再与实数空间的 $V$ 非贫性矛盾。所以无须要求 $X$ 也第二可数。

</div>

<div data-mb-solution="ch142-ex05-answer" data-mb-for="ch142-ex05">

**142.5** 令 $B=(X\times Y)\setminus A$。具有 Baire 性质的集合族对补集封闭，故 $B$ 也具有 Baire 性质。对每个 $x\in D$，截面与补集相容：
$$
B_x=Y\setminus A_x.
$$
因 $A_x$ 余贫，$B_x$ 贫。因此 $B$ 具有余贫参数集上的贫截面，且所有空间条件满足定理142.4。应用反向定理得 $B$ 在整体积空间中贫。由余贫的定义，这恰表示 $A$ 在积空间中余贫。这里 Baire 性质的补集封闭性以及截面补集公式保证反向定理能够正确应用。

</div>

## 第一百四十三章

<div data-mb-solution="ch143-ex01-answer" data-mb-for="ch143-ex01">

**143.1** 设 $D$ 为不可数离散空间。所有单点组成开集基 $\mathcal B=\{\{x\}:x\in D\}$，每点的单点邻域仅碰到基中的自身一项，故整个基局部有限，可以作为 $\sigma$ 局部有限基的一个单独层。每点的邻域基也可只取自身单点，所以空间第一可数。但任意开集基都必须包含每个单点：对开集 $\{x\}$ 和其中的点 $x$，能够包含该点且包含于该开集的基成员只有 $\{x\}$。由于 $D$ 不可数，任意基不可数，故不是第二可数空间。这说明 $\sigma$ 局部有限基与可数基不同。

</div>

<div data-mb-solution="ch143-ex02-answer" data-mb-for="ch143-ex02">

**143.2** 对每个 $n\ge1$，取区间族
$$
\mathcal B_n=\{(k/n-1/n,k/n+1/n):k\in\mathbb Z\}.
$$
任一有界开邻域只可能与中心在某个有界区间中的成员相交，而固定间距 $1/n$ 的整数网格在有界区间中只有有限多个点，故每层局部有限。并且任一实数到某个网格点的距离至多 $1/(2n)$，因此每层覆盖实线。给定开邻域 $U$ 含 $x$，取 $r>0$ 使 $(x-r,x+r)\subseteq U$。选 $n$ 使 $2/n<r$，取当层含 $x$ 的一个区间 $B$。它的直径为 $2/n$，因此每点与 $x$ 的距离小于 $r$，得 $B\subseteq U$，证明所有层共同组成开集基。

</div>

<div data-mb-solution="ch143-ex03-answer" data-mb-for="ch143-ex03">

**143.3** 可取 $F_n=[-n+1/2,n-1/2]$（$n\ge1$）。它是闭区间，随 $n$ 递增，并且左右端点严格位于 $(-n,n)=G_n$ 内，故 $F_n\subseteq G_n$。它的内部为 $(-n+1/2,n-1/2)$。任意实数 $x$ 取充分大的整数 $n$ 使 $n>|x|+1/2$，便有 $-n+1/2<x<n-1/2$，即 $x$ 属于对应内部。因此各内部之并为实线，满足引理143.3，而不仅是各闭集自身之并覆盖空间。

</div>

<div data-mb-solution="ch143-ex04-answer" data-mb-for="ch143-ex04">

**143.4** 固定点 $x$，递增开集 $G_n$ 覆盖空间，所以存在最小 $n$ 使 $x\in G_n$。根据 $G_n$ 是前 $n$ 层的并，而 $x$ 不属于 $G_{n-1}$，它必属于第 $n$ 层的某个成员 $V$（$n=1$ 时只需第一层）。在构造新细化时，从 $V$ 减去的是 $F_{n-1}$。由于 $F_{n-1}\subseteq G_{n-1}$，又 $x\notin G_{n-1}$，所以 $x\notin F_{n-1}$。因此 $x\in V\setminus F_{n-1}$。这对所有点均成立，证明删除已稳定覆盖的区域不会使新细化失去覆盖性。

</div>

<div data-mb-solution="ch143-ex05-answer" data-mb-for="ch143-ex05">

**143.5** 取可数稠密集 $D$。固定基层 $\mathcal B_n$ 并去掉空成员，每个非空基成员都与 $D$ 相交。对固定 $d\in D$，局部有限性给其邻域只碰到该层有限多成员，所以包含 $d$ 的成员也只有有限多个。因此整层可表示为对每个 $d\in D$ 的有限族取并：
$$
\mathcal B_n=\bigcup_{d\in D}\{B\in\mathcal B_n:d\in B\}.
$$
右侧为可数个有限族之并，故至多可数。全部基层又只有可数多个，故整个基至多可数，空间第二可数。这说明可分性在这一特殊基条件下足够将所有层的成员总数限制为可数。

</div>

## 第一百四十四章

<div data-mb-solution="ch144-ex01-answer" data-mb-for="ch144-ex01">

**144.1** 两函数在零处分别为 $0,1$；在二处分别为 $1,1$；在三处也分别为 $1,1$。所以
$$
p(0,2)=\max(|0-1|,|1-1|)=1,\qquad
p(2,3)=\max(|1-1|,|1-1|)=0.
$$
因为二与三是不同实数而距离为零，这个 $p$ 不是度量。但它仍是伪度量，因为每个绝对值差满足三角不等式，取有限最大值仍满足三角不等式，非负性、对称性与对角处零也都成立。失败的恰是函数族无法区分不同点的情形。

</div>

<div data-mb-solution="ch144-ex02-answer" data-mb-for="ch144-ex02">

**144.2** 固定点对 $(x_0,y_0)$，分别取开邻域 $U\ni x_0,V\ni y_0$，使它们各只碰到有限个函数支集。令 $J_U,J_V$ 表示对应指标族，其并 $J$ 有限。对任意 $(x,y)\in U\times V$ 和任意 $\alpha\notin J$，有 $x,y$ 均位于 $\operatorname{supp}f_\alpha$ 之外，故 $f_\alpha(x)=f_\alpha(y)=0$。因此在整个积邻域中，
$$
p(x,y)=\max\bigl(\{0\}\cup\{|f_\alpha(x)-f_\alpha(y)|:\alpha\in J\}\bigr).
$$
这是关于固定有限组连续函数的最大值，所以连续；并非仅在每一个点分别知道非零项有限，而是可在一个统一邻域中一次排除所有其余项。

</div>

<div data-mb-solution="ch144-ex03-answer" data-mb-for="ch144-ex03">

**144.3** 可取
$$
u(x)=\min(1,\max(0,2-|x|)).
$$
绝对值及最大最小运算连续，故函数连续且取值于 $[0,1]$。在 $|x|\le1$ 时，$2-|x|\ge1$，所以函数取一；在 $|x|\ge2$ 时，$2-|x|\le0$，所以函数取零，正是在 $B$ 补集上为零。其非零集合恰为 $(-2,2)$，闭包为 $[-2,2]$，这就是 $\overline B$。因此支集确实包含于（本例恰等于）$\overline B$，并满足函数分离要求。

</div>

<div data-mb-solution="ch144-ex04-answer" data-mb-for="ch144-ex04">

**144.4** 对任意 $y\notin B$，给定函数在 $x$ 处为一、在 $y$ 处为零。因此 $p_{n,m}(x,y)$ 作为包含该函数差的上确界至少为一。式 (144.4) 所有项均非负，仅保留这一项得
$$
d(x,y)\ge 2^{-n-m}p_{n,m}(x,y)\ge2^{-n-m}.
$$
所以任何满足 $d(x,y)<2^{-n-m}$ 的点都不能落在补集，故所求开球包含于 $B$。这里使用严格小于号，因为补集点的距离可能恰等于这个界；若改用闭球，则仅凭这一估计无法排除这些边界上的补集点。

</div>

<div data-mb-solution="ch144-ex05-answer" data-mb-for="ch144-ex05">

**144.5** 由于函数值都在 $[0,1]$，总和一致收敛，且非负、对称、三角不等式等由各绝对值差逐项得到，所以 $d_f$ 至少为连续伪度量。若不同点 $x,y$ 在每个函数上的值均相同，则所有项为零，故距离为零，不是度量。反过来若函数族逐点分离，则有某个 $j$ 的差严格正，所对应加权项严格正，因而不同点距离严格正，公式成为度量。不过源拓扑可能比这些函数诱导的初始拓扑更细：例如离散实线上的函数 $f_1(x)=1/2+\arctan(x)/\pi$ 连续且单射，但单独用它得到的度量拓扑为通常实线拓扑，并非离散拓扑。因此还必须证明对每个原开邻域存在一个包含其点且完全落入邻域的度量球。

</div>

## 第一百四十五章

<div data-mb-solution="ch145-ex01-answer" data-mb-for="ch145-ex01">

**145.1** 映射 $(x,y)\mapsto x-y$ 在通常实平面中连续，绝对值函数连续，因此 $(x,y)\mapsto |x-y|$ 连续。$G_n$ 是开区间 $(-\infty,1/n)$ 的原像，所以开。若 $x=y$，距离为零，属于全部 $G_n$；若 $x\ne y$，差的绝对值为正，可选充分大的 $n$ 使 $1/n\le |x-y|$，于是该点对不在相应 $G_n$。故
$$
\bigcap_{n\ge1}G_n=\{(x,x):x\in\mathbb R\}=\Delta_{\mathbb R}.
$$
它正是通常度量产生的 $G_\delta$ 对角线。

</div>

<div data-mb-solution="ch145-ex02-answer" data-mb-for="ch145-ex02">

**145.2** 若某个半径为 $r$ 的球同时含 $x,y$，由三角不等式 $|x-y|<2r$，所以星包含于 $(x-2r,x+2r)$。反过来若 $|x-y|<2r$，取中点 $a=(x+y)/2$，则两点到 $a$ 的距离均为 $|x-y|/2<r$，所以同属半径 $r$ 的开球 $(a-r,a+r)$。因此星恰为 $(x-2r,x+2r)$。取 $r_n=1/n$，给任意开邻域 $O$，存在 $\varepsilon>0$ 使 $(x-\varepsilon,x+\varepsilon)\subseteq O$；选 $n$ 使 $2/n<\varepsilon$，则相应星已落入 $O$。故这些覆盖构成发展序列。

</div>

<div data-mb-solution="ch145-ex03-answer" data-mb-for="ch145-ex03">

**145.3** 写 $\Delta_X=\bigcap_n G_n$。由于 $x\ne y$，点对 $(x,y)$ 不属于对角线，所以至少有某个 $G_n$ 不含它。另一方面 $(x,x)\in G_n$。定义截面
$$
U=\{z\in X:(x,z)\in G_n\}.
$$
映射 $z\mapsto(x,z)$ 连续，所以 $U$ 开，并且 $x\in U,y\notin U$。固定任一 $y$，对其他每个 $x$ 选择这样的开邻域；它们的并恰为 $X\setminus\{y\}$，因为每个邻域避开 $y$ 且其并包含所有异于 $y$ 的点。因此每个单点闭，空间满足 $T_1$ 性。

</div>

<div data-mb-solution="ch145-ex04-answer" data-mb-for="ch145-ex04">

**145.4** 记全空间为 $X=\{0,1\}$。第一层覆盖只有成员 $X$，故两个点的星均是 $X$。第二层覆盖含两个互不相交单点，每个点 $x$ 只属于自己的单点成员，因此 $\operatorname{St}(x,\mathcal U_2)=\{x\}$。以后所有层重复此覆盖，所以星始终为 $\{x\}$。将所有层星取交，得到 $X\cap\{x\}\cap\cdots=\{x\}$，符合 (145.2)。此外这列覆盖还是发展序列，因为每个含 $x$ 的开邻域当然包含 $x$ 的单点，在第二层星就已落入该邻域。

</div>

<div data-mb-solution="ch145-ex05-answer" data-mb-for="ch145-ex05">

**145.5** 在不可数离散空间 $X$ 中，积空间的每个单点开，尤其 $\Delta_X$ 是开矩形单点 $(x,x)$ 的并而开。令 $G_n=\Delta_X$ 对所有 $n$ 成立，就给出 $G_\delta$ 对角线。取每层开覆盖均为所有单点的族，则每个点 $x$ 的星始终是 $\{x\}$，显然构成发展序列。然而任意开集基都必须包含每个单点，因为对开集 $\{x\}$ 只能选择本身作为含 $x$ 的基成员。由于点数不可数，任何基不可数。因此 $G_\delta$ 对角线与发展序列两条件在这里均成立，却并不推出第二可数。

</div>

## 第一百四十六章

<div data-mb-solution="ch146-ex01-answer" data-mb-for="ch146-ex01">

**146.1** 对任意 $x\in X$，$(x,x)$ 属于积开集 $G$。于是存在 $X$ 中开邻域 $U_x,V_x$ 含 $x$，且 $U_x\times V_x\subseteq G$。令 $W_x=U_x\cap V_x$，则仍为含 $x$ 的开集，且
$$
W_x\times W_x\subseteq U_x\times V_x\subseteq G.
$$
所有 $W_x$ 构成开覆盖，因 $X$ 紧而有有限子覆盖 $W_{x_1},\ldots,W_{x_m}$。取这有限族为 $\mathcal V$，便得到所需条件，因为每个保留下来的成员在原构造时就具有平方包含关系。

</div>

<div data-mb-solution="ch146-ex02-answer" data-mb-for="ch146-ex02">

**146.2** 集合 $K=\{x\}\times(X\setminus O)$ 紧，因为 $X\setminus O$ 是紧空间的闭子集，且与对角线不交。若 $K$ 为空，则所要求包含显然。否则，对 $K$ 中每个点对，因全部 $\overline{W_n}$ 的交等于对角线，至少有一个 $n$ 使其不在相应闭包中。因此闭包的开补集共同覆盖 $K$。由紧致性取有限子覆盖，再由闭包递减、补集递增，取其中最大编号 $N$，得 $K\cap\overline{W_N}=\varnothing$。特别 $K\cap W_N=\varnothing$，所以若 $(x,y)\in W_N$，必有 $y\in O$，所求包含成立。

</div>

<div data-mb-solution="ch146-ex03-answer" data-mb-for="ch146-ex03">

**146.3** 对任意固定的正整数 $j,k$，映射 $(x,y)\mapsto|f_j(x)-f_j(y)|$ 连续，故其小于 $1/k$ 的点对集合开。因为两个自然数指标的直积可数，因此这些开集总族可数。若 $x=y$，所有差值为零，点对属于全部开集；若 $x\ne y$，由分离性质选 $j$ 使差值严格正，再取充分大的 $k$ 使 $1/k$ 不超过它，则点对不属于对应开集。于是交恰为 $\Delta_X$，它是 $G_\delta$。这里构造本身甚至不需要紧性，紧性主要在后续度量拓扑相容性中发挥作用。

</div>

<div data-mb-solution="ch146-ex04-answer" data-mb-for="ch146-ex04">

**146.4** 每个 $f_j(x)=x^j$ 连续且在 $[0,1]$ 上取值于 $[0,1]$。特别第一个函数是恒等坐标，任意不同点已被它区分。加权差值和一致收敛，给连续对称函数并满足三角不等式。只保留第一项即有 $d(x,y)\ge(1/2)|x-y|$，故不同点距离正，确为度量。由该不等式，任意 $d$ 小球足以限制通常距离；反过来，固定 $x$ 时 $d(x,\cdot)$ 在通常拓扑中连续，所以所有 $d$ 球是通常开集。因此两拓扑相同。这也验证了定理146.3的紧空间度量构造。

</div>

<div data-mb-solution="ch146-ex05-answer" data-mb-for="ch146-ex05">

**146.5** 题设的双箭头空间紧 Hausdorff，但不可度量。若其对角线为 $G_\delta$，则定理146.3的第二条成立，进而推出它可度量，矛盾。因此它的对角线不为 $G_\delta$。该空间仍第一可数，意味着每个单点附近有各自的可数邻域基；可数邻域基可以依赖原点的选择，并不提供整个积空间上的一列统一开集来分离所有不同点对。由这一具体空间可见，第一可数即使再加上紧 Hausdorff 性也不足以推出 $G_\delta$ 对角线。

</div>

## 第一百四十七章

<div data-mb-solution="ch147-ex01-answer" data-mb-for="ch147-ex01">

**147.1** 有限离散空间的积仍离散，所以对角线本身就是含对角线的开集。由定义 (147.2)，任何含对角线的集合都是邻近关系，且不存在不含对角线的邻近关系。因此一致结构恰为对角线的全部超集。取离散度量 $d(x,y)=1$（$x\ne y$）而 $d(x,x)=0$。当 $0<r\le1$ 时，基本点对关系 $\{(x,y):d(x,y)<r\}$ 就是对角线，所以所有邻近关系正是它的超集，产生上述一致结构。

</div>

<div data-mb-solution="ch147-ex02-answer" data-mb-for="ch147-ex02">

**147.2** 取 $V=\{(x,y):|x-y|<1/6\}$，它在 $[0,1]^2$ 中相对开，包含所有 $(x,x)$，并且关于交换坐标不变，所以是对称邻近关系。若 $(x,z)\in V^2$，便存在 $y\in[0,1]$ 满足 $|x-y|<1/6$、$|y-z|<1/6$。三角不等式给
$$
|x-z|\le |x-y|+|y-z|<1/3.
$$
因此 $(x,z)\in G$，所求关系包含成立。正因为原两项都是严格小于 $1/6$，它们的和严格小于 $1/3$；若换成闭阈值，则只能得到非严格上界。

</div>

<div data-mb-solution="ch147-ex03-answer" data-mb-for="ch147-ex03">

**147.3** 因 $A$ 是紧 Hausdorff 空间 $X$ 的闭子集，它自身仍紧 Hausdorff。从 $X$ 限制一致结构给出一致基 $E\cap(A\times A)$，其中 $E$ 遍历 $X$ 的邻近关系。固定 $a\in A$，其相应邻域截面是 $E[a]\cap A$，恰形成原子空间拓扑在 $a$ 的邻域基（由第15章子空间一致结构的性质）。因此这一限制结构与 $A$ 的拓扑相容。由定理147.4，非空紧 Hausdorff 空间 $A$ 只有一份相容一致结构，所以该限制结构必须等于直接用 $A\times A$ 中对角线开邻域构造的结构。

</div>

<div data-mb-solution="ch147-ex04-answer" data-mb-for="ch147-ex04">

**147.4** 当 $x,y\in[0,1]$ 时，平方函数严格递增，故 $\rho$ 是由单射 $x\mapsto x^2$ 拉回的通常度量。因子分解给出
$$
\rho(x,y)=|x-y|(x+y)\le 2d(x,y).
$$
而 $x+y\ge |x-y|$，所以 $\rho(x,y)\ge d(x,y)^2$，即 $d(x,y)\le\sqrt{\rho(x,y)}$。对于从 $d$ 到 $\rho$ 的恒等映射，给目标阈值 $\varepsilon>0$，可取源阈值 $\varepsilon/2$。反方向给目标 $d$ 阈值 $\varepsilon$，可取 $\rho$ 阈值 $\varepsilon^2$。两方向均一致连续，所以两度量的邻近关系滤子相同。这不意味着两度量双 Lipschitz：取 $y=0,x\to0^+$，有 $\rho(x,0)/d(x,0)=x\to0$。

</div>

<div data-mb-solution="ch147-ex05-answer" data-mb-for="ch147-ex05">

**147.5** 每个因子取唯一相容一致结构。由第15章积一致结构定义，积邻近关系的基为有限坐标约束
$$
\{(x,y):(\pi_\lambda x,\pi_\lambda y)\in E_\lambda
\text{ 对所有 }\lambda\in F\},
$$
其中 $F\subseteq I$ 有限、$E_\lambda$ 为相应因子的邻近关系。其截面正是只限制有限坐标的邻域柱，所以诱导积拓扑。另一方面 Tychonoff 定理给整个积空间紧性，Hausdorff 性由不同积点必有某个不同坐标得到。定理147.4 表明积一致结构必须等于这份积拓扑的唯一相容一致结构。故即使指标集不可数，每个邻近标准也包含一个仅要求有限坐标的基本标准；不能将它擅自替换为同时约束无限个坐标的关系。

</div>

## 第一百四十八章

<div data-mb-solution="ch148-ex01-answer" data-mb-for="ch148-ex01">

**148.1** 令 $W_1=[0,2/3)$，$W_2=(1/3,1]$。$E[x]$ 是相对开球 $B(x,1/6)$。若 $x\le 1/2$，则任取 $y\in E[x]$ 有 $0\le y<x+1/6\le2/3$，所以 $E[x]\subseteq W_1$。若 $x>1/2$，则每个 $y\in E[x]$ 都满足 $1/3<x-1/6<y\le1$，所以 $E[x]\subseteq W_2$。这两个情形覆盖全部 $x$，且 $x=1/2$ 时严格球半径保证不包含 $2/3$，故 $E$ 确实满足 (148.1)。

</div>

<div data-mb-solution="ch148-ex02-answer" data-mb-for="ch148-ex02">

**148.2** 固定某球 $B(a,r)$，其中 $r=1/24$。若另一球 $B(b,r)$ 与它相交，取交点 $c$。对任意 $z\in B(b,r)$，三角不等式给
$$
|a-z|\le|a-c|+|c-b|+|b-z|<3r=1/8.
$$
因此与 $B(a,r)$ 相交的全部球的并包含于 $B(a,1/8)$。由于 $1/8<1/6$，上一题说明 $B(a,1/6)$ 包含于原覆盖的一个成员，故这个整片星也包含于该成员。每个球都是如此，所以球覆盖确为星细化。这里相对开球在端点处可能被截短，但同样的距离估计仍然成立。

</div>

<div data-mb-solution="ch148-ex03-answer" data-mb-for="ch148-ex03">

**148.3** 固定 $A_0\in\mathcal A$，因普通细化，取 $V_0\in\mathcal V$ 使 $A_0\subseteq V_0$。任取 $A\in\mathcal A$ 满足 $A\cap A_0\ne\varnothing$，同样有 $V\in\mathcal V$ 使 $A\subseteq V$。其交点同时属于 $V$ 和 $V_0$，所以 $V\subseteq\operatorname{St}(V_0,\mathcal V)$。从而所有这样的 $A$ 都包含于此星，取并得到
$$
\operatorname{St}(A_0,\mathcal A)
\subseteq\operatorname{St}(V_0,\mathcal V).
$$
由 $\mathcal V$ 星细化 $\mathcal W$，右端包含于某个 $W\in\mathcal W$。因此对于任意 $A_0$，整个成员星都落入原覆盖成员内，正是所求星细化。

</div>

<div data-mb-solution="ch148-ex04-answer" data-mb-for="ch148-ex04">

**148.4** 任意两个不同点在这份覆盖中都共享某个二元成员；相同点也属于至少一个成员。因此任何有序点对都落入某个 $W\times W$，故 $G_{\mathcal W}=X\times X$。固定任意 $x$，其截面为 $G_{\mathcal W}[x]=X$，但覆盖的每个成员只有两个点，没有任何成员包含整个 $X$。所以关系 $G_{\mathcal W}$ 不满足 Lebesgue 邻近关系的定义。作为对比，在离散一致结构中对角线 $\Delta_X$ 是邻近关系，$\Delta_X[x]=\{x\}$ 包含于覆盖的某个成员，故它满足该定义。例子体现点对分别共居与整片球统一共居的差别。

</div>

<div data-mb-solution="ch148-ex05-answer" data-mb-for="ch148-ex05">

**148.5** 给非空集合 $A$，选一点 $a\in A$。若 $\operatorname{diam}A<\varepsilon$，则对任意 $y\in A$，有 $d(a,y)\le\operatorname{diam}A<\varepsilon$，故 $A\subseteq B(a,\varepsilon)$，后者由假设落入某个原覆盖成员。为构造星细化，选 $r>0$ 满足 $3r\le\varepsilon$，用全体半径 $r$ 的开球覆盖空间。若 $B(b,r)$ 与 $B(a,r)$ 相交，取交点 $c$；对其中任意 $z\in B(b,r)$，有
$$
d(a,z)\le d(a,c)+d(c,b)+d(b,z)<3r\le\varepsilon.
$$
所以关于球覆盖的任一成员星都落入以该成员中心为中心的 $\varepsilon$-开球，从而落入原覆盖的同一成员内，完成星细化。由紧性还可取有限子覆盖而保持该性质。

</div>

## 第一百四十九章

<div data-mb-solution="ch149-ex01-answer" data-mb-for="ch149-ex01">

**149.1** 对任意实数 $x$，取开区间 $(x-1/3,x+1/3)$，其长度 $2/3<1$，所以至多包含一个整数，证明整点单点族离散。整点并为 $\mathbb Z$，其补集是全部 $(n,n+1)$ 的并而开，故闭包仍为 $\mathbb Z$。对于第二族，任意含零的开区间都包含无穷多个 $1/n$（取 $n$ 充分大），故不局部有限。另一方面其并的闭包为
$$
\{0\}\cup\{1/n:n\ge1\},
$$
因为 $1/n\to0$，且对于任意非零且非这些点的数 $x$，可先选一个避开零的邻域，只有有限多个 $1/n$ 落在其中，再将这有限个点避开，得到不含任何成员的邻域。

</div>

<div data-mb-solution="ch149-ex02-answer" data-mb-for="ch149-ex02">

**149.2** 对任意 $J\subseteq I$，子族 $(F_i)_{i\in J}$ 仍离散，特别局部有限。由引理149.1，其并的闭包等于各成员闭包之并。因为每个 $F_i$ 闭，此闭包恰是 $\bigcup_{i\in J}F_i$，所以子族并闭。记总并为 $F$。任意 $F_i$ 本身在 $X$ 闭，所以在 $F$ 的子空间拓扑中闭；而其相对补集 $F\setminus F_i=\bigcup_{j\ne i}F_j$ 也是 $X$ 中的闭集（离散保证非空成员互不相交），因此在 $F$ 中闭。取补可知 $F_i$ 还是相对开集。

</div>

<div data-mb-solution="ch149-ex03-answer" data-mb-for="ch149-ex03">

**149.3** 令 $Y$ 为集合族正规空间 $X$ 的闭子集。若 $(F_i)$ 在 $Y$ 中为离散闭集族，因为 $Y$ 在 $X$ 中闭，每个 $F_i$ 也在 $X$ 中闭。对位于 $X\setminus Y$ 的点，开邻域 $X\setminus Y$ 避开所有成员。对 $y\in Y$，在 $Y$ 中有相对开邻域 $U$ 只遇到至多一个成员；写 $U=O\cap Y$，其中 $O$ 为 $X$ 的开集。因为全部 $F_i\subseteq Y$，$O$ 也只遇到至多一个。故这是 $X$ 中的离散闭集族，可选两两不交开邻域 $V_i$。再限制到 $Y$，得到两两不交相对开邻域 $V_i\cap Y$，包含相应的 $F_i$。$T_1$ 同样被子空间继承，因此 $Y$ 集合族正规。

</div>

<div data-mb-solution="ch149-ex04-answer" data-mb-for="ch149-ex04">

**149.4** 由 $C_0=\{3\}$、$C_1=\{0\}$，需满足 $2|x|<|x-3|$ 或 $2|x-3|<|x|$。两边非负，可平方保持严格不等号。第一式化为 $4x^2<(x-3)^2$，即 $3(x+3)(x-1)<0$，故 $U_0=(-3,1)$。第二式由第一式作对称变换 $x\mapsto 3-x$，故 $U_1=(2,6)$；也可直接解二次不等式。显然零属于 $U_0$、三属于 $U_1$，两开区间中间的间隔为一，互不相交。这是距离比较构造在两个单点上的显式结果。

</div>

<div data-mb-solution="ch149-ex05-answer" data-mb-for="ch149-ex05">

**149.5** 由于空间集合族正规，先用命题149.2 构造离散开邻域族 $(U_i)$，使得 $F_i\subseteq U_i$。对于每个 $i$，取交 $V_i=U_i\cap O_i$，它开且包含 $F_i$，自然也包含于指定的 $O_i$。对任意点 $x$，由于 $(U_i)$ 离散，存在开邻域与至多一个 $U_i$ 相交。每个 $V_i$ 都是对应 $U_i$ 的子集，所以该邻域也至多与一个 $V_i$ 相交。这验证新族仍离散，而且同时遵守原先给出的额外局部限制。

</div>

## 第一百五十章

<div data-mb-solution="ch150-ex01-answer" data-mb-for="ch150-ex01">

**150.1** 给紧空间任意可数开覆盖，由紧性可从中选有限子覆盖。这个有限族是开细化，因为每个保留成员就是原覆盖中的成员，而且有限族自动局部有限（整个空间本身就是每点的一处遇到至多有限个成员的邻域）。因此空间可数仿紧。如果只假定可数紧性，对于本题涉及的开覆盖仍然能够选有限子覆盖，所以完全相同的论证有效。区别只在于不能由可数紧性保证任意不可数开覆盖都有有限子覆盖；但可数仿紧性的定义无须处理不可数原覆盖。

</div>

<div data-mb-solution="ch150-ex02-answer" data-mb-for="ch150-ex02">

**150.2** 令 $G_n=(n-1/2,\infty)$，这是递减开集列，且 $F_n=[n,\infty)\subseteq G_n$。其闭包为 $[n-1/2,\infty)$，全交为空：任意实数 $x$，取充分大的 $n$ 使 $x<n-1/2$，便不在相应闭包中。与第三条互补地，取
$$
P_n=\mathbb R\setminus G_n=(-\infty,n-1/2],
\qquad
U_n=\mathbb R\setminus F_n=(-\infty,n).
$$
则 $P_n$ 为递增闭集列且 $P_n\subseteq U_n$。其内部 $(-\infty,n-1/2)$ 的并显然全为实线，正是定理150.1 第二条的条件。

</div>

<div data-mb-solution="ch150-ex03-answer" data-mb-for="ch150-ex03">

**150.3** 设原局部有限族为 $(R_a)$，每个指标 $a$ 只分配一个编号 $j(a)$，并令 $W_j=\bigcup_{j(a)=j}R_a$。若一点的某邻域只遇到原族中的有限多个 $R_a$，它也只能遇到这有限多个指标对应的组，因此 $(W_j)$ 局部有限。缩小后的开覆盖 $(V_j)$ 满足 $\overline{V_j}\subseteq W_j$，连续 $f_j$ 在 $\overline{V_j}$ 上为1、在 $X\setminus W_j$ 上为零。每点邻域只遇到有限个 $W_j$，故 $S=\sum_j f_j$ 局部为有限和而连续；由于 $V_j$ 覆盖空间，每点至少有一个 $f_j$ 等于1，故 $S\ge1$。因此 $\varphi_j=f_j/S$ 处处定义且连续非负，局部只有有限非零项，其和为1。

</div>

<div data-mb-solution="ch150-ex04-answer" data-mb-for="ch150-ex04">

**150.4** 此时
$$
A=\bigcup_{n\ge1} [n,\infty)\times\{1/n\}
\subseteq\mathbb R\times[0,1].
$$
任给 $(x,0)$，选正整数 $N>x+1$。开邻域 $(x-1,x+1)\times[0,1/N)$ 中，若高度等于某个 $1/n$，必有 $n>N>x+1$，故横坐标小于 $n$，无法属于 $[n,\infty)$。其余高度本身不属于 $A$，所以整个邻域避开 $A$。因此没有任何高度零的点属于闭包。对正高度，集合 $\{1/n:n\ge1\}$ 在正半区间局部离散，结合横坐标闭区间 $[n,\infty)$ 可知每个不在 $A$ 的正高度点都有避开它的邻域。由此 $A$ 闭。

</div>

<div data-mb-solution="ch150-ex05-answer" data-mb-for="ch150-ex05">

**150.5** 由定理150.3，$X\times[0,1]$ 正规。若 $L$ 在 $[0,1]$ 中闭，则 $X\times L$ 在该积中闭，因为其补集为 $X\times([0,1]\setminus L)$ 而开。正规性被闭子空间继承：闭子空间中的不交闭集在原空间中也闭，可用原空间正规性分离，再把所得开邻域限制到子空间。$T_1$ 同样继承，故 $X\times L$ 正规。通常的三分 Cantor 集是 $[0,1]$ 中闭集，所以取它为 $L$ 便得到 $X$ 与该 Cantor 集的积仍正规；这并不是对任意非闭子空间或任意紧空间因子的无条件推广。

</div>

## 第一百五十一章

<div data-mb-solution="ch151-ex01-answer" data-mb-for="ch151-ex01">

**151.1** 对任一点 $x$，由局部有限性取开邻域 $N$，它只与有限个 $V_i$ 相交。若 $N$ 与 $\overline{V_i}$ 相交，因为 $N$ 开，必也与 $V_i$ 相交，故 $N$ 只遇到有限个闭包。于是 $(\overline{V_i})$ 局部有限。它覆盖 $X$，因为每点属于至少一个 $V_i\subseteq\overline{V_i}$；每个成员闭，并由题设包含于指定开覆盖的某成员。因此该族是局部有限闭细化。这里不需要重新放大或缩小任何覆盖成员，也没有改变原来的覆盖指标。

</div>

<div data-mb-solution="ch151-ex02-answer" data-mb-for="ch151-ex02">

**151.2** 对 $F_1=\{1,2\}$，在第二次细化的单点成员中，与之不交的恰是 $\{3\},\{4\}$。式 (151.1) 从 $U_1$ 中删去它们，得 $W_1=\{1,2,3\}\setminus\{3,4\}=\{1,2\}$。对 $F_2=\{3,4\}$，应删去单点 $\{1\},\{2\}$，得 $W_2=\{2,3,4\}\setminus\{1,2\}=\{3,4\}$。二者在离散空间中开且覆盖全空间，各自包含于指定 $U_i$ 内。这个例子中闭细化恰已是开细化，所以二次构造恢复了原来的两个闭成员，并没有要求从属开集 $U_i$ 彼此不交。

</div>

<div data-mb-solution="ch151-ex03-answer" data-mb-for="ch151-ex03">

**151.3** 投影连续，因为底空间开集的原像是它与整个 $F$ 的积；$F$ 非空保证满射。给积中闭集 $C$，对每个 $z\in F$ 的截面 $C_z=\{b:(b,z)\in C\}$，它是连续映射 $b\mapsto(b,z)$ 下的闭集原像，所以闭。投影像为有限并 $\bigcup_{z\in F}C_z$，仍闭。因此投影为闭映射。每条纤维同胚于有限空间 $F$，当然紧，所以投影完美。由底空间 $B$ 仿紧及定理151.2 可得 $B\times F$ 仿紧。这个证明没有假设底空间 Hausdorff，只使用有限因子离散与非空。

</div>

<div data-mb-solution="ch151-ex04-answer" data-mb-for="ch151-ex04">

**151.4** 记 $O=\bigcup_{\ell=1}^m O_\ell$，取 $V=B\setminus f(E\setminus O)$。因 $f$ 闭，$V$ 开。纤维包含于 $O$ 意味着 $b\notin f(E\setminus O)$，所以 $b\in V$。若 $f(e)\in V$，按定义它不可能是某个 $E\setminus O$ 元素的像，因此 $e\in O$。故 $f^{-1}(V)\subseteq O$。反过来对于任意开邻域 $W$ 满足 $f^{-1}(W)\subseteq O$，它必须避开 $f(E\setminus O)$，否则有 $e\notin O$ 但 $f(e)\in W$，矛盾。所以 $W\subseteq V$。这证明 $V$ 是满足条件的最大开邻域，且它依赖整条纤维而不只是某个选定的原像点。

</div>

<div data-mb-solution="ch151-ex05-answer" data-mb-for="ch151-ex05">

**151.5** 对连续映射 $g:Y\to X$ 与局部有限族 $(A_i)$，给 $y\in Y$，先在 $g(y)$ 处选择开邻域 $O$，只与有限个 $A_i$ 相交。原像 $g^{-1}(O)$ 开且含 $y$；它若遇到某个 $g^{-1}(A_i)$，则 $O$ 与 $A_i$ 相交。因此原像族局部有限。若原族离散，所选 $O$ 可改成至多遇到一个 $A_i$，同一论证得到原像族离散。反例是把无限离散空间 $\mathbb N$ 连续映到单点 $\{p\}$。原空间单点族 $(\{n\})_{n\in\mathbb N}$ 离散，然而每个像都等于 $\{p\}$，按指标计数，该点的任意邻域遇到无限多个像成员，所以不局部有限，更不离散。

</div>

## 第一百五十二章

<div data-mb-solution="ch152-ex01-answer" data-mb-for="ch152-ex01">

**152.1** 每个 $F_i$ 闭，由闭映射性质，$f(F_i)$ 在 $B$ 中闭。引理152.1还表明紧纤维闭映射把局部有限族送成局部有限族，因此整个像族局部有限。任意子族 $(f(F_i))_{i\in J}$（$J\subseteq I$）仍局部有限。由引理149.1，局部有限闭集族的并闭，所以 $\bigcup_{i\in J}f(F_i)$ 闭。实际上若只需要并的闭性，也可利用原闭局部有限族先取并，再用闭映射及其保持任意并的性质。但若进一步需要像族本身局部有限，则紧纤维条件和引理152.1不可省去。

</div>

<div data-mb-solution="ch152-ex02-answer" data-mb-for="ch152-ex02">

**152.2** 令 $E=\{0,1\}$ 带离散拓扑，$B=\{b\}$ 为单点空间，定义 $f(0)=f(1)=b$。该映射显然连续满射，任意闭集的像要么为空要么为整个 $B$，均闭；唯一纤维是有限空间 $E$，所以紧。由此是完美映射。原族 $(F_0,F_1)$，其中 $F_0=\{0\},F_1=\{1\}$，离散，因为每点的单点开邻域只遇到自己的成员。像族的两个成员分别为 $f(F_0)=\{b\}$ 与 $f(F_1)=\{b\}$。只有两个指标，所以局部有限，但 $b$ 的任何邻域同时遇到它们两个，不离散。这就是两种性质在像方向上的区别。

</div>

<div data-mb-solution="ch152-ex03-answer" data-mb-for="ch152-ex03">

**152.3** 闭区间 $I=[0,1]$ 非空紧 Hausdorff。投影 $\pi_X:X\times I\to X$ 连续满射、闭且纤维同胚于紧空间 $I$，故为完美映射。由 $X$ 仿紧和定理151.2，积 $X\times I$ 仿紧。此外两个因子 Hausdorff，其积也 Hausdorff。因此依据第17章仿紧 Hausdorff 空间正规性的结论，整个积正规。这一论证只用 $I$ 的非空、紧及 Hausdorff 性，没有使用可数基、第一可数或度量化，甚至可换成非度量的紧 Hausdorff 因子。

</div>

<div data-mb-solution="ch152-ex04-answer" data-mb-for="ch152-ex04">

**152.4** 先应用推论152.3于 $X$ 与紧 Hausdorff 因子 $K$，得到 $X\times K$ 仿紧 Hausdorff；再次将 $L$ 作为紧 Hausdorff 因子，得 $(X\times K)\times L$ 仿紧 Hausdorff，与题目三重积自然同胚。有限积紧致性给 $K\times L$ 紧且非空，故三重积到 $X$ 的投影可视为 $X\times(K\times L)$ 到 $X$ 的第一投影。它连续满射并因紧因子而闭，每条纤维同胚于 $K\times L$，因此紧，所以投影完美。亦可借第100章完美映射的复合性质，从两次投影直接得到该结论。

</div>

<div data-mb-solution="ch152-ex05-answer" data-mb-for="ch152-ex05">

**152.5** 令 $q:X\to Y=X/{\sim}$ 为商映射。它按商拓扑定义连续满射。每个 $y\in Y$ 的原像 $q^{-1}(\{y\})$ 正是对应等价类，按题设闭于 $X$。由于商拓扑中集合闭恰等价于其原像闭，故 $Y$ 的每个单点闭，从而 $Y$ 为 $T_1$。现在题设还保证 $q$ 闭，原空间 $X$ 正规，故依命题152.4可分离 $Y$ 中任意两个不交闭集，得到 $Y$ 正规 $T_1$。仅有等价类闭可保证单点闭，却不等于所有闭集在商映射下的像都闭，所以为使用命题152.4 需要额外的闭映射条件。

</div>

## 第一百五十三章

<div data-mb-solution="ch153-ex01-answer" data-mb-for="ch153-ex01">

**153.1** 令 $f:E\to B$ 连续满射。若 $E$ Lindelöf，给 $B$ 任意开覆盖 $(O_i)_{i\in I}$，其原像族 $(f^{-1}(O_i))_{i\in I}$ 是开覆盖，且指标仍为 $I$（可按原指标保留重复集合）。由 Lindelöf 性选择至多可数个指标组成子覆盖，再因满射性，相应 $O_i$ 已覆盖 $B$，故 $B$ Lindelöf。若 $E$ 可数紧，给 $B$ 任一可数开覆盖，原像族指标仍可数，所以由可数紧性选有限子覆盖，再使用满射性得到有限个原覆盖成员覆盖 $B$，故 $B$ 可数紧。这里两条都无需闭性或紧纤维，区别在于前者允许原指标任意大但选择可数子族，后者限制原指标可数但选择有限子族。

</div>

<div data-mb-solution="ch153-ex02-answer" data-mb-for="ch153-ex02">

**153.2** $U_n$ 开，所以 $E\setminus U_n$ 闭，由 $f$ 闭知其像闭，从而 $W_n$ 开。递增性 $U_n\subseteq U_{n+1}$ 给 $E\setminus U_{n+1}\subseteq E\setminus U_n$，取像再取补得 $W_n\subseteq W_{n+1}$。固定 $b\in B$，由于 $(U_n)$ 覆盖整个 $E$，也覆盖紧纤维 $f^{-1}(\{b\})$。紧性使有限多个 $U_{n_1},\ldots,U_{n_k}$ 已覆盖该纤维，递增性再给 $U_N$ 覆盖整条纤维，其中 $N=\max_j n_j$。所以没有该底点的原像位于 $E\setminus U_N$，即 $b\in W_N$。任意 $b$ 均如此，故 $W_n$ 覆盖 $B$。

</div>

<div data-mb-solution="ch153-ex03-answer" data-mb-for="ch153-ex03">

**153.3** 设 $\pi$ 为第一投影。每个 $[-n,n]$ 紧，其原像为
$$
K_n=\pi^{-1}([-n,n])=[-n,n]\times[0,1].
$$
有限积紧致性给 $K_n$ 紧，且 $\bigcup_nK_n=X$，所以 $X$ σ 紧。它不紧：若紧，连续满射 $\pi$ 的像 $\mathbb R$ 也应紧，但实线的开覆盖 $(-n,n)$ 没有有限子覆盖，矛盾。另一方面任一点 $(x,t)$ 选择 $n>|x|$，开邻域 $(-n,n)\times[0,1]$ 包含于紧集 $K_n$，故有紧邻域，$X$ 局部紧。也可由完美投影及定理153.4，利用 $\mathbb R$ 局部紧得出同一结论。

</div>

<div data-mb-solution="ch153-ex04-answer" data-mb-for="ch153-ex04">

**153.4** 由完美映射的原像仿紧性定理151.2，$B$ 仿紧推出 $E$ 仿紧。因为题设 $E$ Hausdorff，故依第17章结论，它正规。再由定理153.1，$B$ Lindelöf 推出 $E$ Lindelöf。给 $E$ 任意开覆盖，仿紧性先提供局部有限开细化，可能指标不可数；这个细化本身还是开覆盖，因此 Lindelöf 性使其中可选至多可数个成员覆盖 $E$。子族继承局部有限性，且仍细化原开覆盖，所以得到局部有限可数开细化。这里先处理局部有限再取子覆盖，可以同时保留两项性质。

</div>

<div data-mb-solution="ch153-ex05-answer" data-mb-for="ch153-ex05">

**153.5** 令 $f:D\to\{p\}$ 为常值映射。它连续满射且闭，因为任一集合的像为空或全目标，均闭。单点目标紧、可数紧、σ 紧且 Lindelöf。定义域 $D$ 的单点开覆盖不可能有可数子覆盖，因为 $D$ 不可数，所以它既不 Lindelöf，也不 σ 紧（离散空间的紧子集只能有限）。它也不紧，并且不具可数紧性：选不同点 $d_1,d_2,\ldots$，开集 $D\setminus\{d_n:n\ge1\}$ 与各单点 $\{d_n\}$ 给出没有有限子覆盖的可数开覆盖。该映射的唯一纤维等于整个 $D$，不紧，因此缺失了完美映射所要求的紧纤维条件。这不涉及局部紧性的反例：$D$ 本身仍局部紧。

</div>

## 第一百五十四章

<div data-mb-solution="ch154-ex01-answer" data-mb-for="ch154-ex01">

**154.1** 记 $m=|\mathcal A|$。有限基成员的所有可能并最多有 $2^m$ 个，因为每个并可对应一个基成员子集。对每个这种并 $U$，构造开集 $W(U)=B\setminus f(E\setminus U)$。给 $b\in O$，其中 $O$ 为目标空间开集，原像 $f^{-1}(O)$ 包含整个紧纤维；从源空间基中选有限多个成员覆盖该纤维且各自包含于原像。其并 $U$ 满足 $b\in W(U)\subseteq O$（后一个包含用满射性）。因此全部 $W(U)$ 构成基，且成员数至多 $2^m$。有限基的情形不依赖无限基数的估算，直接由子集个数得到此上界。

</div>

<div data-mb-solution="ch154-ex02-answer" data-mb-for="ch154-ex02">

**154.2** 由纤维刻画，$b\in W(U\cap V)$ 当且仅当其整条纤维包含于 $U\cap V$，即同时包含于 $U$、$V$，等价于 $b\in W(U)\cap W(V)$。因此 $W(U\cap V)=W(U)\cap W(V)$，归纳得保持有限交。对于并，只能普遍断言 $W(U)\cup W(V)\subseteq W(U\cup V)$。例如将离散两点空间 $\{0,1\}$ 映到单点 $\{p\}$，取 $U=\{0\},V=\{1\}$。唯一纤维为 $\{0,1\}$，不包含于任一单点，故 $W(U)=W(V)=\varnothing$。但它包含于 $U\cup V$，故 $W(U\cup V)=\{p\}$，严格包含前者。

</div>

<div data-mb-solution="ch154-ex03-answer" data-mb-for="ch154-ex03">

**154.3** 纤维为 $\{b\}\times[0,1]$，可取外邻域
$$
U_n=(b-1/n,b+1/n)\times[0,1].
$$
任给含纤维的积开集 $O$，紧因子的管状引理100.1说明存在含 $b$ 的开集 $V\subseteq\mathbb R$，使 $V\times[0,1]\subseteq O$。取 $n$ 充分大使 $(b-1/n,b+1/n)\subseteq V$，即可得到 $U_n\subseteq O$，故它们组成可数外邻域基。底点 $c$ 的纤维 $\{c\}\times[0,1]$ 包含于 $U_n$ 恰等价于 $|c-b|<1/n$，因此 $W(U_n)=(b-1/n,b+1/n)$，正是通常实线在 $b$ 的可数开邻域基。

</div>

<div data-mb-solution="ch154-ex04-answer" data-mb-for="ch154-ex04">

**154.4** 由距离到闭区间的公式，若 $x<1$，距离为 $1-x$；若 $1\le x\le2$，距离为零；若 $x>2$，距离为 $x-2$。所以 $U_n=(1-1/n,2+1/n)$。对任意开集 $O\supseteq[1,2]$，尤其含两个端点，存在 $\delta_1,\delta_2>0$，使 $(1-\delta_1,1+\delta_1)\subseteq O$、$(2-\delta_2,2+\delta_2)\subseteq O$。因区间本身已经包含在 $O$ 中，如果 $1/n<\min(\delta_1,\delta_2)$，则 $U_n$ 的中段与超出两端的部分都包含于 $O$。故这些 $U_n$ 形成所需外邻域基。这是引理154.3在具体紧区间上的直接计算。

</div>

<div data-mb-solution="ch154-ex05-answer" data-mb-for="ch154-ex05">

**154.5** 对每个分支 $n$，取所有形如 $\{n\}\times((a,b)\cap[0,1])$ 的非空集合，其中 $a<b$ 为有理数。因为有理数区间构成实线可数基，这些集合给每个分支的相对拓扑可数基。分支可数且各自开，总的这些基成员组成 $E$ 的可数开集基。末节已经证明商映射 $q$ 为连续闭满射，而顶点 $p$ 不具有可数开邻域基。第二可数空间必第一可数（将全局可数基中含某点的成员取出即可），故目标 $B$ 不第二可数。失败的纤维为全部分支的零端点之集，它不紧。这个例子同时说明定理154.1和推论154.4中的紧纤维假设不能仅由闭映射性质代替。

</div>

## 第一百五十五章

<div data-mb-solution="ch155-ex01-answer" data-mb-for="ch155-ex01">

**155.1** 给 $b\in B$，若 $b\in\Phi^{-1}([U]^+)$，则 $\Phi(b)=f^{-1}(\{b\})\subseteq U$。这等价于不存在 $e\in E\setminus U$ 使 $f(e)=b$，即 $b\notin f(E\setminus U)$，所以第一原像为 $B\setminus f(E\setminus U)$。同样 $b\in\Phi^{-1}([U]^-)$ 当且仅当存在 $e\in U\cap f^{-1}(\{b\})$，即有 $e\in U$ 满足 $f(e)=b$，故第二原像为 $f(U)$。当 $U$ 遍历全部开集时，对第一组原像要求开放等价于 $f$ 把每个闭集送成闭集；对第二组要求开放等价于把每个开集送成开集。

</div>

<div data-mb-solution="ch155-ex02-answer" data-mb-for="ch155-ex02">

**155.2** 对任意 $x\in\mathbb R$，纤维 $\Phi(x)=\{x\}\times[0,1]$，其中总含点 $(x,1)$，此点不属于 $(-1,1)\times[0,1/2)$。故没有任何一条纤维完整落入 $U$，即 $\Phi^{-1}([U]^+)=\varnothing$。若考察相交条件，则当 $x\in(-1,1)$ 时，点 $(x,0)$ 属于 $\Phi(x)\cap U$；当 $x\notin(-1,1)$ 时，整条纤维的第一坐标不满足 $U$ 的条件，所以不相交。因此 $\Phi^{-1}([U]^-)=(-1,1)$。两个原像都开，但其中一个为空、另一个非空，表明两个子基测试所表达的要求不同。

</div>

<div data-mb-solution="ch155-ex03-answer" data-mb-for="ch155-ex03">

**155.3** 由 (155.2)，当 $b=0$ 时 $\Phi(0)=[-1,1]\subseteq(-3/2,3/2)$，故零属于原像。若 $b>0$，则 $\Phi(b)=\{1+b\}$，包含于 $U$ 恰等价于 $1+b<3/2$，即 $b<1/2$。若 $b<0$，则 $\Phi(b)=\{b-1\}$，包含于 $U$ 恰等价于 $b-1>-3/2$，即 $b>-1/2$。故 $\Phi^{-1}([U]^+)=(-1/2,1/2)$。邻近非零纤维是位于原区间端点稍外的单点，零纤维却是整个闭区间；虽然它们的整体包含关系满足上半连续，附近单点并不需要访问零纤维的内部。

</div>

<div data-mb-solution="ch155-ex04-answer" data-mb-for="ch155-ex04">

**155.4** 若 $C$ 在 $B$ 中闭，则 $O=B\setminus C$ 开，连续性给 $f^{-1}(O)$ 在 $E$ 中开。由定理155.2的公式，
$$
\mathcal F\setminus\Phi(C)
=\Phi(B\setminus C)
=\mathcal F\cap[f^{-1}(O)]^+.
$$
其中第一个等号利用 $\Phi$ 为到 $\mathcal F$ 的双射，最后一项是上 Vietoris 子基的相对开集。因此 $\Phi(C)$ 在该相对拓扑中闭。这个结论只使用上子基，无须假定 $f$ 开，也不推断 $\Phi(C)$ 必在整个紧集超空间中闭；我们在此仅讨论由纤维组成的子空间。

</div>

<div data-mb-solution="ch155-ex05-answer" data-mb-for="ch155-ex05">

**155.5** 给开集 $U$ 与 $\Phi(b)$ 相交，按照原像公式，$b\in f(U)$，且 $f$ 开使 $f(U)$ 是含 $b$ 的开邻域。由网收敛的定义，最终有 $b_\alpha\in f(U)$，等价于 $\Phi(b_\alpha)\cap U\ne\varnothing$。另一方面给开集 $V$ 包含 $\Phi(b)$，则 $b\in B\setminus f(E\setminus V)$；因为 $f$ 闭，这也是含 $b$ 的开邻域。所以最终 $b_\alpha$ 落入其中，即 $\Phi(b_\alpha)\subseteq V$。有限多个这样的最终条件可以同时满足，因为网的指标集有向。这正是 Vietoris 收敛所需的两类子基测试。

</div>

## 第一百五十六章

<div data-mb-solution="ch156-ex01-answer" data-mb-for="ch156-ex01">

**156.1** 记积度量为 $d((x,k),(y,l))=\max(d_X(x,y),d_K(k,l))$，纤维 $F_x=\{x\}\times K$。对任意 $(x,k)\in F_x$，到任何 $(y,l)\in F_y$ 的距离至少为 $d_X(x,y)$；取 $l=k$ 就恰达到下界，因为第二坐标距离为零。所以 $d((x,k),F_y)=d_X(x,y)$。交换两个纤维得到相反方向的每点距离也为 $d_X(x,y)$，因此
$$
d_H(F_x,F_y)=d_X(x,y).
$$
第一投影开且闭、纤维紧，所以这是定理156.1构造出的相容底度量。这个例子还说明一般积中底点已经具有度量时，纤维构造在最大值积度量下可以精确恢复原距离。

</div>

<div data-mb-solution="ch156-ex02-answer" data-mb-for="ch156-ex02">

**156.2** 映射连续且满。若 $A\subseteq\mathbb R$ 闭，则 $f(A)=(A\cup(-A))\cap[0,\infty)$，在目标中闭，所以 $f$ 为闭映射。它因此是商映射；若 $U$ 开，则 $f^{-1}(f(U))=U\cup(-U)$ 开，由商拓扑性质知 $f(U)$ 开。每条纤维 $F_r=\{-r,r\}$ 非空有限，故紧。于是 $f$ 开且完美。对 $r,s\ge0$，从任意纤维点到另一纤维的距离为 $|r-s|$，同号点达到这个距离，异号点的距离 $r+s$ 不更小。因此 $\rho(r,s)=|r-s|$。实线完全，由定理156.2可得非负实轴在这一度量下完全（亦可由它是实线闭子集直接得到）。

</div>

<div data-mb-solution="ch156-ex03-answer" data-mb-for="ch156-ex03">

**156.3** 对非零底点，纤维是单点，故其 Hausdorff 距离等于单点之间通常距离。若 $b,c$ 均正，则距离 $|(b+1)-(c+1)|=|b-c|$；若都负，则距离 $|(b-1)-(c-1)|=|b-c|$。若 $b>0>c$，距离为 $(b+1)-(c-1)=b-c+2=|b-c|+2$，反向由对称性同样成立。对零点与任意非零 $b$，正文已计算距离 $2+|b|>2$。因此在纤维距离下以零为中心、半径 $1$ 的开球只含零点，故零为孤立点。通常区间拓扑中的零却非孤立点，所以两拓扑不相同。

</div>

<div data-mb-solution="ch156-ex04-answer" data-mb-for="ch156-ex04">

**156.4** 有限群离散拓扑下紧，中心反射 $x\mapsto -x$ 为欧氏等距变换，故满足命题156.3条件。轨道为 $[x]=\{x,-x\}$，由 (156.2)，
$$
\rho([x],[y])=\min(\|x-y\|,\|x+y\|).
$$
对于 $x=(1,0)$、$y=(-2,1)$，有 $x-y=(3,-1)$，长度 $\sqrt{10}$；$x+y=(-1,1)$，长度 $\sqrt2$。取较小值得 $\rho([x],[y])=\sqrt2$。这里较近的是把 $y$ 作中心反射后的点，而不是原来的 $y$ 本身；商距离按两组等价代表元允许的最小距离计算。

</div>

<div data-mb-solution="ch156-ex05-answer" data-mb-for="ch156-ex05">

**156.5** 集合间最小距离记作 $\delta(P,Q)=\min_{p\in P,q\in Q}|p-q|$，则 $\delta(A,B)=1$、$\delta(B,C)=1$、$\delta(A,C)=10$，故 $10>1+1$，违反三角不等式。对于 Hausdorff 距离，从 $B$ 各点到 $A$ 的距离最大为9，从 $A$ 到 $B$ 为1，所以 $d_H(A,B)=9$。同样从 $B$ 到 $C$ 最大为9、从 $C$ 到 $B$ 为1，故 $d_H(B,C)=9$。单点集 $A,C$ 距离10，即 $d_H(A,C)=10\le9+9$。集合间最小距离仅寻找最近的一对点，前后两次最小值可能使用中间集合的不同点，这正导致失败；Hausdorff 距离还控制中间集合的其余点。

</div>

## 第一百五十七章

<div data-mb-solution="ch157-ex01-answer" data-mb-for="ch157-ex01">

**157.1** 相邻排序点的间隔依次为 $1,2,3$。链的步长要求严格小于 $\varepsilon$，因此阈值等于间隔时仍不能跨过去。对 $\varepsilon=1$，没有任何不同点距离严格小于1，故四个分支均为单点。对 $\varepsilon=2$，只有间隔1可跨越，分支为 $\{0,1\},\{3\},\{6\}$。对 $\varepsilon=3$，间隔1和2可跨越，但间隔3不能，故分支为 $\{0,1,3\},\{6\}$。对 $\varepsilon=4$，三个间隔均可跨越，故全空间成为一个分支。若要越过某个不能跨越的相邻间隔，任何链中第一次跨越该间隔的一步都至少为该间隔长度，因此不能利用非相邻点进一步连接两个分支。

</div>

<div data-mb-solution="ch157-ex02-answer" data-mb-for="ch157-ex02">

**157.2** 给 $x,y\in\mathbb Q$ 及 $\varepsilon>0$，取正整数 $m>|x-y|/\varepsilon$，定义 $x_i=x+i(y-x)/m$（$0\le i\le m$）。每个 $x_i$ 都有理，相邻距离 $|y-x|/m<\varepsilon$，因此任意两点都被一条 $\varepsilon$-链连接。另一方面取无理数 $\alpha=\sqrt2$，则 $\mathbb Q\cap(-\infty,\alpha)$ 与 $\mathbb Q\cap(\alpha,\infty)$ 为不交非空相对开集，且共同覆盖有理数线，所以它不连通。$\mathbb Q$ 不紧，例如序列 $n$ 无有界子序列；定理157.3证明中用递减紧集交的性质保证某层链分支已经进入相邻两个分离区域。在有理数线中这一步不能推广，两个分离集合之间的距离为零。

</div>

<div data-mb-solution="ch157-ex03-answer" data-mb-for="ch157-ex03">

**157.3** 设所选球为 $B(x_1,\varepsilon/3),\ldots,B(x_m,\varepsilon/3)$。任意球中一点 $y$ 满足 $d(y,x_j)<\varepsilon/3<\varepsilon$，所以它与中心 $x_j$ 由一个链步相连。于是每个球全部包含于其中心所属的链分支。由于球覆盖整个空间，若某链分支非空，取其中一点，它属于某个球，便与该球中心同属一条链分支。因此每个链分支至少含一个所选中心，而各链分支两两不交。有限个中心最多对应 $m$ 个不同分支，所得数量上界成立。

</div>

<div data-mb-solution="ch157-ex04-answer" data-mb-for="ch157-ex04">

**157.4** 令 $M=\max_{i\le k<j}(a_{k+1}-a_k)$。从 $a_i$ 按顺序经过 $a_{i+1},\ldots,a_j$ 的链每一步都不大于 $M$，所以对任意 $\varepsilon>M$ 都是 $\varepsilon$-链，给 $u(a_i,a_j)\le M$。反过来取达到最大间隔的 $k$，则 $a_i\le a_k<a_{k+1}\le a_j$。任意从左端到右端的链必有一次从集合 $\{a_1,\ldots,a_k\}$ 走到 $\{a_{k+1},\ldots,a_m\}$，这一边的距离至少 $a_{k+1}-a_k=M$，故任何可行的严格阈值都大于 $M$。取下确界得 $u(a_i,a_j)\ge M$，所以确为 $M$。可见添加其他链节点无法跨越没有源空间点存在的最大间隙。

</div>

<div data-mb-solution="ch157-ex05-answer" data-mb-for="ch157-ex05">

**157.5** 若 $x,y$ 同属 $[0,1]$ 或同属 $[3,4]$，该区间连通，所以两者对所有正阈值均存在链，$u(x,y)=0$。若分属不同区间，任意链首次跨越两区间时必须走至少距离2的一步，因此可行阈值均大于2，给 $u(x,y)\ge2$。反向对任意 $\varepsilon>2$，先在左区间用任意小步链到1，再跨一步从1到3（距离2），最后在右区间用小步链到目标；交换左右同理。所以 $u(x,y)\le2$，恰为2。零距商空间只有两个元素，分别对应两闭区间，彼此超度量距离2，因此是两点离散空间。原有各区间被压缩为单点。

</div>

## 第一百五十八章

<div data-mb-solution="ch158-ex01-answer" data-mb-for="ch158-ex01">

**158.1** 给 $\varepsilon>0$，选正整数 $m>1/\varepsilon$，取闭子区间
$$
A_j=[(j-1)/m,j/m],\qquad j=1,\ldots,m.
$$
这些区间非空且连通，首尾相接，有限并覆盖 $[0,1]$。对每个 $j$，通常欧氏度量下 $\operatorname{diam} A_j=1/m<\varepsilon$。因此这组有限覆盖满足性质 S 的条件。成员彼此可以有交叠（相邻区间共享端点），定义并没有要求它们两两不交；而且使用闭区间已足够，并不要求这些覆盖成员是相对开集。

</div>

<div data-mb-solution="ch158-ex02-answer" data-mb-for="ch158-ex02">

**158.2** 通常三分 Cantor 集的第 $n$ 层由 $2^n$ 个长度 $3^{-n}$ 的互不相交闭区间构成；各闭区间与最终 Cantor 集的交在该集合中既开又闭（补集是其余有限多个闭区间的交集之并）。对于两个不同点，选择 $n$ 使 $3^{-n}$ 小于两点距离，它们不可能属于同一个第 $n$ 层区间。因而某个相对开闭集含一个但不含另一个，任何同时包含两点的子集都被它分离，所以不连通。由此非空连通子集只能为单点。无限 Cantor 集不能由有限个单点覆盖，故不具有性质 S。由紧性及定理158.1，它不能是局部连通空间。

</div>

<div data-mb-solution="ch158-ex03-answer" data-mb-for="ch158-ex03">

**158.3** 对任意 $\varepsilon>0$，直接取 $\delta=\varepsilon$。若欧氏距离 $\|x-y\|<\delta$，取两点的线段 $C=\{(1-t)x+ty:0\le t\le1\}$。这是闭区间在连续映射下的像，所以连通。任意其中两点分别对应 $s,t\in[0,1]$，其距离为 $|s-t|\cdot\|x-y\|\le\|x-y\|$，取端点得到等号，因此直径 $\|x-y\|<\varepsilon$。所以对平面中的任意一对满足此距离条件的点，同一阈值都适用，且不需有限开覆盖或紧性。平面虽不紧，却具备定理158.3 的一致小连通尺度和完备性。

</div>

<div data-mb-solution="ch158-ex04-answer" data-mb-for="ch158-ex04">

**158.4** 第 $n$ 层区间内的端点距离上界为几何级数
$$
\sum_{k=n}^{\infty}r2^{-k}=r2^{1-n}.
$$
若两个稠密分点位于同一或两个相邻的第 $n$ 层区间，经过公共端点或任选同一区间端点，得到其函数值距离不超过 $2r2^{1-n}=r2^{2-n}$。给任意 $\eta>0$，取足够大的整数 $n$ 使 $r2^{2-n}<\eta$（例如满足 $2^n>4r/\eta$ 的任意 $n$）。再令参数距离阈值为该层所有区间长度的最小值 $\ell_n>0$，则参数间距严格小于 $\ell_n$ 的分点只能在同一或相邻区间内，函数值距离由上述计算严格小于 $\eta$。这就是一致连续性的具体估计。

</div>

<div data-mb-solution="ch158-ex05-answer" data-mb-for="ch158-ex05">

**158.5** 由推论158.4，$X$ 局部道路连通，所以其开子空间 $O$ 也局部道路连通（任意相对开邻域其实是 $X$ 中开集，可在其中选择道路连通开邻域）。因此 $O$ 的每条道路分支都是相对开集；其补集为其他道路分支的并而开，故各道路分支同时闭。任一道路分支连通，所以包含于某个连通分支。反过来若一个连通分支遇到多个道路分支，选择其中一条道路分支的相对开闭集与其补集便会分离这个连通分支，矛盾。因此每个连通分支包含于一条道路分支，合并两方向得二者相同。由于 $O$ 是任意开集，结论是局部的，而不只对整个空间成立。

</div>

## 第一百五十九章

<div data-mb-solution="ch159-ex01-answer" data-mb-for="ch159-ex01">

**159.1** 取正整数 $L$ 使 $2^L\ge m$。将 $m$ 个目标点编号为 $x_0,\ldots,x_{m-1}$，对每个二进制序列 $\omega$，取前 $L$ 位所组成的整数 $a=\sum_{j=1}^L2^{L-j}\omega_j$。定义 $p(\omega)=x_{a\bmod m}$。每个目标编号 $i<m$ 都可由一个长度为 $L$ 的二进制块表示，因此满射。对每个点 $x_i$，其原像是有限个前缀柱集的并而开，所以对离散目标的映射连续。若 $m$ 不是二的整数幂，多出的块被按模 $m$ 的规则重复分给已有目标点，不影响覆盖性与连续性。

</div>

<div data-mb-solution="ch159-ex02-answer" data-mb-for="ch159-ex02">

**159.2** 以 $K$ 中各点为中心的开球 $B(x,\varepsilon/3)$ 覆盖 $K$，由紧性选有限个中心 $x_j$ 足以覆盖。令 $F_j=K\cap\{y:d(y,x_j)\le\varepsilon/3\}$。由于 $x_j\in K$ 且距离自身为零，$F_j$ 非空。闭球在度量空间中闭，故 $F_j$ 是紧集 $K$ 的相对闭子集，所以紧。每个所选开球在 $K$ 中的交包含于对应 $F_j$，故它们仍覆盖 $K$。若 $a,b\in F_j$，由三角不等式，$d(a,b)\le d(a,x_j)+d(x_j,b)\le2\varepsilon/3<\varepsilon$，故直径至多 $2\varepsilon/3$，严格小于所要求阈值。

</div>

<div data-mb-solution="ch159-ex03-answer" data-mb-for="ch159-ex03">

**159.3** 两个序列可取 $(0,1,0,0,\ldots)$ 和 $(0,0,1,1,\ldots)$。第一个像为 $2^{-2}=1/4$，第二个像为 $\sum_{n=3}^{\infty}2^{-n}=1/4$，而它们第二位不同，故确为不同序列。若 $\omega,\omega'$ 前 $N$ 位相同，级数的前 $N$ 项完全抵消，因每位差绝对值不超过1，有
$$
|p(\omega)-p(\omega')|
\le\sum_{n>N}2^{-n}|\omega_n-\omega_n'|
\le\sum_{n>N}2^{-n}=2^{-N}.
$$
因此依赖有限前缀的误差控制成立，并使 $p$ 在积拓扑中连续。

</div>

<div data-mb-solution="ch159-ex04-answer" data-mb-for="ch159-ex04">

**159.4** 定义
$$
F(\omega)=\left(\sum_{n=1}^\infty2^{-n}\omega_{2n-1},\
\sum_{n=1}^\infty2^{-n}\omega_{2n}\right).
$$
两坐标都位于 $[0,1]$。若两个序列前 $2N$ 位相同，则各坐标差至多 $2^{-N}$，因此在最大值度量下的差也至多 $2^{-N}$，证明连续性。给任意 $(x,y)\in[0,1]^2$，分别选二进制序列 $(a_n),(b_n)$ 表示 $x,y$（端点1可选全1）。定义 $\omega_{2n-1}=a_n$、$\omega_{2n}=b_n$，即可得 $F(\omega)=(x,y)$，所以满射。允许二进制展开不唯一，仅需选择任一能表示该坐标的序列。

</div>

<div data-mb-solution="ch159-ex05-answer" data-mb-for="ch159-ex05">

**159.5** 设 $p:C\to X$ 连续满射，其中 $C=\{0,1\}^{\mathbb N}$ 为紧且第二可数的 Cantor 空间，$X$ Hausdorff。连续像保持紧致性，所以 $X$ 紧。由紧域与 Hausdorff 目标，连续映射闭，且单点在 $X$ 中闭，纤维为 $C$ 中闭集而紧。因此 $p$ 完美。定理154.1表明第二可数性沿完美映射传递，故 $X$ 第二可数。紧 Hausdorff 空间正则，由 Urysohn 度量化定理，正则 $T_1$ 加第二可数推出可度量。因此此处 Hausdorff 性保证闭映射、紧纤维及后续正则性，第二可数性用于最后的度量化，并由完美映射机制获得。

</div>

## 第一百六十章

<div data-mb-solution="ch160-ex01-answer" data-mb-for="ch160-ex01">

**160.1** 将闭区间等分为20个闭子区间 $I_j=[(j-1)/20,j/20]$，每个长度 $1/20<1/10$。任意 $s,t\in I_j$ 都有 $|s-t|\le1/20<1/10$，于是 $d(p(s),p(t))<1/4$。从而像集合 $p(I_j)$ 的直径至多 $1/4$（不需要断言上确界严格小于 $1/4$），因此严格小于指定阈值 $1/2$。每个 $I_j$ 连通，连续像 $p(I_j)$ 连通；又因全部 $I_j$ 覆盖区间且 $p$ 满射，全部20个像集合覆盖 $X$。于是所得是满足指定小直径阈值的性质 S 有限连通覆盖。

</div>

<div data-mb-solution="ch160-ex02-answer" data-mb-for="ch160-ex02">

**160.2** 扩展区间是 $[0,5/4]$，暂停区间为 $[1/2,3/4]$。映射可写为
$$
q(s)=
\begin{cases}
s,&0\le s\le1/2,\\
1/2,&1/2\le s\le3/4,\\
s-1/4,&3/4\le s\le5/4.
\end{cases}
$$
缩回原参数区间后，$v(t)=q(5t/4)$，分别在 $0\le t\le2/5$、$2/5\le t\le3/5$、$3/5\le t\le1$ 等于 $5t/4,1/2,5t/4-1/4$。由 $0\le s-q(s)\le1/4$，代入 $s=5t/4$ 可得 $v(t)-t=t/4-(5t/4-q(5t/4))$。右边两项差的绝对值至多 $1/4$，故 $|v(t)-t|\le\alpha$。这表明暂停并缩放不会产生超过总暂停长度的参数偏移。

</div>

<div data-mb-solution="ch160-ex03-answer" data-mb-for="ch160-ex03">

**160.3** 对 $m>n$，一致距离的三角不等式与 (160.2) 给
$$
\begin{aligned}
d_\infty(\gamma_m,\gamma_n)
&\le\sum_{j=n}^{m-1}d_\infty(\gamma_{j+1},\gamma_j)\\
&\le\sum_{j=n}^{m-1}2\cdot2^{-j}
\le\sum_{j=n}^{\infty}2^{1-j}=2^{2-n}.
\end{aligned}
$$
给任意误差 $\eta>0$，选正整数 $N$ 使 $2^{2-N}<\eta$。若 $m,n\ge N$，重新排序使 $m\ge n$，则距离不超过 $2^{2-n}\le2^{2-N}<\eta$（相等编号的情形距离为零）。这是一致 Cauchy 条件的显式估计，与参数点 $t$ 无关。

</div>

<div data-mb-solution="ch160-ex04-answer" data-mb-for="ch160-ex04">

**160.4** 闭立方体为有限个紧区间的积，故紧；它在欧氏空间中凸，即任意两点之间直线段都包含于立方体，故道路连通并因此连通。给任一点 $x$ 和任意相对开邻域 $O$，存在充分小的欧氏开球 $B(x,r)$ 使其与立方体的交包含于 $O$；该交是两个凸集的交，所以仍凸、道路连通且连通，还是含 $x$ 的相对开集。这证明局部连通。立方体带欧氏度量且非空，因此满足定理160.4的全部假设，可得到闭区间到立方体的连续满射。这里没有要求参数区间的几何维数与目标维数相同，也没有声称该满射单射或双 Lipschitz。

</div>

<div data-mb-solution="ch160-ex05-answer" data-mb-for="ch160-ex05">

**160.5** 第43章给出的正弦曲线闭包是非空紧连通度量空间，但不是道路连通空间。假如存在连续满射 $p:[0,1]\to X$，给任意两点 $x,y\in X$，选原像参数 $s,t$；区间中从 $s$ 到 $t$ 的直线参数道路经 $p$ 复合就是从 $x$ 到 $y$ 的连续道路。因此闭区间的连续满射像必道路连通，与该例性质矛盾，故这样的满射不存在。另一方面定理159.1仅要求非空紧度量，并不要求连通或道路连通等额外性质。因此该正弦曲线闭包仍是 Cantor 空间的连续满射像，这两个结论恰体现不同参数空间带来的结构要求。

</div>

## 第一百六十一章

<div data-mb-solution="ch161-ex01-answer" data-mb-for="ch161-ex01">

**161.1** 给长度 $n$ 的二进制串 $s=(s_1,\ldots,s_n)$，其柱集为 $[s]=\{\omega:\omega_i=s_i\ (1\le i\le n)\}$。它是有限多个坐标单点原像的交；因每个坐标空间离散，这些原像开闭，所以柱集开闭。任何积拓扑基本邻域只限制有限坐标，若最大的限制坐标为 $n$，固定给定点的前 $n$ 位便得到完全包含于原邻域的前缀柱集，所以它们构成基。对非空柱集，前 $n$ 位固定，但其余坐标可任意改变；例如依次只在某一个超过 $n$ 的位置取1，其余尾部取0，可得无穷多条不同序列。因此非空前缀柱集无穷大。

</div>

<div data-mb-solution="ch161-ex02-answer" data-mb-for="ch161-ex02">

**161.2** 初始是一块 $A$。每个非空开闭成员都不是单点（若是，那个点便是原空间孤立点），故可选出其中两个不同点。利用开闭基找到包含其一、避开另一且包含于该成员的开闭集，把该成员分成两个非空开闭块。这样成员总数恰增加一，已有的其余成员保持不变。重复四次后，成员数从一变为五，且仍是两两不交并覆盖 $A$ 的非空开闭划分。每一次产生的新成员仍为原空间非空开集，所以仍非单点，继续分裂所需的条件始终保持。

</div>

<div data-mb-solution="ch161-ex03-answer" data-mb-for="ch161-ex03">

**161.3** 因 $F$ 在紧度量 Cantor 空间中闭，所以它自身紧且可度量。原空间开闭基的所有限制 $U\cap F$ 构成 $F$ 的相对开闭基，故零维。题设 $F$ 非空且没有相对孤立点，因此满足定理161.3 的三个条件，同胚于整个 Cantor 空间。若取 $F=\{\omega\}$ 为单点闭子集，则它只有一个点，该点在 $F$ 中孤立，而 Cantor 空间无孤立点，甚至基数也不同，所以不能同胚。一般对于含孤立点的闭子集，正是孤立点性质在同胚下保持阻止这种同胚。

</div>

<div data-mb-solution="ch161-ex04-answer" data-mb-for="ch161-ex04">

**161.4** 有限离散和 $\coprod_{i=1}^m C$ 可视为 $\{1,\ldots,m\}\times C$，有限因子离散。每个分支为开闭子空间且同胚于 $C$，故整个空间作为有限个紧分支的并紧，且例如用分支内 Cantor 度量、分支间距离2定义相容度量。它有由每个分支内有限前缀柱集组成的开闭基，故零维。任意点的任一邻域在所属分支中含该点的相对开邻域；该分支无孤立点，因此邻域不可能为单点，整个空间无孤立点。$m\ge1$ 保证非空。应用定理161.3，得到整个有限离散和与 $C$ 同胚。

</div>

<div data-mb-solution="ch161-ex05-answer" data-mb-for="ch161-ex05">

**161.5** 定义 $g:C\times C\to C$，对 $a=(a_n),b=(b_n)$，令 $g(a,b)_{2n-1}=a_n$、$g(a,b)_{2n}=b_n$。给任意目标序列 $\omega$，取其奇数位序列 $a_n=\omega_{2n-1}$ 和偶数位序列 $b_n=\omega_{2n}$，得到唯一原像，所以 $g$ 双射，并给出逆映射。$g$ 的任意有限目标前缀只限制源两条序列的有限前缀，故其柱集原像开；而逆映射的任意有限源坐标约束也只限制目标序列的有限坐标，所以相应原像开。由积拓扑的基判据，两方向连续，因此是同胚。

</div>

## 第一百六十二章

<div data-mb-solution="ch162-ex01-answer" data-mb-for="ch162-ex01">

**162.1** 对 $x,y\in\mathcal N$，若 $x=y$，当然属于以 $x$ 为中心的任何正半径开球。若首次不同的坐标为 $m$，则 $d(x,y)=2^{-m}$，严格小于 $2^{-n}$ 恰等价于 $m>n$，即前 $n$ 位均与 $x$ 相同。因此
$$
B_d(x,2^{-n})=\{y:y_i=x_i\ (1\le i\le n)\}.
$$
右端是长度 $n$ 的柱集，为有限个坐标单点原像的交，故开闭。反过来围绕每点的任何前缀柱集都是某个上述半径的开球，因此这一超度量的拓扑与积拓扑精确相同，不能把严格半径的边界误包含首次在第 $n$ 位不同的序列。

</div>

<div data-mb-solution="ch162-ex02-answer" data-mb-for="ch162-ex02">

**162.2** 非空集 $A$ 在 $X$ 中开，故对其中任意一点 $a$，集合 $A$ 本身是其邻域。如果 $A$ 紧，就给 $a$ 提供紧邻域，与 $X$ 处处非局部紧矛盾，因此 $A$ 非紧。若 $A$ 存在某个相容的完全度量且在该度量下全有界，根据完全全有界度量空间紧致的定理，$A$ 会成为紧空间，而紧致性只依赖拓扑，不依赖相容度量的具体选择。这又矛盾。所以不存在使其同时完全和全有界的相容度量。它在所给 Polish 空间度量中作为闭子空间当然完全，因而该度量一定不全有界；这正是引理162.2挑选无限划分尺度的依据。

</div>

<div data-mb-solution="ch162-ex03-answer" data-mb-for="ch162-ex03">

**162.3** 定义 $h:A\to\mathcal N$ 为去掉开头两个坐标，即 $h(x)_n=x_{n+2}$。逆映射把 $y$ 送到序列 $(3,7,y_1,y_2,\ldots)$。双方显然互逆。因为有限前缀柱集在一方对应另一方的有限前缀条件，所以映射及逆都连续，得到同胚。对一般非空开闭子集，不必总能用单纯删除前缀表示。但其作为闭子空间完全、作为子空间零维且第二可数（进而可分度量），故仍为 Polish；作为原空间的开集，也不能含有任何相对紧邻域，否则那个紧集会给原空间中的点提供紧邻域。由定理162.3它仍同胚于整个 Baire 空间。

</div>

<div data-mb-solution="ch162-ex04-answer" data-mb-for="ch162-ex04">

**162.4** 对 $\mathbb N$ 使用离散度量（不同点距离1），对 Cantor 空间取通常的前缀完全度量，积取两者最大值。两个因子完全可分，有限积在最大值度量下完全可分，因此该积 Polish。离散单点与有限前缀柱集的积构成开闭基，故零维。它不紧，因为连续投影到无限离散 $\mathbb N$ 为满射，而 $\mathbb N$ 不紧。另一方面对每个 $(n,x)$，开集 $\{n\}\times C$ 是紧集且含这一点，故为紧邻域。所以空间处处局部紧，而 Baire 空间处处非局部紧。由于局部紧性为拓扑不变量，两空间不能同胚。这正指出不能把定理162.3的「处处非局部紧」弱化为「非紧」。

</div>

<div data-mb-solution="ch162-ex05-answer" data-mb-for="ch162-ex05">

**162.5** 对两个无限自然数序列 $a,b$，定义 $g(a,b)$ 的奇数位为 $g(a,b)_{2n-1}=a_n$，偶数位为 $g(a,b)_{2n}=b_n$。逆映射分别读出奇数位与偶数位，因此 $g$ 双射。任给一个目标柱集，只限制目标的有限前缀，这些约束转化为两源序列各自的有限前缀限制，因此原像为积空间开集。反方向任意两序列的有限前缀约束，在交错后对应目标的有限个指定坐标（未必全为前缀，但仍为积拓扑基本开集），所以逆映射也连续。由此直接构造同胚，且这个论证与自然数因子无限或有限无关，也适用于前章的二进制情形。

</div>

## 第一百六十三章

<div data-mb-solution="ch163-ex01-answer" data-mb-for="ch163-ex01">

**163.1** 这里 $F=\{0,1\}^{\mathbb N}$ 被看成 Baire 空间的子集。与 $F$ 相交的前缀柱集恰对应所有位都在 $\{0,1\}$ 中的有限串，所以 $T_F=\{0,1\}^{<\mathbb N}$。凡有某位大于1的序列，其包含该位的有限前缀柱集便避开 $F$，从而补集开，$F$ 闭。或者由 (163.1)，$F=[T_F]$，直接利用命题163.1。该树已修剪且每个节点有两个直接子节点，由定理163.2分支空间紧。其相对积拓扑恰为二点离散空间的可数积拓扑，所以 $F$ 正是标准 Cantor 空间的一个闭子空间模型，并与通常三分 Cantor 集同胚。

</div>

<div data-mb-solution="ch163-ex02-answer" data-mb-for="ch163-ex02">

**163.2** 取树 $T$ 包含空串、所有长度一的自然数串 $(k)$（$k\ge0$），以及所有有限长的全零串。显然这个集合对前缀封闭；根有所有自然数编号的直接子节点，故无限多。但若一个无限分支首位非零，则其长度二前缀不在 $T$，不可能。若首位为零，任何后续非零位也会产生不在 $T$ 的较长串。因此 $[T]$ 恰为全零无限序列组成的单点集，当然紧。未修剪节点正是那些非零的长度一串，它们没有直接子节点，不出现在任何无限分支中。若取 $T_{[T]}$，便只剩所有有限全零串及空串。这说明定理163.2的修剪条件不可去掉。

</div>

<div data-mb-solution="ch163-ex03-answer" data-mb-for="ch163-ex03">

**163.3** 对任意有限严格递增串 $s$，若非空，可在末位之后添加任意更大的自然数；若为空，可添加任意自然数。故每个节点都有直接子节点，树已修剪，事实上每个节点有无限多直接子节点。由定理163.2，分支空间非紧。对任意无限递增序列及其某个前缀，前缀后总有不同继承下一位的选择，并且每个选择可继续无限扩展，所以任何相对前缀柱集都含不同序列，故无孤立点。另外对任何相对柱集，其对应子树的每个节点仍有无限子节点，因此该柱集非紧。根据本章末节的局部紧性判据，没有点具有紧邻域，即处处非局部紧。

</div>

<div data-mb-solution="ch163-ex04-answer" data-mb-for="ch163-ex04">

**163.4** 若 $X$ 可数无限且每点孤立，则它具有离散拓扑；按任意一一枚举 $x_0,x_1,\ldots$，定义 $h(x_n)=(n,0,0,\ldots)$。这些序列组成子空间 $F$，其中每一点由固定首位的柱集单独分离，故 $F$ 也是离散空间，$h$ 为同胚。$F$ 在 Baire 空间中闭：若序列不属于 $F$，则它在首位之后有某个非零坐标，限制该坐标的开柱邻域即避开 $F$。若 $X$ 有限且非空（例如大小 $m$），取对应的 $0\le n<m$ 的有限个序列；它们仍离散且为闭集。这给出要求的闭子空间模型，并不需要所有零维 Polish 空间的复杂划分构造。

</div>

<div data-mb-solution="ch163-ex05-answer" data-mb-for="ch163-ex05">

**163.5** 由修剪性，根节点可延伸为无限分支，故 $[T]$ 非空；由每节点有限分支与定理163.2，它紧。作为 Baire 空间的子空间，它可度量，且继承开闭柱集基，因此零维。最后对任意分支 $x$ 和其有限前缀 $s$，节点 $s$ 至少有两个直接子节点，每个子节点由修剪性都可延伸为无限分支。因此相对柱集 $[T]\cap[s]$ 至少含两点。这对任意前缀成立，故 $x$ 不孤立。于是分支空间满足非空紧零维度量且无孤立点的全部条件，由定理161.3同胚于 Cantor 空间，而不要求每次分支数均恰为2。

</div>

## 第一百六十四章

<div data-mb-solution="ch164-ex01-answer" data-mb-for="ch164-ex01">

**164.1** 取所有有理数端点 $0<a<b<1$ 且满足 $b-a<\varepsilon$ 的开区间 $(a,b)$。有理数可数，因此这是一族至多可数的区间；对任意 $x\in(0,1)$，利用有理数稠密性，可以选择 $a<x<b$ 且使 $b-a<\varepsilon$，故这些区间覆盖整个 $U$。各区间在实线中闭包为 $[a,b]$，由于 $a>0,b<1$，闭包完整包含于 $U$，不含边界点0和1。又闭包直径为 $b-a<\varepsilon$，且每个区间非空，所以满足 (164.1) 的全部要求。

</div>

<div data-mb-solution="ch164-ex02-answer" data-mb-for="ch164-ex02">

**164.2** 固定无限序列 $x$。由 (164.2)，$\overline{U_{x|(n+1)}}\subseteq U_{x|n}\subseteq\overline{U_{x|n}}$，所以闭包列递减且非空，直径趋于零。完全度量中的嵌套闭集结论保证全交为唯一点 $y$。但不仅有 $y\in\overline{U_{x|n}}$，进一步由于它属于所有层闭包，尤其 $y\in\overline{U_{x|(n+1)}}$，由该闭包包含于前一级开集可推出 $y\in U_{x|n}$。对每个 $n$ 均成立。若只要求后一层开集包含于前一层开集而没有闭包余量，就不能推出极限点落在前一层开集内，这也是开满射构造中闭包条件的重要性。

</div>

<div data-mb-solution="ch164-ex03-answer" data-mb-for="ch164-ex03">

**164.3** 对首三位 $(3,4,7)$，分别模2得到 $(1,0,1)$，所以柱集的像包含于二进制前缀 $(1,0,1)$ 的柱集。反过来若任一目标序列此前缀为 $(1,0,1)$，可令源的首三位固定为 $(3,4,7)$，其余位直接选择相应目标的0或1，得到指定源柱集中的一个原像。因此像恰等于二进制前缀 $(1,0,1)$ 的整个柱集。对任意目标 $\omega=(\omega_n)$，其完整原像为
$$
q^{-1}(\{\omega\})=
\{x:x_n\in\{\omega_n+2k:k\in\mathbb N\}\text{ 对每个 }n\}.
$$
每个坐标投影都是无限离散集，故纤维不紧。

</div>

<div data-mb-solution="ch164-ex04-answer" data-mb-for="ch164-ex04">

**164.4** 设 $f:E\to B$ 为连续开满射。若 $A\subseteq B$ 开，按连续性定义，其原像 $f^{-1}(A)$ 开。反过来若 $f^{-1}(A)$ 开，利用开映射性可知 $f(f^{-1}(A))$ 开；由满射性，任何 $a\in A$ 至少有一个原像点，所以 $A=f(f^{-1}(A))$（另一包含对任意映射均成立）。故 $A$ 开。由此目标中的开集恰对应原像开，正是商映射的定义。两方向所用的性质分别为连续性以及开性加满射性；均不涉及纤维紧性，因而不必为此附加完美映射假设。

</div>

<div data-mb-solution="ch164-ex05-answer" data-mb-for="ch164-ex05">

**164.5** 假设 $f:\mathcal N\to X$ 为完美满射，其中 $X$ 非空紧度量。由第100章，连续闭映射且纤维紧时，任何紧集原像都紧；特别整个 $X$ 紧意味着 $\mathcal N=f^{-1}(X)$ 紧，矛盾。例如 Baire 空间的第一坐标投影满射到无限离散 $\mathbb N$，因此不可能紧。故不存在这种完美满射。另一方面非空紧度量空间本身是 Polish（紧度量空间完全可分），所以定理164.2保证存在从 $\mathcal N$ 到 $X$ 的连续开满射。后者不要求同时闭且纤维紧，因而完全不与上述不可能性结论冲突。

</div>

## 第一百六十五章

<div data-mb-solution="ch165-ex01-answer" data-mb-for="ch165-ex01">

**165.1** 对任意 $n\ge1$，因为 $K_n$ 非空且两函数的差恒为 $a$，所以 $p_{K_n}(f,g)=|a|$。代入 (165.3) 得
$$
\rho(f,g)=\sum_{n\ge1}2^{-n}\min(1,|a|)
=\min(1,|a|),
$$
其中 $\sum_{n\ge1}2^{-n}=1$。另一方面全局一致距离为 $\sup_{x\in\mathbb R}|a|=|a|$。故两者在 $0\le|a|\le1$ 时相等；若 $|a|>1$，则 $\rho(f,g)=1<|a|$。截断保证了紧开度量始终有限，并不要求它在数值上等于全局一致度量。

</div>

<div data-mb-solution="ch165-ex02-answer" data-mb-for="ch165-ex02">

**165.2** 由 $K_n\subseteq\operatorname{int}K_{n+1}\subseteq K_{n+1}$，得到 $\operatorname{int}K_n\subseteq \operatorname{int}K_{n+1}$。且对于任意 $x\in X$，由 $\bigcup_nK_n=X$ 选 $n$ 使 $x\in K_n$，则 $x\in\operatorname{int}K_{n+1}$，故内部族覆盖 $X$。现在给非空紧集 $K\subseteq X$，用这些递增开集覆盖它，紧性给有限子覆盖 $\operatorname{int} K_{n_1},\ldots,\operatorname{int} K_{n_m}$。令 $N=\max_j n_j$，递增性得 $K\subseteq\operatorname{int}K_N\subseteq K_N$。空集显然包含于任意一层，所以结论适用于所有紧集。

</div>

<div data-mb-solution="ch165-ex03-answer" data-mb-for="ch165-ex03">

**165.3** 固定任意正整数 $n$，有
$$
\sup_{|x|\le n}|f_m(x)|=\frac n m\longrightarrow0.
$$
因此函数列在每个穷竭区间上都一致趋于零，由定理165.2知紧开收敛。实际上代入 (165.3) 也可直接通过有限前项和几何尾项证明 $\rho(f_m,0)\to0$。另一方面对每个 $m$，在实线全体上 $\sup_x|x/m|=+\infty$，甚至取 $x=m$ 就有误差1。因此不存在给定误差 $1/2$ 时统一适用于所有 $x$ 的充分大编号，故不全局一致收敛到零。这还说明 (165.3) 不需要函数全局有界。

</div>

<div data-mb-solution="ch165-ex04-answer" data-mb-for="ch165-ex04">

**165.4** 若 $n<m$，因 $m,n$ 为整数，有 $x\le n\le m-1$ 对所有 $x\in[-n,n]$ 成立，于是 $|x-m|\ge1$，故 $f_m$ 在该区间恒为零，$p_{K_n}(f_m,0)=0$。若 $n\ge m$，点 $m$ 属于该区间，$f_m(m)=1$，又全函数值均在 $[0,1]$，故 $p_{K_n}(f_m,0)=1$。代入得
$$
\rho(f_m,0)=\sum_{n=m}^{\infty}2^{-n}=2^{1-m}.
$$
此值随 $m$ 趋于无穷而趋零，与局部一致收敛相符。但每个 $f_m$ 的全局一致范数仍为1，故两种收敛方式不同。

</div>

<div data-mb-solution="ch165-ex05-answer" data-mb-for="ch165-ex05">

**165.5** 若 $Y$ 不完全，存在 Cauchy 列 $(y_j)$ 在 $Y$ 中不收敛。定义常函数 $f_j:X\to Y$，$f_j(x)=y_j$，它们连续。因为所有 $K_n$ 非空，对任意 $i,j$，有 $p_{K_n}(f_i,f_j)=d(y_i,y_j)$，所以
$$
\rho(f_i,f_j)=\min(1,d(y_i,y_j)).
$$
由 $(y_j)$ 为 Cauchy 列，$(f_j)$ 也是关于 $\rho$ 的 Cauchy 列。若它收敛到某个连续函数 $f$，取任一固定点 $x\in X$，由于 $\{x\}$ 紧，定理165.2给 $d(y_j,f(x))\to0$，这意味着 $(y_j)$ 在 $Y$ 中收敛，矛盾。因此 $(C(X,Y),\rho)$ 非完全。这与定理165.3共同给出目标非空且定义域非空时的完备性等价。

</div>

## 第一百六十六章

<div data-mb-solution="ch166-ex01-answer" data-mb-for="ch166-ex01">

**166.1** 由 $\sin$ 的 Lipschitz 常数1，对任何正整数 $n$ 及实数 $x,y$，
$$
|\sin(x/n)-\sin(y/n)|\le |x-y|/n\le|x-y|.
$$
所以这族函数甚至有统一的 Lipschitz 常数1，因而等度连续。每个固定 $x$ 的取值均位于 $[-1,1]$，闭包为该紧集的闭子集，故逐点相对紧。对任意紧区间 $[-M,M]$，由 $|\sin t|\le|t|$ 有 $\sup_{|x|\le M}|\sin(x/n)|\le M/n\to0$。因此整列在每个固定紧区间上一致收敛到0，当然也按紧开拓扑收敛。这个直接估计给出比相对紧性更强的结论。

</div>

<div data-mb-solution="ch166-ex02-answer" data-mb-for="ch166-ex02">

**166.2** 对任意 $x,y$，有 $|g_n(x)-g_n(y)|=|(n+x)-(n+y)|=|x-y|$，故统一 Lipschitz，等度连续。可是任意固定 $x$ 的值集 $\{n+x:n\ge1\}$ 在实线中无界，不可能具有紧闭包。因此逐点相对紧性失败。若存在一个局部一致收敛到实值连续函数 $g$ 的子列 $(g_{n_j})$，取紧单点 $\{0\}$，得 $g_{n_j}(0)=n_j\to g(0)$。严格递增的自然数指标趋向无穷，不可能收敛为实数，矛盾。故不存在这种局部一致收敛子列。

</div>

<div data-mb-solution="ch166-ex03-answer" data-mb-for="ch166-ex03">

**166.3** 对任意 $f\in\mathcal A$，$|f(y)-f(x)|\le|y-x|$，因此全族等度连续；又 $f(0)=0$ 给 $|f(x)|\le|x|$，所以每一点的值集包含于紧区间 $[-|x|,|x|]$，具有紧闭包。由定理166.2，$\mathcal A$ 在紧开拓扑中相对紧。还需证明它闭。若 $f_j\in\mathcal A$ 在 $\rho$ 中收敛到 $f$，则紧单点上的收敛给 $f(0)=0$，且对任意 $x,y$，逐点取极限于不等式 $|f_j(x)-f_j(y)|\le|x-y|$，得到 $|f(x)-f(y)|\le|x-y|$。故 $f\in\mathcal A$，所以 $\mathcal A$ 度量闭并相对紧，因而紧。族中包含 $f(x)=x$ 等无界函数，因此不属于通常只由全局有界连续函数构成的空间，无需全局一致范数。

</div>

<div data-mb-solution="ch166-ex04-answer" data-mb-for="ch166-ex04">

**166.4** 对非负数 $a,b$，有
$$
\left|\frac1{1+a}-\frac1{1+b}\right|
=\frac{|a-b|}{(1+a)(1+b)}\le|a-b|.
$$
取 $a=|x-n|,b=|y-n|$，反三角不等式给 $|f_n(x)-f_n(y)|\le|x-y|$，故统一 Lipschitz。所有函数值位于 $(0,1]$，逐点相对紧。固定 $[-M,M]$，当 $n>M$ 时，$|x-n|\ge n-M$，故 $\sup_{|x|\le M} f_n(x)\le1/(1+n-M)\to0$，因此局部一致趋零。但 $f_n(n)=1$，全局上确界恒为1，所以不全局一致趋零。这也与局部 Arzelà–Ascoli 的要求一致。

</div>

<div data-mb-solution="ch166-ex05-answer" data-mb-for="ch166-ex05">

**166.5** 因第 $n+1$ 层指标序列是第 $n$ 层的子列，其第 $n+1$ 个成员在第 $n$ 层中的位置至少为 $n+1$，故 $j^{(n+1)}_{n+1}\ge j^{(n)}_{n+1}>j^{(n)}_n$。因此 $k_{n+1}>k_n$。固定 $N$，若 $n\ge N$，由反复的子列包含关系可知第 $n$ 层的每个指标都是第 $N$ 层成员，特别 $k_n$ 是其中之一。因 $(k_n)$ 严格递增，这些最终指标在第 $N$ 层的编号也严格增大。因此对角列从第 $N$ 项起确为该层子列的一个子列，而一致收敛的任意子列仍一致收敛到同一极限，故二者在 $K_N$ 上极限相同。

</div>

## 第一百六十七章

<div data-mb-solution="ch167-ex01-answer" data-mb-for="ch167-ex01">

**167.1** 有理数可数，故所有形如 $(a,b)$ 且 $a,b\in\mathbb Q,a<b$ 的开区间组成可数族。任取 $x\in O$（$O$ 开），存在 $r>0$ 使 $(x-r,x+r)\subseteq O$。利用有理数稠密性，选有理数 $a,b$ 满足 $x-r<a<x<b<x+r$，于是 $x\in(a,b)$，且其闭包 $[a,b]\subseteq(x-r,x+r)\subseteq O$。该闭区间紧（Heine–Borel 定理）。所以这一族既为可数开基，又具有任意点邻域内的紧闭包缩小性质。

</div>

<div data-mb-solution="ch167-ex02-answer" data-mb-for="ch167-ex02">

**167.2** 引理167.1提供可数开基 $(B_i)$，所有 $\overline{B_i}$ 紧。由于基成员覆盖全空间，$X=\bigcup_i B_i$，从而也等于 $\bigcup_i\overline{B_i}$，右边为至多可数个紧集的并。因此 $X$ 为 σ 紧空间。再结合题设 $X$ 局部紧 Hausdorff，满足第129章紧穷竭存在性的假设，可选递增非空紧集 $K_n$ 满足 $K_n\subseteq\operatorname{int}K_{n+1}$、并为整个空间（若空间空则函数空间情形平凡）。因此第165章可据此构造紧开度量，而无需为 $X$ 额外假定 σ 紧性。

</div>

<div data-mb-solution="ch167-ex03-answer" data-mb-for="ch167-ex03">

**167.3** 取有理端点开基成员 $B=(-1/2,3/2)$，其紧闭包 $L=[-1/2,3/2]$ 包含 $K=[0,1]$。取目标有理开区间 $V=(-1/2,1/2)\subseteq U=(-1,1)$。于是 $[L,V]$ 是所要求的一个紧开子基邻域，且其中包含零函数，因为其在 $L$ 上的值恒为0，属于 $V$。若函数 $g$ 属于 $[L,V]$，则 $g(K)\subseteq g(L)\subseteq V\subseteq U$，所以 $[L,V]\subseteq[K,U]$。这个构造仅需一个源基成员闭包与一个目标有理基本开集。

</div>

<div data-mb-solution="ch167-ex04-answer" data-mb-for="ch167-ex04">

**167.4** 取断点 $q_i=i/m$，其中 $-m\le i\le m$，令 $g(q_i)=q_i^2$，均为有理数，并在相邻断点之间线性插值、外侧延伸为相应常值。若 $x=(1-t)a+tb$（$a,b$ 为相邻断点，$t\in[0,1]$），则
$$
g(x)-x^2=(1-t)a^2+tb^2-((1-t)a+tb)^2=t(1-t)(b-a)^2.
$$
因为 $0\le t(1-t)\le1/4$，且 $b-a=1/m$，所以 $0\le g(x)-x^2\le1/(4m^2)$。每个小区间的中点 $t=1/2$ 达到这一上界。因此在 $[-1,1]$ 上的一致最大误差恰为 $1/(4m^2)$，随 $m\to\infty$ 趋零，得到所需有理分段近似。

</div>

<div data-mb-solution="ch167-ex05-answer" data-mb-for="ch167-ex05">

**167.5** 因 $D$ 离散，任意二值函数均连续，且 $D$ 的每个紧子集必有限，所以紧开拓扑等于 $2^D$ 的积拓扑。反设某个函数 $f$ 有可数邻域基 $(U_n)$。每个 $U_n$ 包含一个固定有限坐标集合 $F_n\subset D$ 上取值等于 $f$ 的基本柱集 $W_n$，且 $f\in W_n\subseteq U_n$。令 $F=\bigcup_nF_n$，它可数，故可选 $d_0\in D\setminus F$。定义开邻域 $V=\{g:g(d_0)=f(d_0)\}$。对每个 $n$，只翻转 $f$ 在 $d_0$ 的取值所得函数仍满足 $W_n$ 的全部有限坐标约束，但不属于 $V$。因此各 $W_n$ 均不包含于 $V$，从而 $U_n$ 也不可能包含于 $V$。这与邻域基定义矛盾。所以空间不第一可数。

</div>

## 第一百六十八章

<div data-mb-solution="ch168-ex01-answer" data-mb-for="ch168-ex01">

**168.1** 对任意紧集 $K\subseteq X$ 及开集 $U\subseteq Z$，前复合映射 $g^*:f\mapsto f\circ g$ 的原像为
$$
(g^*)^{-1}([K,U])
=\{f:(f\circ g)(K)\subseteq U\}
=[g(K),U].
$$
因为 $g$ 连续，$g(K)$ 是 $Y$ 中紧集（连续像保持紧性），所以这个集合是 $C_k(Y,Z)$ 的紧开子基开集。因此前复合连续。证明只使用连续映射保持紧集的像紧，无需将闭集映为闭集，也不要求 $g$ 的像覆盖整个 $Y$，所以闭映射性和满射性在这里均不是额外前提。

</div>

<div data-mb-solution="ch168-ex02-answer" data-mb-for="ch168-ex02">

**168.2** 后复合映射为 $f_*:g\mapsto f\circ g$，其中 $f(z)=z^2$。目标开集 $U=(-1,4)$ 的原像是
$$
f^{-1}(U)=\{z:-1<z^2<4\}=(-2,2),
$$
因为下界 $-1$ 对所有实数平方均自动满足，而上界要求 $|z|<2$。因此
$$
f_*^{-1}([K,(-1,4)])=[K,(-2,2)],
$$
这是 $C_k(\mathbb R,\mathbb R)$ 的紧开子基开集。对任意其他紧开子基同样使用 $(f_*)^{-1}([K,U])=[K,f^{-1}(U)]$，平方函数连续使 $f^{-1}(U)$ 总开，故后复合连续。

</div>

<div data-mb-solution="ch168-ex03-answer" data-mb-for="ch168-ex03">

**168.3** 令 $K=[-1,1]$、$V=(-3/2,3/2)$、$L=[-3/2,3/2]$ 与 $U=(-2,2)$。因为 $K\subseteq V\subseteq L\subseteq U$，在 $f,g$ 恒等时有 $f(L)\subseteq U$、$g(K)\subseteq V$，所以
$$
(f,g)\in [L,U]\times[K,V].
$$
这是乘积紧开邻域。对其中任意一对 $(f',g')$，有 $g'(K)\subseteq V\subseteq L$，同时 $f'(L)\subseteq U$，所以 $(f'\circ g')(K)\subseteq U$。由此该整个邻域包含于目标子基的复合原像中，正是定理168.2在具体区间上的构造。

</div>

<div data-mb-solution="ch168-ex04-answer" data-mb-for="ch168-ex04">

**168.4** 点 $q=1/3$ 到 $K$ 中三个点的距离依次为 $1/3,1/6,2/3$，故 $d(q,K)=1/6$。取
$$
g(y)=6\min\{|y|,|y-1/2|,|y-1|\},
\qquad y\in\mathbb Q.
$$
有限个连续函数的最小值连续，所以 $g$ 连续（这也就是距离到有限集再除以 $1/6$）。在 $K$ 的任一点，其中一个绝对值为零，故 $g$ 为0。在 $q=1/3$，最小值为 $1/6$，所以 $g(q)=1$。这一具体函数在指定的有限紧集上完全不改变零函数的取值，却在其外的给定点产生单位误差。

</div>

<div data-mb-solution="ch168-ex05-answer" data-mb-for="ch168-ex05">

**168.5** 令 $T=C_k(X,\mathbb R)\times C_k(X,\mathbb R)$。由于 $X$ 局部紧 Hausdorff，求值映射连续，所以从 $T\times X$ 到 $\mathbb R^2$ 的映射 $((f,g),x)\mapsto(f(x),g(x))$ 连续（两坐标分别是相应投影与求值的复合）。再与连续的实数乘法 $\mathbb R^2\to\mathbb R$ 复合，得到连续函数 $F((f,g),x)=f(x)g(x)$。利用第168.3节的连续参数化正向结论，映射 $\widehat F:T\to C_k(X,\mathbb R)$、$\widehat F(f,g)(x)=f(x)g(x)$ 连续。它正是所需的逐点乘法映射。该论证并没有要求每个函数在整个 $X$ 上有界，因为紧开拓扑使用紧集上的局部控制。

</div>

## 第一百六十九章

<div data-mb-solution="ch169-ex01-answer" data-mb-for="ch169-ex01">

**169.1** 若 $f$ 为 $L$-Lipschitz，则对任意 $t\ge0$，所有满足 $d(x,y)\le t$ 的点对都满足 $d(f(x),f(y))\le Lt$，故 $\omega_f(t)\le Lt$。代入 (169.1) 得
$$
D(f'\circ g',f\circ g)\le D(f',f)+L D(g',g).
$$
在该估计的证明中，第一项由 $f'$ 与 $f$ 在相同点 $g'(x)$ 的取值差界控制，第二项则仅将 $f$ 作用于 $g'(x),g(x)$ 两点；其原距离受 $D(g',g)$ 控制。因此只需要固定的外映射 $f$ 的 Lipschitz 常数，不需要 $g'$ 具有某个共同的 Lipschitz 界。

</div>

<div data-mb-solution="ch169-ex02-answer" data-mb-for="ch169-ex02">

**169.2** 给任意 $y\in X$，取 $x=h'^{-1}(y)$，于是 $y=h'(x)$。由 $h^{-1}$ 的 Lipschitz 界，
$$
\begin{aligned}
d(h'^{-1}(y),h^{-1}(y))
&=d(h^{-1}(h(x)),h^{-1}(h'(x)))\\
&\le M d(h(x),h'(x))\\
&\le M D(h',h).
\end{aligned}
$$
取全部 $y$ 上的最大值得 $D(h'^{-1},h^{-1})\le M D(h',h)$。这对任意同胚 $h'$ 都成立，只要求它存在逆以定义 $h'^{-1}(y)$，并没有对其连续模或逆的 Lipschitz 常数作额外限制。

</div>

<div data-mb-solution="ch169-ex03-answer" data-mb-for="ch169-ex03">

**169.3** 计算 $h_n(x)-h(x)=(x-h(x))/n$。若 $0\le x\le1/2$，$x-h(x)=x$，最大值为 $1/2$；若 $1/2\le x\le1$，$x-h(x)=x-(2x-1)=1-x$，最大值同样为 $1/2$。其差始终非负，故
$$
D(h_n,h)=\max_{x\in[0,1]}|h_n(x)-h(x)|=1/(2n).
$$
因此一致极限为 $h$。但 $h$ 在 $[0,1/2]$ 整段恒为0，故失去单射性，尽管它仍连续且满射，却不再具有逆映射，所以不属于同胚群。

</div>

<div data-mb-solution="ch169-ex04-answer" data-mb-for="ch169-ex04">

**169.4** 对 $0\le x\le1/2$，有 $h_n(x)=x/n$，因此当 $t=1/(4n)$ 时，$h_n^{-1}(t)=nt=1/4$，位于第一分段内部。对 $h_{2n}$，在同一分段有 $h_{2n}(x)=x/(2n)$，其在 $1/2$ 处的值正为 $1/(4n)$，所以 $h_{2n}^{-1}(t)=1/2$。由此
$$
D(h_n^{-1},h_{2n}^{-1})
\ge |h_n^{-1}(t)-h_{2n}^{-1}(t)|
=1/4 .
$$
这对每个正整数 $n$ 都成立。即使两原映射已经关于一致距离越来越接近，它们的逆在适当趋向零的参数点仍然相差固定正量，故逆映射列并非一致 Cauchy。

</div>

<div data-mb-solution="ch169-ex05-answer" data-mb-for="ch169-ex05">

**169.5** 固定 $(h_0,x_0)$，给 $\varepsilon>0$。由 $h_0$ 在 $x_0$ 处连续，存在 $\delta>0$ 使 $d(x,x_0)<\delta$ 时 $d(h_0(x),h_0(x_0))<\varepsilon/2$。对任意满足 $D(h,h_0)<\varepsilon/2$ 且 $d(x,x_0)<\delta$ 的一对，有
$$
d(h(x),h_0(x_0))
\le d(h(x),h_0(x))+d(h_0(x),h_0(x_0))
<\varepsilon.
$$
因此作用在固定点连续，而该点任意，故联合连续。也可由 $X$ 紧 Hausdorff 因而局部紧 Hausdorff，使用第168章求值连续性后限制到同胚子群。

</div>

## 第一百七十章

<div data-mb-solution="ch170-ex01-answer" data-mb-for="ch170-ex01">

**170.1** 在非负自然数集 $\mathbb N$ 上取离散度量 $d(m,n)$，当 $m=n$ 时为0，否则为1。映射 $f(n)=n+1$ 是单射，所以对任意两点，它们相等当且仅当像相等，进而 $d(f(m),f(n))=d(m,n)$。然而 $0$ 不属于像，因此 $f$ 不满射。由于 $\mathbb N$ 的单点开覆盖无有限子覆盖，这一度量空间不紧。命题170.1需要紧性排除迭代点列的无限正距离分离；在这里迭代点列 $0,1,2,\ldots$ 正好两两距离1，且没有任何收敛子列，所以不会产生矛盾。

</div>

<div data-mb-solution="ch170-ex02-answer" data-mb-for="ch170-ex02">

**170.2** 一致收敛意味着逐点收敛。因此任给 $x,y\in X$，由距离函数连续，
$$
d(f(x),f(y))=\lim_{j\to\infty}d(f_j(x),f_j(y))=\lim_{j\to\infty}d(x,y)=d(x,y).
$$
所以 $f$ 保持距离，必为连续单射，即等距自嵌入。此处不能只由单射自嵌入推出满射，因为一般非紧空间有反例；但题设 $X$ 紧，命题170.1证明了紧度量空间上的每个等距自嵌入都是满射。因此 $f$ 属于 $\operatorname{Isom}(X)$。由于一致距离拓扑为度量拓扑，该论证还说明等距群在连续自映射空间中闭。

</div>

<div data-mb-solution="ch170-ex03-answer" data-mb-for="ch170-ex03">

**170.3** 通常单位区间中唯一距离为1的无序点对是 $\{0,1\}$。所以任意等距变换 $f$ 必有 $\{f(0),f(1)\}=\{0,1\}$。若 $f(0)=0$，则 $f(x)\in[0,1]$ 且 $d(f(x),0)=d(x,0)=x$，故 $f(x)=x$。若 $f(0)=1$，则 $1-f(x)=|f(x)-1|=x$，故 $f(x)=1-x$。这两种变换都确为等距满射，故群恰由两元组成。其一致距离为
$$
D(\mathrm{id},r)=\max_{x\in[0,1]}|x-(1-x)|=\max_{x\in[0,1]}|2x-1|=1,
$$
在端点处取得，其中 $r(x)=1-x$。

</div>

<div data-mb-solution="ch170-ex04-answer" data-mb-for="ch170-ex04">

**170.4** 记 $M=\max_{p\in P}d(f(p),g(p))$。由于网有限且每个网点的值差严格小于 $\varepsilon/4$，有 $M<\varepsilon/4$。取引理170.4的网半径 $\delta=\varepsilon/4$，得
$$
D(f,g)\le2\delta+M<\varepsilon/2+\varepsilon/4=3\varepsilon/4<\varepsilon.
$$
其中两项 $\delta$ 分别来自将任意点靠近网点时 $f$ 的距离变化、$g$ 的距离变化，二者因为等距性均等于原空间中的距离；最后一项 $M$ 则是有限网点上已给的近似误差。因此有限数据确实能产生全空间的一致误差界。

</div>

<div data-mb-solution="ch170-ex05-answer" data-mb-for="ch170-ex05">

**170.5** 每个反射轨道 $\{x,1-x\}$ 恰有一个代表元 $a=\min(x,1-x)$ 位于 $[0,1/2]$（在 $1/2$ 处两代表重合），因此可把轨道坐标记为 $a$。对两个坐标 $a,b\in[0,1/2]$，由第156章紧等距群的商距离公式，
$$
\rho([a],[b])=\min\{|a-b|,|a-(1-b)|\}.
$$
由于 $a+b\le1$，第二项等于 $1-a-b$。若 $a\ge b$，则 $1-a-b-(a-b)=1-2a\ge0$；若 $a<b$，同理差为 $1-2b\ge0$。所以最小值就是 $|a-b|$。轨道坐标给到 $[0,1/2]$ 的等距双射，从而与通常拓扑同胚。

</div>

## 第一百七十一章

<div data-mb-solution="ch171-ex01-answer" data-mb-for="ch171-ex01">

**171.1** 对任意 $z\in X$，有 $z\in q^{-1}(q(A))$ 当且仅当存在 $a\in A$ 使 $q(z)=q(a)$，即 $z$ 与 $a$ 位于同一轨道。这等价于存在 $g\in G$ 使 $z=ga$，即 $z\in GA$，故饱和公式成立。若 $U$ 开，则对每个 $g$，映射 $x\mapsto gx$ 为同胚，所以 $gU$ 开；于是 $GU$ 为开集之并而开。从饱和公式得 $q^{-1}(q(U))=GU$ 开，按商拓扑的定义可推出 $q(U)$ 开。因此轨道商映射开放，论证不需要任何有限或紧性条件。

</div>

<div data-mb-solution="ch171-ex02-answer" data-mb-for="ch171-ex02">

**171.2** 两元离散群 $\{1,-1\}$ 有限且紧，乘法反射作用于实线连续。由定理171.2，轨道商 $q:\mathbb R\to\mathbb R/G$ 是开完美映射。轨道为 $\{x,-x\}$，故 $F(Gx)=|x|$ 定义了轨道商到 $[0,\infty)$ 的双射。因为 $|x|$ 连续且在轨道上常值，由商拓扑得 $F$ 连续。此外 $F(q(U))=|U|$，对任意实线开集 $U$，绝对值像 $|U|$ 在非负实线中相对开：对于 $a=|u|$ 且 $u\in U$，若 $u\ne0$，在 $U$ 内取以 $u$ 为中心且不穿过零的小开区间，其像为含 $a$ 的开区间；若 $u=0$，取 $U$ 内的 $(-r,r)$，它的像 $[0,r)$ 是含零的相对开邻域。因此 $F$ 把每个形如 $q(U)$ 的开集送成开集；商拓扑与满射性保证所有目标开集都可以这样表示，故 $F$ 开。连续开双射为同胚。于是原轨道商映射在该同胚下正是通常的绝对值映射。

</div>

<div data-mb-solution="ch171-ex03-answer" data-mb-for="ch171-ex03">

**171.3** 对任意 $x\in X$，轨道 $Gx$ 为紧空间 $G$ 在连续映射 $g\mapsto gx$ 下的像，所以紧；由于 $X$ Hausdorff，紧子集闭，故该轨道闭。商空间中点 $q(x)$ 的单点原像正是 $Gx$，而商拓扑中一个集合闭当且仅当其完整原像闭，故每个商单点闭，得到 $T_1$。但 $T_1$ 只断言单点闭，并不保证两个不同点具有不交开邻域。要获得 Hausdorff 性，需要如定理171.3那样同时分开两条紧轨道，并利用闭映射稳定整个纤维的开邻域，才能建立两个目标开邻域互不相交。

</div>

<div data-mb-solution="ch171-ex04-answer" data-mb-for="ch171-ex04">

**171.4** 由定理171.2，$q:X\to X/G$ 为完美映射。又 $X$ Hausdorff，由定理171.3知底空间也 Hausdorff。定理153.4给局部紧性沿完美映射双向传递，故 $X/G$ 局部紧；命题153.3给 σ 紧性传递，故它 σ 紧。最后由定理131.2，局部紧 Hausdorff 且 σ 紧的空间仿紧，因此这里的商空间仿紧。故 $X/G$ 仿紧。这个证明不要求群或作用空间具有第二可数性。

</div>

<div data-mb-solution="ch171-ex05-answer" data-mb-for="ch171-ex05">

**171.5** 原点经过任何旋转仍为原点，因此稳定子是整个 $SO(2)$，轨道只有原点，陪集空间 $SO(2)/SO(2)$ 为单点。若向量 $x\ne0$，平面中固定该向量的旋转角必须是 $2\pi$ 的整数倍，因此稳定子只有单位元。所有旋转像恰形成以原点为中心、半径 $\|x\|$ 的圆周：旋转保持长度，反过来平面中任意同长度的非零向量可通过某次旋转得到。因此由定理171.4，这一轨道同胚于 $SO(2)/\{e\}$，即 $SO(2)$ 本身，其拓扑为圆周。两个轨道的差别来自稳定子大小，而不仅是点的位置。

</div>

## 第一百七十二章

<div data-mb-solution="ch172-ex01-answer" data-mb-for="ch172-ex01">

**172.1** 对任意 $g\in G$ 和 $x,y,z\in X$，原度量的三角不等式给
$$
d(gx,gz)\le d(gx,gy)+d(gy,gz)
\le d_G(x,y)+d_G(y,z).
$$
右端与 $g$ 无关，对 $g$ 取最大值得 $d_G(x,z)\le d_G(x,y)+d_G(y,z)$。若每个群元素都保持原度量，则对任意 $g$，$d(gx,gy)=d(x,y)$，所以所取最大值其实是一个常数，直接得 $d_G(x,y)=d(x,y)$。因此该构造只在原度量未必不变时增加距离，在已经群不变的度量上不会引入额外改动。

</div>

<div data-mb-solution="ch172-ex02-answer" data-mb-for="ch172-ex02">

**172.2** 直接代入得
$$
h(h(t))=\frac{1-\frac{1-t}{1+t}}{1+\frac{1-t}{1+t}}
=\frac{2t/(1+t)}{2/(1+t)}=t.
$$
所以 $h$ 为阶二的变换。又 $h(0)=1$、$h(1/2)=1/3$，故
$$
d_G(0,1/2)=\max(1/2,2/3)=2/3.
$$
另一方面 $h(1)=0$、$h(1/3)=1/2$，所以
$$
d_G(1,1/3)=\max(2/3,1/2)=2/3.
$$
两距离相等是因为后一对点由前一对同时应用 $h$ 得到，而 $d_G$ 对该群作用不变。这在具体计算中验证了 (172.2)。

</div>

<div data-mb-solution="ch172-ex03-answer" data-mb-for="ch172-ex03">

**172.3** 给 $d_G$-Cauchy 列 $(x_n)$。对于任意误差 $\varepsilon>0$，当 $n,m$ 足够大，有 $d_G(x_n,x_m)<\varepsilon$；由于 $d\le d_G$，也得到 $d(x_n,x_m)<\varepsilon$，因此它是 $d$-Cauchy 列。原度量完全，故存在 $x$ 满足 $d(x_n,x)\to0$。这一步仅说明在原拓扑中收敛；要得到 $d_G$ 收敛，还须使用两度量相容，即诱导同一拓扑。每个含 $x$ 的 $d_G$ 开球在原拓扑中也是邻域，原收敛使序列最终进入它，所以 $d_G(x_n,x)\to0$。故 $(X,d_G)$ 完全。

</div>

<div data-mb-solution="ch172-ex04-answer" data-mb-for="ch172-ex04">

**172.4** 先由定理172.1得到相容不变度量，再由紧群轨道商的度量公式取 $\rho(Gx_n,Gx)=\min_{g\in G}d_G(x,gx_n)$。若轨道序列收敛到 $Gx$，由 $\rho$ 的相容性，各最小值趋零。对每个 $n$，紧性使连续函数 $g\mapsto d_G(x,gx_n)$ 在 $G$ 上达到最小值，可选择达到该值的 $g_n$，故 $d_G(x,g_nx_n)\to0$，即 $g_nx_n\to x$。反向若存在如此群元素序列，则
$$
0\le\rho(Gx_n,Gx)\le d_G(x,g_nx_n)\to0,
$$
由相容性得轨道收敛。两方向分别用最小值达到与最小值不大于指定值，且每个 $n$ 的群元素允许不同。

</div>

<div data-mb-solution="ch172-ex05-answer" data-mb-for="ch172-ex05">

**172.5** 原空间可度量，选择相容度量 $d$ 并应用定理172.1构造不变相容度量 $d_G$。紧群轨道商为开完美映射（定理171.2），由第156章的 Hausdorff 纤维距离构造，得到轨道商的相容度量，故它可度量。若 $D$ 是原空间的可数稠密集，任意非空商开集的原像非空开（商映射连续且满），所以它与 $D$ 相交，因而该商开集与 $q(D)$ 相交。故 $q(D)$ 可数稠密，商可分。若 $X$ Polish，可先选择完全可分相容度量，并由命题172.2 保证 $d_G$ 完全；继而用第156章完备性定理得到商度量完全。因此商是完全可分可度量空间，即 Polish。

</div>

## 第一百七十三章

<div data-mb-solution="ch173-ex01-answer" data-mb-for="ch173-ex01">

**173.1** 设嵌入为 $j:X\to K$。由于连续像保持紧性，$j(X)$ 在 $K$ 中紧；而 $K$ Hausdorff，所以 $j(X)$ 在 $K$ 中闭。又由假设 $j(X)$ 稠密，因此
$$
K=\overline{j(X)}^K=j(X).
$$
将 $X$ 与嵌入像识别，便得到 $X=K$。所以紧 Hausdorff 空间不存在添加新余部点的 Hausdorff 稠密紧化，紧化分类只有自身这一个等价类。本章规定 $X$ 非紧，是为了保证余部非空，从而能真正讨论合并边界点的现象。

</div>

<div data-mb-solution="ch173-ex02-answer" data-mb-for="ch173-ex02">

**173.2** 双端紧化的两个端点组成有限闭余部 $R=\{-\infty,+\infty\}$。取闭等价关系 $E_R=R\times R$，它把两个端点识别为同一个新点，由定理173.2所得商是实直线的紧 Hausdorff 紧化。其余部只有一个点，所以由第9章一点紧化的唯一性，这个商与 $\mathbb R^+$ 在保持实直线的意义下同胚。更直接地，新点的开邻域的逆像在双端紧化中包含两个端点，因此其补是实直线中的紧闭子集；反向每个实直线中的紧集也给出两端点的共同开邻域。这就是一点紧化的邻域条件。

</div>

<div data-mb-solution="ch173-ex03-answer" data-mb-for="ch173-ex03">

**173.3** 在余部 $R$ 上定义
$$
E_R=\Delta_R\cup(C_1\times C_1)\cup(C_2\times C_2).
$$
对角线闭；两个 $C_i$ 闭，所以各自的积也闭，有限并仍闭。因 $C_1,C_2$ 不交，该关系的等价类恰为 $C_1,C_2$ 以及其他点的单点类，所以是等价关系，不会因传递闭包意外合并两组。定理173.2表明将这关系连同原空间各点的单点关系用于商，目标紧 Hausdorff，原空间则以原拓扑稠密开嵌入。这正是题意的同时但分别合并。

</div>

<div data-mb-solution="ch173-ex04-answer" data-mb-for="ch173-ex04">

**173.4** 对任一闭集 $F\subseteq K$，商像的逆像 $q^{-1}(q(F))$ 正好为等价类饱和集 $E[F]$。由于 $E$ 闭且 $K$ 紧，$E\cap(K\times F)$ 为紧集，投影到第一坐标的像 $E[F]$ 紧，故在 Hausdorff 空间 $K$ 中闭。商拓扑定义给出集合 $q(F)$ 闭当且仅当 $q^{-1}(q(F))$ 闭，故 $q(F)$ 闭。于是商映射为闭映射。也可在已知商 Hausdorff 后直接用紧集的连续像紧且闭，但饱和集方法说明了闭关系如何产生这一性质。

</div>

<div data-mb-solution="ch173-ex05-answer" data-mb-for="ch173-ex05">

**173.5** 三点集合的划分有三类：全部保持单点（1种），恰将一对点合并而第三点保留（$\binom32=3$ 种），将全部三个点合并（1种）。总计 $1+3+1=5$ 个等价关系。有限 Hausdorff 子空间离散，故其平方仍为有限离散空间，每一个关系图都是闭集。由定理173.2，五种关系均得到紧化；如果两个商紧化保持 $X$ 同胚，则将同胚与商映射复合，在稠密 $X$ 上和另一个商映射一致，因目标 Hausdorff 而处处一致，从而纤维划分相同。因此这五种关系对应五个不同的紧化等价类。

</div>

## 第一百七十四章

<div data-mb-solution="ch174-ex01-answer" data-mb-for="ch174-ex01">

**174.1** 因 $K\le L$ 且 $L\le L$，$L$ 为上界。任意共同上界 $U$ 都必须满足 $L\le U$，故 $L$ 是最小上界，即 $K\vee L=L$。类似地，$K\le K$ 与 $K\le L$ 说明 $K$ 是下界，任意共同下界 $V$ 都满足 $V\le K$，故 $K\wedge L=K$。这些等式是在偏序集合的元素（保持 $X$ 的紧化同胚类）之间成立的：不同具体空间模型可有不同底集，但若两者的偏序关系双向成立，便由保持 $X$ 的互逆连续映射得到同胚。

</div>

<div data-mb-solution="ch174-ex02-answer" data-mb-for="ch174-ex02">

**174.2** 将 $\mathbb N$ 分成偶数集合 $D_0$ 和奇数集合 $D_1$，二者都无限离散。分别取一点紧化 $D_0^+,D_1^+$，记两个无穷点 $\infty_0,\infty_1$。有限不交并 $K=D_0^+\sqcup D_1^+$ 紧 Hausdorff，且两个原集合合并后就是嵌入其中的稠密离散 $\mathbb N$。余部恰为两个点。通过合并两个无穷点，定理173.2给出保持 $\mathbb N$ 的满射 $K\to\mathbb N^+$，故 $\mathbb N^+\le K$。两者不可能保持 $\mathbb N$ 同胚，因为余部的基数不同（一点与两点）。因此这一不等式严格成立。

</div>

<div data-mb-solution="ch174-ex03-answer" data-mb-for="ch174-ex03">

**174.3** 记两个商映射为 $q_{\mathcal P}$、$q_{\mathcal Q}$。它们只在余部上合并点，故对 $x\in X$，$q_{\mathcal P}(x)$ 属于原空间的像，而对余部 $z$，$q_{\mathcal P}(z)$ 为余部商点，二者不同；第二个商同理。四个余部点的双标签分别为 $(ab,ac),(ab,bd),(cd,ac),(cd,bd)$，彼此不同。原空间中的不同点在每个坐标也都不同。因此 $q=(q_{\mathcal P},q_{\mathcal Q})$ 是从紧 $K$ 到 Hausdorff 积空间的连续单射，故为到闭像的同胚。因 $X$ 稠密，$q(K)$ 恰为 $q(X)$ 的闭包，正是定理174.1构造的上确界。所以四点紧化 $K$ 是两者的上确界。

</div>

<div data-mb-solution="ch174-ex04-answer" data-mb-for="ch174-ex04">

**174.4** 记从 $K$ 到 $L_i$ 的商映射为 $q_i$。在第一商中只有 $a,b$ 被识别，在第二商中只有 $b,c$ 被识别。因此没有两个不同余部点在两个商中同时重合，原空间点也始终独立。故 $(q_1,q_2)$ 是连续单射，其紧像等于稠密 $X$ 的对角像闭包，因此由定理174.1有 $L_1\vee L_2=K$。若 $M$ 为共同下界，则复合映射 $K\to L_i\to M$ 在稠密 $X$ 上相同，因 $M$ Hausdorff 而处处相同。它需合并 $a,b$ 与 $b,c$，因此三点全被合并，因而经一点紧化因子化。这使 $M\le X^+$，由 $X^+$ 的最小性知 $M=X^+$ 等价类，故下确界为一点紧化。

</div>

<div data-mb-solution="ch174-ex05-answer" data-mb-for="ch174-ex05">

**174.5** 设 $M=\bigwedge_iK_i$。若 $f$ 能延拓到 $M$，则通过每个保持 $X$ 的映射 $K_i\to M$ 复合即可延拓到 $K_i$。反之若它能延到每个 $K_i$，则属于公共读数族 $\mathcal F=\bigcap_i\mathcal E(K_i)$，在定理174.2构造的 $M=\overline{e_{\mathcal F}(X)}$ 上，取第 $f$ 坐标投影就给出延拓。这里局部紧性保证 $X^+$ 存在为 Hausdorff 紧化且为最小元，所以它的连续读数都包含于 $\mathcal F$，足以分离 $X$ 的点与闭集，使 $e_{\mathcal F}$ 真正为嵌入。没有这一理由，取闭包不一定就得到原空间的紧化。

</div>

## 第一百七十五章

<div data-mb-solution="ch175-ex01-answer" data-mb-for="ch175-ex01">

**175.1** 离散空间中的任何集合都是开集，其紧集恰为有限集：有限集显然紧；无限集可用全部单点组成的开覆盖，无法选出有限子覆盖。因此有限外部分区的三个条件正好化为：子集两两不交；其并的补为有限；每个子集无限。新增点 $\xi_i$ 的邻域基为
$$
\{\xi_i\}\cup(U_i\setminus F),\qquad F\subseteq D\text{ 有限}.
$$
这表示在旧子集 $U_i$ 内趋向 $\xi_i$ 只需要离开任意有限集合。其他分区的顶点不必包含在这一新增点的邻域中。

</div>

<div data-mb-solution="ch175-ex02-answer" data-mb-for="ch175-ex02">

**175.2** 两组开集分别与负、正无穷远对应。负方向两子集的对称差包含于紧区间 $[-2,0]$，正方向两子集的对称差包含于 $[1,3]$。两组分区各自并的补为紧区间，且每个尾段无界，因此符合有限外部分区定义。按相同方向匹配新增点，所需对称差均落在紧集中，由命题175.3相应紧化保持实直线同胚。具体地，无论选择哪组有限端点阈值，在新增点处的邻域仍分别包含足够远的负尾段或正尾段，所以两种拓扑给出相同的边界趋近方式。

</div>

<div data-mb-solution="ch175-ex03-answer" data-mb-for="ch175-ex03">

**175.3** 假设存在二点余部紧化。定理175.2给出两个不交开集 $U_1,U_2$，其并的补 $C$ 紧，且每个 $U_i$ 非相对紧。紧集 $C\subseteq[0,\infty)$ 有界，所以取足够大的 $M>0$ 使 $C\subseteq[0,M]$。连通尾段 $(M,\infty)$ 被两个相互不交的相对开集 $(M,\infty)\cap U_i$ 覆盖，连通性要求它全部落在某一个 $U_i$ 内。因此另一个 $U_j$ 包含在紧区间 $[0,M]$ 中，与非相对紧相矛盾。故这样的二点余部紧化不存在，而一点紧化总存在。

</div>

<div data-mb-solution="ch175-ex04-answer" data-mb-for="ch175-ex04">

**175.4** 如果有限点余部紧化对应外部分区 $(U_i)$，取 $M>0$ 使紧补 $C$ 包含于 $[-M,M]$。两个连通尾段 $(-\infty,-M)$ 和 $(M,\infty)$ 分别由两两不交的相对开集 $(U_i\cap\text{尾段})$ 覆盖，因此每个尾段完全落在某一个 $U_i$ 内。若某组既不含负尾段也不含正尾段，它就包含在 $[-M,M]$ 内，与非相对紧矛盾。因此分组最多有两组。若恰有两组，则两个方向必须属于不同组，按方向匹配到通常双端分区；每组与对应尾段的对称差都在一个紧区间内。由命题175.3，它与通常双端紧化等价。

</div>

<div data-mb-solution="ch175-ex05-answer" data-mb-for="ch175-ex05">

**175.5** 四个模4余数集合都无限离散，故构成四点余部紧化；偶奇分区同样构成二点余部紧化。记四个新增点为 $\xi_0,\xi_1,\xi_2,\xi_3$，则按关系 $\{\xi_0,\xi_2\}$ 和 $\{\xi_1,\xi_3\}$ 分别合并，所得商仍为紧化，且第一个新增点的邻域包含足够多的偶数，第二个新增点的邻域包含足够多的奇数。由邻域基 (175.1)，所得正是偶奇分区的紧化。因此四点紧化向二点紧化存在保持 $\mathbb N$ 的连续满射。余部基数分别为四、二，不可能保持 $\mathbb N$ 同胚，故比较严格。

</div>

## 第一百七十六章

<div data-mb-solution="ch176-ex01-answer" data-mb-for="ch176-ex01">

**176.1** 在双向路径中，$B_n=\{-n,\ldots,n\}$。删去它后，恰有两个无限分支
$$
C_n^-= \{j\in\mathbb Z:j<-n\},\qquad
C_n^+= \{j\in\mathbb Z:j>n\},
$$
没有其他有限分支，故 $F_n=B_n$、$\mathcal C_n=\{C_n^-,C_n^+\}$。父映射将各自方向送到上一层同方向，因此端点只可能是 $(C_n^-)_{n\ge0}$ 与 $(C_n^+)_{n\ge0}$ 两个兼容序列。取任意固定 $n$ 的对应柱形邻域，与端点余部的交分别是一个单点；两个单点均开，故端点余部具有二点离散拓扑。

</div>

<div data-mb-solution="ch176-ex02-answer" data-mb-for="ch176-ex02">

**176.2** 单向路径的球为 $B_n=\{0,\ldots,n\}$，删除后只剩一个无限尾段 $\{n+1,n+2,\ldots\}$，无限分支的兼容序列唯一，记为 $\xi$。顶点仍孤立，$\xi$ 的邻域基是 $\{\xi\}\cup\{j:j>n\}$。定义映射 $j\mapsto1/(j+1)$、$\xi\mapsto0$。它为双射，顶点处的单点与非零序列点的单点对应；新增点邻域基分别对应收敛列空间中0的尾段邻域基。因此该映射为同胚，从而确实是离散 $\mathbb N$ 的一点紧化模型。

</div>

<div data-mb-solution="ch176-ex03-answer" data-mb-for="ch176-ex03">

**176.3** 根的球 $B_n$ 包含长度 $0,1,\ldots,n$ 的所有二进制串，其数为 $\sum_{j=0}^n2^j=2^{n+1}-1$。删除这些串后，每个长度 $n+1$ 的前缀与它的所有延伸组成一个无限连通分支，共有 $2^{n+1}$ 个，不存在有限分支。所以
$$
|F_n|=2^{n+1}-1,\qquad|\mathcal C_n|=2^{n+1}.
$$
更大球删除后，每个新分支以长度 $n+2$ 的串为首，它的旧父分支正由删去该串最后一个符号得到。因此父映射逐层删尾，端点就是一条无限相容的前缀序列，即一个无限二进制串。

</div>

<div data-mb-solution="ch176-ex04-answer" data-mb-for="ch176-ex04">

**176.4** 图距为 Manhattan 距离，$B_n=\{(x,y):|x|+|y|\le n\}$。任取两个球外顶点 $v,w$，选整数 $R>n$ 且严格大于二者所有坐标的绝对值。对 $v$，任选其一个非零坐标并沿该坐标远离0的方向移动到该坐标的绝对值等于 $R$，过程中 $|x|+|y|$ 不减，始终在球外。由此到达正方形边界 $\max(|x|,|y|)=R$；$w$ 同样到达该边界。边界上的整数顶点形成一个连通闭路，距原点的 Manhattan 距离至少 $R>n$。沿边界将两条路径连起来，整个路径均在球外，因此球外诱导图连通。它无限，故每层恰一个无限分支，端点恰有一个。

</div>

<div data-mb-solution="ch176-ex05-answer" data-mb-for="ch176-ex05">

**176.5** 给定顶点 $v$，因图连通，其到根的距离 $d_G(o,v)=N$ 是有限整数。所以对每个 $n\ge N$，均有 $v\in B_n\subseteq F_n$，对应逆极限序列的第 $n$ 项就是顶点标号 $v$。因此标号从某层起一直为该顶点。若 $v,w$ 为两个不同顶点，取 $n$ 不小于二者到根的距离，则二者第 $n$ 项分别为不同的单点顶点标号，不可能得到相同序列。类似地，端点序列每一项都是分支标号，因此也不会与任一顶点序列一致。虽然有限层标号可以暂时合并顶点，但逆极限恢复并区分了原有顶点。

</div>

## 第一百七十七章

<div data-mb-solution="ch177-ex01-answer" data-mb-for="ch177-ex01">

**177.1** 通常距离的闭球是闭区间 $[x-R,x+R]$，由 Heine–Borel 定理紧，所以通常距离是真度量。$d_1$ 与通常距离的半径小于1的开球相同，故诱导同样的拓扑；但 $d_1(x,y)\le1$ 对所有 $x,y$ 成立，因此 $d_1$ 的任意半径1闭球是整个 $\mathbb R$。实直线非紧，例如其开覆盖 $\{(-n,n):n\ge1\}$ 无有限子覆盖。所以 $d_1$ 不是真度量。这也表明真性不是任一相容度量都具备的性质。

</div>

<div data-mb-solution="ch177-ex02-answer" data-mb-for="ch177-ex02">

**177.2** 函数 $F(n)=n$ 连续，且每个有限子水平集 $\{n:n\le b\}$ 有限，故紧。式 (177.1) 得
$$
d(m,n)=\mathbf1_{m\ne n}+|m-n|.
$$
不同点的距离至少为2，所以任一点的半径1开球都是单点，因而诱导原离散拓扑。闭球满足 $d(m,n)\le R$ 蕴含 $|m-n|\le R$，因此其中整数 $n$ 只能在有限区间内取值，闭球为有限集而紧。所以这个加上真函数的值差的离散度量是真度量，尽管原来的有界离散度量不是。

</div>

<div data-mb-solution="ch177-ex03-answer" data-mb-for="ch177-ex03">

**177.3** 若不可数离散空间 $D$ 存在相容真度量，则由命题177.1，$D$ 为 $\sigma$ 紧空间，即可以写成可数个紧子集的并。然而离散空间的紧集必有限，因为对任何无限子集，其所有单点给出无有限子覆盖的开覆盖。可数个有限集之并至多可数，与 $D$ 不可数矛盾。另一方面，通常的0-1离散度量始终完备，因为 Cauchy 序列最终为常值，却在无限空间中不是一个真度量：半径1闭球是整个非紧空间。所以完备度量存在并不能推出相容真度量存在。

</div>

<div data-mb-solution="ch177-ex04-answer" data-mb-for="ch177-ex04">

**177.4** 两映射均连续，实线通常距离是真度量。取中心均为0，若 $|x_j|\to\infty$，则 $|f(x_j)|=|x_j|^2\to\infty$，故由命题177.4，$f(x)=x^2$ 为真映射。对于 $g(x)=\sin x$，取 $x_j=j\pi$，输入距离趋于无穷，但 $g(x_j)=0$ 恒定，违反 (177.2)，因此 $g$ 不是真映射。作为直接核对，紧集 $\{0\}$ 的逆像包含所有 $j\pi$，在实直线上无界，所以不是紧集。

</div>

<div data-mb-solution="ch177-ex05-answer" data-mb-for="ch177-ex05">

**177.5** 由度量空间紧致性的完备与全有界刻画（第16章），完备而全有界的度量空间本身紧。因此每个闭球作为整个空间的闭子集都紧，故其度量为真。反例取通常实直线：它完备，且每个闭球为紧闭区间，所以是真度量空间。但对半径 $1$ 的开球而言，任意有限个这样的球的并都包含于某个有界区间，无法覆盖 $\mathbb R$，故实直线不是全有界。这说明真度量只要求有界闭集紧，并不要求整个空间有界或全有界。

</div>

## 第一百七十八章

<div data-mb-solution="ch178-ex01-answer" data-mb-for="ch178-ex01">

**178.1** 对 $C=[-1,1]$，有 $d(x,C)=\max(0,|x|-1)$。带入 $\delta=1$ 得
$$
u(x)=\begin{cases}
1,& |x|\le1,\\
2-|x|,&1<|x|<2,\\
0,&|x|\ge2.
\end{cases}
$$
其非零集合是 $(-2,2)$，故支集为紧闭区间 $[-2,2]$，包括两个函数值为零的端点。距离函数为1-Lipschitz，标量映射 $s\mapsto\max(0,1-s)$ 也为1-Lipschitz，所以 $u$ 的 Lipschitz 常数至多1。该值实际上在任一非平坦的线性段上达到。

</div>

<div data-mb-solution="ch178-ex02-answer" data-mb-for="ch178-ex02">

**178.2** 距离函数 $d(x,y)$ 在紧积 $C\times D$ 上连续，因而取到最小值 $\eta$。若 $\eta=0$，最小值处两点相同，违背 $C\cap D=\varnothing$，所以 $\eta>0$。取 $\delta=\eta/2$，令
$$
u(x)=\max(0,1-d(x,C)/\delta).
$$
它在 $C$ 上为1，而在 $D$ 上由于 $d(x,C)\ge\eta>\delta$，故为零。由命题178.1，它的支集包含于紧的闭 $\delta$-邻域，因而紧，Lipschitz 常数不超过 $2/\eta$。这个构造同时实现了分离和全局变化率控制。

</div>

<div data-mb-solution="ch178-ex03-answer" data-mb-for="ch178-ex03">

**178.3** 由 $f$ 为 $L_0$-Lipschitz，对所有 $x,y$ 有 $f(y)\ge f(x)-L_0d(x,y)$。如果 $L\ge L_0$，则
$$
f(y)+Ld(x,y)\ge f(x)+(L-L_0)d(x,y)\ge f(x).
$$
因此对 $y$ 取下确界得 $g_L(x)\ge f(x)$；另一方面取 $y=x$ 给出 $g_L(x)\le f(x)$。二者合并即得 $g_L(x)=f(x)$ 对所有 $x$ 成立。这里不需要下确界取得于任意额外的点；事实上 $y=x$ 已经取得它。所以给定 Lipschitz 上界的函数被这一逼近公式保持不变。

</div>

<div data-mb-solution="ch178-ex04-answer" data-mb-for="ch178-ex04">

**178.4** $u_R$ 由 $x\mapsto |x|$ 与斜率受限的截断标量函数复合得到，故为1-Lipschitz，且在 $[-R,R]$ 上为1，在 $|x|\ge R+1$ 时为0。$f=e^{-|x|}$ 有界于1且1-Lipschitz（指数函数在非负参数处的负指数导数绝对值至多1，复合绝对值函数仍保留此界）。所以乘积 $u_Rf$ 的 Lipschitz 常数不超过2，支集包含 $[-R-1,R+1]$，故紧。又在 $|x|\le R$ 时误差为0，在 $|x|>R$ 时
$$
|f(x)-u_R(x)f(x)|\le e^{-|x|}\le e^{-R}.
$$
由此得到全局一致误差界。

</div>

<div data-mb-solution="ch178-ex05-answer" data-mb-for="ch178-ex05">

**178.5** 若 $|f(x)|\le M$ 对所有 $x$ 成立，则对不同的 $x,y$，
$$
|f(x)-f(y)|\le2M\le\frac{2M}{\eta}d(x,y).
$$
而 $x=y$ 时两边均为0，所以 $f$ 是 Lipschitz，常数可取 $2M/\eta$。一致离散度量诱导离散拓扑，因为每个半径 $\eta/2$ 的开球只有中心点。因此任意函数连续，若有紧支集，则支集作为离散紧空间必有限，函数在支集外为零，在有限个支集点上取有限实值，从而有界。于是每个紧支函数自动满足前述 Lipschitz 估计。

</div>

## 第一百七十九章

<div data-mb-solution="ch179-ex01-answer" data-mb-for="ch179-ex01">

**179.1** 第一线段由 $(0,0)$ 到 $(1,0)$，长度为1：沿匀速线段，每个分点的距离和正好是端点距离。第二线段由 $(1,0)$ 到 $(1,1)$，同理长度为1。由可加性 (179.3)，整条曲线长度为 $1+1=2$。而整体端点间直接距离为
$$
d((0,0),(1,1))=\sqrt{1^2+1^2}=\sqrt2<2.
$$
这给出了曲线路径长度与端点距离不同的具体例子。若直接用对角线连接起点终点，则长度只有 $\sqrt2$。

</div>

<div data-mb-solution="ch179-ex02-answer" data-mb-for="ch179-ex02">

**179.2** 若 $\gamma$ 单调非减，则任意分点满足 $\gamma(t_j)-\gamma(t_{j-1})\ge0$，所以
$$
\sum_{j=1}^k|\gamma(t_j)-\gamma(t_{j-1})|
=\sum_{j=1}^k(\gamma(t_j)-\gamma(t_{j-1}))=\gamma(b)-\gamma(a).
$$
该结果与分点无关，所以取上确界后长度仍为 $\gamma(b)-\gamma(a)$。若单调非增，则每项绝对值等于 $\gamma(t_{j-1})-\gamma(t_j)$，串接求和后为 $\gamma(a)-\gamma(b)$。统一写成 $|\gamma(b)-\gamma(a)|$ 即可，这也包括常值函数的零长度情况。

</div>

<div data-mb-solution="ch179-ex03-answer" data-mb-for="ch179-ex03">

**179.3** 对任意 $0\le s\le t\le\pi$，弦长为 $2\sin((t-s)/2)\le t-s$，故所有分点距离和至多 $\pi$。反向取等分点 $t_j=j\pi/k$，则各弦等长，距离和为
$$
S_k=2k\sin\left(\frac{\pi}{2k}\right).
$$
由 $\lim_{u\to0}\sin u/u=1$，当 $k\to\infty$ 时 $S_k\to\pi$，故长度上确界至少 $\pi$，与上界一致。所以半圆弧曲线的长度为 $\pi$，虽其 Euclidean 端点距离仅为2。证明确切区分了沿弧行走与直接弦长。

</div>

<div data-mb-solution="ch179-ex04-answer" data-mb-for="ch179-ex04">

**179.4** 路径在第一段匀速上升、第二段停止、第三段匀速下降，所以
$$
s(t)=\begin{cases}
t,&0\le t\le1,\\
1,&1\le t\le2,\\
t-1,&2\le t\le3.
\end{cases}
$$
总长度为2。弧长参数曲线定义在 $[0,2]$ 上，为
$$
\alpha(u)=\begin{cases}u,&0\le u\le1,\\2-u,&1\le u\le2.\end{cases}
$$
对每个原参数 $t$，代入即可核对 $\alpha(s(t))=\gamma(t)$。停止区间全部被累计长度函数送到同一参数1，所以弧长参数省去了这段不产生长度的时间。重新参数化仍保留先上升后下降的整体行走顺序。

</div>

<div data-mb-solution="ch179-ex05-answer" data-mb-for="ch179-ex05">

**179.5** 对任意固定 $s,t\in[a,b]$，条件给出 $d(\gamma_j(s),\gamma_j(t))\le L|s-t|$。由两端点的逐点收敛以及距离函数连续性，令 $j\to\infty$ 得
$$
d(\gamma(s),\gamma(t))\le L|s-t|.
$$
因这对所有 $s,t$ 都成立，极限 $\gamma$ 为 $L$-Lipschitz，特别为连续曲线。再对任意分点求距离和，有 $\sum_i d(\gamma(t_{i-1}),\gamma(t_i))\le L\sum_i(t_i-t_{i-1})=L(b-a)$，对分点取上确界即得长度上界。这里逐点收敛已足以传递共同的 Lipschitz 控制。

</div>

## 第一百八十章

<div data-mb-solution="ch180-ex01-answer" data-mb-for="ch180-ex01">

**180.1** 取凸集中的任意不同点 $x,y$，令 $D=\|y-x\|_2$、$v=(y-x)/D$（单位方向）。定义 $\alpha(t)=x+tv$ 对 $0\le t\le D$。由于凸性，整条线段包含于原凸集，且
$$
\|\alpha(t)-\alpha(s)\|_2=|t-s|\|v\|_2=|t-s|.
$$
所以该曲线是定义 (180.2) 的测地线，端点分别为 $x,y$。若两点相同，取单点曲线即可。证明仅依赖线段在凸集内，不需要凸集在环境空间中闭、紧或完备。故每一个非空凸子集采用 Euclidean 限制度量都是测地空间。

</div>

<div data-mb-solution="ch180-ex02-answer" data-mb-for="ch180-ex02">

**180.2** $(0,1)$ 为凸集，通常距离是测地度量。取序列 $x_j=1/(j+1)$，它在实线中趋于0，故在限制距离下为 Cauchy 序列。但若它在 $(0,1)$ 中收敛，则其在实线的极限必须也是该区间中的点；实线极限唯一且为0，不在此区间内，所以不完备。根据命题177.1，任意真度量必完备，因此它不是真度量。也可直接以 $1/2$ 为中心、半径1，其闭球是整个 $(0,1)$，不紧（上述序列无收敛子列）。

</div>

<div data-mb-solution="ch180-ex03-answer" data-mb-for="ch180-ex03">

**180.3** 对 $a,b\ge0$，有 $(a+b)^\alpha\le a^\alpha+b^\alpha$：若 $a+b>0$，令 $t=a/(a+b)$，由于 $t^\alpha\ge t$、$(1-t)^\alpha\ge1-t$，两式相加再乘 $(a+b)^\alpha$ 即得；零情形显然。因此由 $d$ 的三角不等式得到 $\widetilde d$ 的三角不等式，其他度量公理亦保持。二者诱导相同拓扑。设曲线连接不同端点，$D=d(x,y)>0$。由其关于 $d$ 的连续性和紧参数区间的一致连续性，对任意 $\delta>0$ 可取充分细的分点，使每段原距离 $d_i\le\delta$。对 $d_i>0$，有 $d_i^\alpha\ge\delta^{\alpha-1}d_i$，零项也满足。故距离和至少为 $\delta^{\alpha-1}\sum_i d_i\ge\delta^{\alpha-1}D$。令 $\delta\downarrow0$ 得无穷长度。这表明雪花度量并不在一般情形下反映可求长的内部路径。

</div>

<div data-mb-solution="ch180-ex04-answer" data-mb-for="ch180-ex04">

**180.4** 对任意两个非零点，若连接线段不经过原点，就是长度等于距离的曲线；若经过原点，则两点处于相反射线上，取足够小的 $\delta>0$（小于两点到原点距离），在线段接近原点的两侧 $\delta$ 处切开，以半径 $\delta$ 的半圆弧替换经过原点的长度 $2\delta$ 的线段。新路径避免原点，长度为原端点距离加 $(\pi-2)\delta$（半圆弧长度由179.3并按尺度缩放得 $\pi\delta$）。令 $\delta\downarrow0$，便得长度下确界恰为原距离，所以为长度空间。若从 $(-1,0)$ 到 $(1,0)$ 存在测地线，则其中点须距两端均为1；两个单位圆相切且唯一交点为 $(0,0)$（平方距离联立即得），但该点被删除，矛盾。因此这一对点没有测地线。

</div>

<div data-mb-solution="ch180-ex05-answer" data-mb-for="ch180-ex05">

**180.5** 在参数区间 $[0,6]$ 上，第一层为参数 $0,3,6$，令 $u(3)$ 为 $x,y$ 的中点，故相邻距离为3。第二层加入参数 $3/2,9/2$，分别取对应相邻点的中点，所以每对相邻参数对应点距离均为 $3/2$。于是通过中间参数3的点作三角不等式，得 $d(u(3/2),u(9/2))\le3$。反向利用端点距离，
$$
6\le d(x,u(3/2))+d(u(3/2),u(9/2))+d(u(9/2),y)
=3+d(u(3/2),u(9/2)),
$$
故该距离至少3，从而恰为3。这就是定理180.3在第二层的具体计算。

</div>

## 第一百八十一章

<div data-mb-solution="ch181-ex01-answer" data-mb-for="ch181-ex01">

**181.1** 因 $F_n\subseteq[0,1]$，任意 $x\notin[0,1]$ 都有与所有 $F_n$ 不交的邻域，所以不在上极限。若 $x\in(0,1]$，则取充分大的 $n$ 使 $1/n\le x$，从此 $x\in F_n$，所以它属于下极限。对于 $x=0$，虽然它不在任何 $F_n$ 内，但点列 $x_n=1/n\in F_n$ 收敛到0，由命题181.1也属于下极限。因此
$$
[0,1]\subseteq\operatorname{Li}F_n\subseteq\operatorname{Ls}F_n\subseteq[0,1].
$$
故上下极限均为 $[0,1]$，集合 Kuratowski 收敛。

</div>

<div data-mb-solution="ch181-ex02-answer" data-mb-for="ch181-ex02">

**181.2** 所求极限为 $\{0\}$。任意与 $\{0\}$ 相交的开集必包含0，因 $0\in F_n$，所以它与每个 $F_n$ 均相交。任意紧集 $K$ 若不含0，由实线中的紧集有界知存在 $R>0$ 使 $K\subseteq[-R,R]$。当 $n>R$ 时，$n\notin K$，而 $0$ 按假设也不在 $K$ 中，因此 $F_n\cap K=\varnothing$。由命题181.2，上下极限均为 $\{0\}$。这里逃往无穷远的孤立点 $n$ 不在有限位置产生新极限点。

</div>

<div data-mb-solution="ch181-ex03-answer" data-mb-for="ch181-ex03">

**181.3** 点0在每个集合中，故属于下极限；点1只在偶数指标集合中出现，点2只在奇数指标集合中出现，所以各自可通过相应指标的常值点列得到，均属于上极限。而对1、2各取不包含另外两个点的小开区间，就会与另一种奇偶指标集合不交，故1、2均不在下极限。所有其他点均有与 $\{0,1,2\}$ 不交的邻域，不在上极限。因此
$$
\operatorname{Li}F_n=\{0\},\qquad\operatorname{Ls}F_n=\{0,1,2\}.
$$
两极限不相等，故该集合列不 Kuratowski 收敛。

</div>

<div data-mb-solution="ch181-ex04-answer" data-mb-for="ch181-ex04">

**181.4** 有 $\rho_{F_n}(x)=\min(1,|x-n|)$。对任意紧集 $K\subseteq\mathbb R$，取 $R$ 使其包含于 $[-R,R]$；当 $n>R+1$ 时，所有 $x\in K$ 都满足 $|x-n|>1$，于是 $\rho_{F_n}|_K=1$，在 $K$ 上已精确等于 $\rho_\varnothing$。故在每个紧集上一致收敛。但每个 $n$ 都可取 $x=n$，此时 $\rho_{F_n}(n)=0$、$\rho_\varnothing(n)=1$，所以全实线上的一致误差总为1，绝不趋零。由此区分局部一致收敛与整个非紧空间上的一致收敛。

</div>

<div data-mb-solution="ch181-ex05-answer" data-mb-for="ch181-ex05">

**181.5** 在离散拓扑中，每个固定点 $x$ 的单点开邻域 $\{x\}$ 仅在 $n=x$ 时与 $F_n=\{n\}$ 相交，因此没有任何点属于上极限，下极限也为空。然而 $\rho_{F_n}(x)$ 在 $n=x$ 时为0，在其余指标时为 $1/2$，对固定 $x$ 最终恒为 $1/2$，并不趋于 $\rho_\varnothing(x)=1$。这里度量不真，因为任意半径 $1/2$ 的闭球都是整个无限离散空间，非紧。所以此例表明仅有可度量性不足以保证从 Kuratowski 收敛推出截断距离的点态收敛；真度量假设正用于将有界候选点收纳到紧球中。

</div>

## 第一百八十二章

<div data-mb-solution="ch182-ex01-answer" data-mb-for="ch182-ex01">

**182.1** Fell 子基中，空集不与任何开集相交，所以它不属于任何命中开集的子基成员；但它与任意紧集不交，属于所有 $\mathcal M_K$。邻域基由有限子基交组成，有限多个避开紧集条件可合成为避开这些紧集的有限并（仍为紧集）。所以 $\mathcal M_K$ 恰构成空集的邻域基。若点列 $x_n$ 最终离开每个固定紧集，那么对每个 $K$，单点闭集 $\{x_n\}$ 最终属于 $\mathcal M_K$，即最终落在空集的每个邻域中。这就是 $\{x_n\}$ Fell 收敛到空集的定义。

</div>

<div data-mb-solution="ch182-ex02-answer" data-mb-for="ch182-ex02">

**182.2** 由于 $X$ 本身紧，$\mathcal M_X$ 是 Fell 开集；其中唯一成员为空集，所以空集为孤立点。对非空闭集，命中开集的 Fell 子基与 Vietoris 完全相同。任意 Vietoris 包含条件 $F\subseteq U$（$U$ 开）等价于 $F\cap(X\setminus U)=\varnothing$，而 $X\setminus U$ 为紧空间的闭子集，故紧，正是一个 Fell 避开条件。反向任何紧集 $K$ 在 Hausdorff 空间 $X$ 中闭，避开 $K$ 等价于包含于开集 $X\setminus K$。所以非空闭集上的两拓扑相同。

</div>

<div data-mb-solution="ch182-ex03-answer" data-mb-for="ch182-ex03">

**182.3** 固定任意正整数 $J$。对 $n>J+1$，每个 $x\in K_J=[-J,J]$ 都有 $|x-n|>1$，所以 $\rho_{F_n}(x)=\min(1,|x|,|x-n|)=\min(1,|x|)=\rho_F(x)$。由于 $K_j\subseteq K_J$ 对 $j\le J$ 成立，式 (182.3) 的前 $J$ 项都为零。因此
$$
d_F(F_n,F)\le\sum_{j>J}2^{-j}=2^{-J}.
$$
任给正误差阈值，先选 $J$ 使尾和足够小，再选 $n>J+1$ 就能满足该阈值，证明距离趋于零。不需要计算更大闭球上的具体距离差。

</div>

<div data-mb-solution="ch182-ex04-answer" data-mb-for="ch182-ex04">

**182.4** 若 $F\ne G$，可在对称差中选点，例如 $x\in F\setminus G$（另一情形交换两集）。则 $\rho_F(x)=0$；因 $G$ 闭且不含 $x$，有 $d(x,G)>0$（若 $G=\varnothing$，截断距离为1），故 $\rho_G(x)>0$。由闭球穷竭，取 $j$ 足够大使 $x\in K_j$，则
$$
d_F(F,G)\ge2^{-j}\sup_{y\in K_j}|\rho_F(y)-\rho_G(y)|
\ge2^{-j}\rho_G(x)>0.
$$
这验证了度量的分离性，并说明即使两集合的区别发生在远处，也会通过包含该点的某个球贡献正的距离，不过其权重可能很小。

</div>

<div data-mb-solution="ch182-ex05-answer" data-mb-for="ch182-ex05">

**182.5** 实线的通常度量为真度量，所以定理182.2保证闭集的 Fell 超空间是紧度量空间。因此任意闭集列都有收敛子列。此处可直接找到两个不同子列：偶数指标的 $F_{2n}=\{1\}$ 为常值，故收敛到 $\{1\}$；奇数指标的 $F_{2n-1}=\{-1\}$ 也为常值，故收敛到 $\{-1\}$。两个极限不同，但这不与超空间 Hausdorff 性矛盾，因为它们来自不同的子列。原集合列在两个点之间不断交替，故整列不收敛；紧性只保证子列收敛，不保证所有子列极限相同。

</div>

## 第一百八十三章

<div data-mb-solution="ch183-ex01-answer" data-mb-for="ch183-ex01">

**183.1** 映射 $s_2:[0,1]^2\to\mathcal F_2([0,1])$ 定义为 $s_2(x,y)=\{x,y\}$。若目标为两点集 $\{u,v\}$，便选择输入 $(u,v)$；若为单点集 $\{u\}$，选择 $(u,u)$，因此为满射。并且 $\{x,y\}=\{y,x\}$，故交换坐标一般不改变输出，这说明它通常不是单射。由命题183.1，
$$
d_H(\{x_1,x_2\},\{y_1,y_2\})\le\max(|x_1-y_1|,|x_2-y_2|),
$$
所以该参数化连续。实际可用有序子三角形 $0\le x\le y\le1$ 避免交换重复。

</div>

<div data-mb-solution="ch183-ex02-answer" data-mb-for="ch183-ex02">

**183.2** 在有限离散空间中所有子集都是紧的，所以非空紧子集数为 $2^3-1=7$，具体为三个单点集、三个两点集、整个三点集各一种（按各大小统计）。原空间不连通，存在开闭分离 $\{a\}\sqcup\{b,c\}$，故由定理183.2知超空间也不连通。更直接地，超空间中只包含于 $\{a\}$ 的非空紧集只有 $\{a\}$ 这一个超空间点，它构成非空开闭集合，补也非空，因此确实发生拓扑分离。

</div>

<div data-mb-solution="ch183-ex03-answer" data-mb-for="ch183-ex03">

**183.3** 每个 $A_n\subseteq[0,1]$，所以从 $A_n$ 到区间的定向距离为零。对任意 $x\in[0,1]$，取不超过 $x$ 的最大网点 $k/n$（端点1可取自身），则 $0\le x-k/n\le1/n$，故 $d(x,A_n)\le1/n$。因此
$$
d_H(A_n,[0,1])\le1/n\to0.
$$
当 $n\ge1$ 时 $A_n$ 含多个不同点，是有限离散子空间而不连通；极限区间却连通。定理183.3只说连通紧集的 Hausdorff 极限仍连通，其前提要求每项连通，故这里不构成反例。

</div>

<div data-mb-solution="ch183-ex04-answer" data-mb-for="ch183-ex04">

**183.4** 根据端点公式 (183.2)，两区间之 Hausdorff 距离为 $\max(|0-1|,|2-3|)=1$。取参数 $t\in[0,1]$，定义 $\gamma(t)=[t,2+t]$。该区间始终在 $[0,3]$ 内，且 $\gamma(0)=[0,2]$、$\gamma(1)=[1,3]$。再次利用 (183.2)，有
$$
d_H(\gamma(s),\gamma(t))=\max(|s-t|,|(2+s)-(2+t)|)=|s-t|.
$$
因此它是一条连续路径，甚至按 Hausdorff 距离恰保持参数差。在端点三角形中，这对应从 $(0,2)$ 到 $(1,3)$ 的线段。

</div>

<div data-mb-solution="ch183-ex05-answer" data-mb-for="ch183-ex05">

**183.5** 若 $X$ 全不连通，则每个非空紧连通子集只能为单点，而任意单点又紧连通，所以 $\mathcal C(X)=\{\{x\}:x\in X\}$。映射 $f:X\to\mathcal C(X)$，$f(x)=\{x\}$ 为双射，逆映射把单点集合 $\{x\}$ 送回其唯一元素 $x$。根据 Hausdorff 距离定义，
$$
d_H(\{x\},\{y\})=\max(d(x,\{y\}),d(y,\{x\}))=d(x,y).
$$
所以正反映射均保持距离，确为等距同胚。这说明在全不连通空间中，不会由非平凡连续体产生新的超空间点。

</div>

## 第一百八十四章

<div data-mb-solution="ch184-ex01-answer" data-mb-for="ch184-ex01">

**184.1** 先求输入距离：$d_H(A,C)=1/2$，因为对应的2相同，而0与 $1/2$ 的差为 $1/2$；单点 $B,D$ 间距离为1，故 (184.1) 右端为1。并集为 $A\cup B=\{0,1,2\}$ 与 $C\cup D=\{1/2,2\}$。前一集合中0、1到后一集合最近距离均为 $1/2$，2的距离为0；而后一集合中 $1/2$ 到前一集合最近距离为 $1/2$，2为0。因此并集的 Hausdorff 距离恰为 $1/2$。所以这里 $1/2<1$，并运算不等式严格成立。

</div>

<div data-mb-solution="ch184-ex02-answer" data-mb-for="ch184-ex02">

**184.2** 对任意正整数 $n$，$1/n>0$，所以 $A_n\cap B_n=\varnothing$。$A_n$ 恒定为 $\{0\}$，而 $d_H(B_n,\{0\})=1/n\to0$，故两极限均为 $\{0\}$，交集非空。命题184.2的第一部分只保证原交集中选出的收敛点列极限属于目标交集，本例原交集全为空，没有这样的点列；第二部分是在目标交集为空的前提下推出最终交集为空，而这里正相反。因此本例只展示了不能把这两个单向结论反过来使用。

</div>

<div data-mb-solution="ch184-ex03-answer" data-mb-for="ch184-ex03">

**184.3** 因 $A\subseteq B$，从 $A$ 到 $B$ 的定向距离为0；从 $B$ 到 $A$ 的最大距离在端点 $-t,1+t$ 处取到，等于 $t$。故 $d_H(A,B)=t$。又实区间的直径为长度，因此
$$
\operatorname{diam}A=1,\quad
\operatorname{diam}B=1+2t.
$$
于是直径差 $2t$ 恰等于 $2d_H(A,B)$，式 (184.2) 在本例取等。这说明在允许任意紧度量空间及其中的非空紧子集时，统一的 Lipschitz 常数2不能降低。

</div>

<div data-mb-solution="ch184-ex04-answer" data-mb-for="ch184-ex04">

**184.4** 对不同点距离均为1的空间，若取包含至少两点的集合 $A$，则 $\omega_j(A)=1$ 恰在 $p_j\in A$，否则该距离恒为1而振幅为0。故对 $\{a,b\}$，模3余数为1、2的指标项振幅为1，其他为0。由几何级数，
$$
\mu(\{a,b\})=\sum_{k=0}^\infty(2^{-(3k+1)}+2^{-(3k+2)})
=\frac{1/2+1/4}{1-1/8}=\frac67.
$$
整个 $X$ 对每个指标的振幅均为1，所以 $\mu(X)=\sum_{j\ge1}2^{-j}=1$。尽管两个集合的直径相同，Whitney 函数却严格区分这一真包含。

</div>

<div data-mb-solution="ch184-ex05-answer" data-mb-for="ch184-ex05">

**184.5** 若 $A=\{x\}$ 为单点，则定理184.3的构造中各振幅全为0，故 $\mu(A)=0$。若 $A$ 非单点，选其中一点 $x$，则 $\{x\}\subsetneq A$，由严格包含单调性 $\mu(A)>\mu(\{x\})=0$，所以零值只在单点集上取得。若 $X$ 至少含两个点，同样从任意单点真包含于 $X$ 得 $\mu(X)>0$。又对任何不同于 $X$ 的非空紧子集 $A$ 有 $A\subsetneq X$，故 $\mu(A)<\mu(X)$。因此最大值为 $\mu(X)$，且仅在整个空间作为超空间点时取得。

</div>

## 第一百八十五章

<div data-mb-solution="ch185-ex01-answer" data-mb-for="ch185-ex01">

**185.1** 非空紧 Hausdorff 空间完全正则，并可以自身作为紧化。整个空间 $X$ 是自身的开集，故 $X=\bigcap_{n\ge1}X$ 为 $G_\delta$，按定义 Čech 完备。若另有紧 Hausdorff 空间 $K$ 作为它的紧化，则嵌入像 $j(X)$ 作为紧集的连续像紧；在 Hausdorff 的 $K$ 中紧集闭。又嵌入像稠密，所以 $j(X)=\overline{j(X)}^K=K$。因此这种紧化均与原空间等价，不能增加余部点。这和定义中的 $G_\delta$ 条件相容。

</div>

<div data-mb-solution="ch185-ex02-answer" data-mb-for="ch185-ex02">

**185.2** 设 $K\setminus X=\{z_1,z_2,\ldots\}$（若余部有限也可只用有限并或重复列出）。因为 $K$ Hausdorff，每个单点集 $\{z_j\}$ 闭。因此
$$
K\setminus X=\bigcup_j\{z_j\}
$$
为 $F_\sigma$ 集，其补 $X$ 为 $G_\delta$ 集，故 $X$ Čech 完备。这里只用了余部单点闭；它们不必为孤立点，因此不需要它们在 $K$ 中开。例如实直线一点紧化的无穷远点是闭单点却不是开点，仍满足所需条件。

</div>

<div data-mb-solution="ch185-ex03-answer" data-mb-for="ch185-ex03">

**185.3** 离散空间 Hausdorff，任意单点集都是开紧邻域，因此局部紧，不依赖其基数。由推论185.3，它 Čech 完备。若 $D$ 无限，$D$ 非紧，取其一点紧化 $D^+$，原空间的嵌入像为稠密开子空间，余部仅为 $\{\infty\}$，这是闭集，所以 $D$ 在 $D^+$ 中为开集、特别为 $G_\delta$。若 $D$ 非空有限，则它自身紧 Hausdorff，直接取自身为紧化即可。这表明 Čech 完备性并不蕴含可数性或可分性。

</div>

<div data-mb-solution="ch185-ex04-answer" data-mb-for="ch185-ex04">

**185.4** 由于 $f$ 连续，$Y=f^{-1}((0,\infty))$ 在 $X$ 中开，因此为 $G_\delta$ 子集（可重复同一个开集）。又 $Z=f^{-1}(\{0\})$ 在 $X$ 中闭。由命题185.4，非空 $G_\delta$ 子空间以及非空闭子空间均继承 Čech 完备性，所以两个所给子空间都 Čech 完备。也可直接将零点集写作 $Z=\bigcap_{n\ge1} f^{-1}((-1/n,1/n))$，故它同样是 $G_\delta$ 子集。后一表达使用了实数目标中单点为 $G_\delta$ 的性质。

</div>

<div data-mb-solution="ch185-ex05-answer" data-mb-for="ch185-ex05">

**185.5** 写 $X=\bigcap_n U_n$，其中 $U_n$ 在 $K$ 中开。则 $C_n=K\setminus U_n$ 为闭紧子集，且 $K\setminus X=\bigcup_n C_n$。由引理185.1，此映射连续满射且在 $X$ 上恒等的纤维为单点，故它将余部精确映到余部：
$$
L\setminus X=p(K\setminus X)=\bigcup_n p(C_n).
$$
每个 $p(C_n)$ 是紧集的连续像，在 Hausdorff 空间 $L$ 中闭，所以 $L\setminus X$ 为 $F_\sigma$，$X$ 为 $G_\delta$。此证明关键在于紧集像闭与余部精确对应，不能简单使用“连续像保持 $G_\delta$”这种一般并不成立的断言。

</div>

## 第一百八十六章

<div data-mb-solution="ch186-ex01-answer" data-mb-for="ch186-ex01">

**186.1** 设 $X=\{x_1,x_2,\ldots\}$ 可数、非空且 Hausdorff，无孤立点。每个单点 $\{x_i\}$ 在 Hausdorff 空间中闭，但无孤立点意味着它没有内部，故为无处稠密集。因此 $X=\bigcup_i\{x_i\}$ 是可数个无处稠密集的并，不是 Baire 空间（其各补集稠密开而它们的交为空）。而定理186.1保证 Čech 完备空间为 Baire，所以 $X$ 不 Čech 完备。通常度量下的 $\mathbb Q$ 可数 Hausdorff 且无孤立点，正是该结论的例子。

</div>

<div data-mb-solution="ch186-ex02-answer" data-mb-for="ch186-ex02">

**186.2** 每个 $\mathbb R$ 采用通常度量完备，所以由定理186.3均 Čech 完备；再用定理186.2，$\mathbb R^{\mathbb N}$ 的积拓扑 Čech 完备。为说明它不局部紧，假设某点有一个紧邻域 $K$。按积拓扑的基定义，$K$ 内含该点的一个基本开邻域 $U$，它只限制有限个坐标，其余坐标任取整个实线。选一个不受限制的坐标 $j$，则 $\pi_j(U)=\mathbb R$，进而 $\pi_j(K)=\mathbb R$。然而紧集 $K$ 的连续坐标投影必须紧，实线不紧，矛盾。故任一点都无紧邻域，尽管整个空间仍是 Čech 完备的。

</div>

<div data-mb-solution="ch186-ex03-answer" data-mb-for="ch186-ex03">

**186.3** 由定理186.1，$X$ 为 Baire 空间。因此一族稠密开集 $Y_n$ 的可数交 $Y=\bigcap_nY_n$ 在 $X$ 中稠密，而因 $X$ 非空，$Y$ 必非空。另一方面 $Y$ 按定义就是 $X$ 的 $G_\delta$ 子空间，所以命题185.4保证它也是 Čech 完备的。这里 Baire 性用于保证交集稠密且非空；$G_\delta$ 遗传性用于证明交集自身完备。两个结论分别依赖不同性质，不能仅由交集稠密直接推出 Čech 完备。

</div>

<div data-mb-solution="ch186-ex04-answer" data-mb-for="ch186-ex04">

**186.4** $(0,1)$ 在紧区间 $[0,1]$ 中稠密且开，因此为 $G_\delta$ 集，故按定义 Čech 完备。通常距离虽不完备（例如 $1/(n+1)$ 趋于不属于空间的0），却可以改变度量。定义
$$
d'(x,y)=\left|\log\frac{x}{1-x}-\log\frac{y}{1-y}\right|,\qquad x,y\in(0,1).
$$
函数 $g(x)=\log(x/(1-x))$ 是到实线的连续严格递增双射，其逆为 $g^{-1}(t)=e^t/(1+e^t)$，也连续。所以 $d'$ 是将实线通常完备度量通过同胚拉回得到的度量，诱导原拓扑，并且完备。这具体体现了定理186.3说的是存在相容完备度量，而非每个相容度量都完备。

</div>

<div data-mb-solution="ch186-ex05-answer" data-mb-for="ch186-ex05">

**186.5** 因 $X$ 完全可度量，由定理186.3，它是 Čech 完备空间。$Y$ 非空且为 $X$ 中的 $G_\delta$ 子集，命题185.4说明 $Y$ 仍 Čech 完备。又可度量性的子空间遗传性保证 $Y$ 可度量，故再次应用定理186.3，得到 $Y$ 完全可度量。这一结论只保证存在相容完备度量，并不要求原度量限制到 $Y$ 后仍完备。比如 $(0,1)$ 是完备实线中的开（从而 $G_\delta$）子空间，并不闭；它的通常限制距离不完备，却可以按上一题公式选出另一种完备度量。

</div>

## 第一百八十七章

<div data-mb-solution="ch187-ex01-answer" data-mb-for="ch187-ex01">

**187.1** 若 $X$ 紧，任取具有有限交性质的闭集族，由紧性的闭集交判据，其交非空。因此无论覆盖序列怎样选择（特别是常值 $\{X\}$），只要满足定义中的条件就可得公共点，序列必完备。反向若常值序列完备，任意具有有限交性质的非空闭集族 $\mathcal A$ 可任选一个成员 $F$，对每层均取 $F_n=F$ 和 $U_n=X$，显然满足 $F_n\subseteq U_n$。完备性给 $\bigcap\mathcal A\ne\varnothing$；空闭集族的交约定为非空空间 $X$。因此全部有限交性质的闭集族都有公共点，所以 $X$ 紧。

</div>

<div data-mb-solution="ch187-ex02-answer" data-mb-for="ch187-ex02">

**187.2** 若闭集族 $\mathcal A$ 具有有限交性质，且对每个 $n$ 可选 $F_n\in\mathcal A$、$V_n\in\mathcal V_n$ 使 $F_n\subseteq V_n$，则由于 $\mathcal V_n$ 细化 $\mathcal U_n$，存在 $U_n\in\mathcal U_n$ 使 $V_n\subseteq U_n$。于是 $F_n\subseteq U_n$，正好符合原序列的完备性条件，所以 $\bigcap\mathcal A\ne\varnothing$。因此新序列完备。这里不要求每一层的细化映射唯一；只需每个具体选出的细覆盖成员包含于至少一个原覆盖成员中即可。

</div>

<div data-mb-solution="ch187-ex03-answer" data-mb-for="ch187-ex03">

**187.3** 闭区间 $F_n$ 非空、递减，因此任意有限多个的交就是最大指标对应区间，非空，故具有有限交性质。任选 $x_n\in F_n$，则 $|x_n|\le1/n$，因此 $x_n\to0$；也可由 $|x_m-x_n|\le2/j$（$m,n\ge j$）看出是 Cauchy 序列，用实线完备性取得极限。因每个 $F_j$ 闭、包含充分靠后的 $x_n$，极限属于所有 $F_j$。另一方面直径 $\operatorname{diam}F_j=2/j\to0$，任意两个公共点的距离必须为零，故公共点唯一。由 $0\in F_j$ 对所有 $j$ 成立可确定其为0。

</div>

<div data-mb-solution="ch187-ex04-answer" data-mb-for="ch187-ex04">

**187.4** 在 $(0,1)$ 的相对拓扑中，$F_n=(0,1/n]$ 为闭集，因为它是 $(0,1)$ 与实线闭集 $[0,1/n]$ 的交。各 $F_n$ 非空递减，具有有限交性质；但若某个 $x>0$ 属于所有 $F_n$，就需 $x\le1/n$ 对所有 $n$ 成立，矛盾。因此总交为空。给定第 $j$ 层球半径 $r_j=2^{-j-1}$，取 $n$ 足够大使 $1/n<r_j$，则 $F_n$ 包含在 $(0,1)$ 中以 $1/(2n)$ 为中心、半径 $r_j$ 的相对开球内。于是闭集族满足每层的包含条件却无公共点，证明该开覆盖序列不完备，与通常度量的不完备性对应。

</div>

<div data-mb-solution="ch187-ex05-answer" data-mb-for="ch187-ex05">

**187.5** 定义
$$
\mathcal V_n=\{U_1\cap\cdots\cap U_n:U_i\in\mathcal U_i,\ 1\le i\le n\}
$$
（可丢弃空成员）。有限交开，且每个点在各层至少属于一个开覆盖成员，所以一定属于某个这样的交，$\mathcal V_n$ 为开覆盖。任意 $V\in\mathcal V_n$ 包含于其第 $n$ 个因子 $U_n$，故它细化 $\mathcal U_n$，由前题保持完备性。又每个 $n+1$ 项的交包含于将最后一个因子去掉的前 $n$ 项交，它属于 $\mathcal V_n$，故 $\mathcal V_{n+1}$ 细化 $\mathcal V_n$。从而得到逐层递细的完备序列。

</div>

## 第一百八十八章

<div data-mb-solution="ch188-ex01-answer" data-mb-for="ch188-ex01">

**188.1** 由于 $U$ 开，$X\setminus U$ 闭；而 $f$ 为闭映射，所以 $f(X\setminus U)$ 闭，从而 $V=Y\setminus f(X\setminus U)$ 开。因整个 $f^{-1}(\{y\})$ 包含于 $U$，没有 $X\setminus U$ 中的点被送到 $y$，所以 $y\notin f(X\setminus U)$，即 $y\in V$。若 $x\in f^{-1}(V)$ 却 $x\notin U$，则 $f(x)\in f(X\setminus U)$，与 $f(x)\in V$ 矛盾。所以 $f^{-1}(V)\subseteq U$，正是所需的邻域控制。

</div>

<div data-mb-solution="ch188-ex02-answer" data-mb-for="ch188-ex02">

**188.2** 因 $X$ 紧，任一闭集 $F\subseteq X$ 紧，连续像 $f(F)$ 紧，在 Hausdorff 的 $Y$ 中闭，所以 $f$ 闭。对每个 $y\in Y$，单点集 $\{y\}$ 闭，纤维 $f^{-1}(\{y\})$ 为紧 $X$ 的闭子集，故紧。结合连续、满射的假设，$f$ 为完美满射。且 $Y$ 作为 $X$ 的连续像也是紧 Hausdorff，所以两空间均完全正则。$X$ 紧 Hausdorff 故 Čech 完备，定理188.2给 $Y$ 同样 Čech 完备；当然由 $Y$ 本身紧 Hausdorff 也可以直接得到该结论。

</div>

<div data-mb-solution="ch188-ex03-answer" data-mb-for="ch188-ex03">

**188.3** 投影连续、满射，因为 $[0,1]$ 非空。对每个 $y$，纤维 $\{y\}\times[0,1]$ 同胚于紧区间，故紧。由第100章紧因子闭投影定理，若 $F\subseteq Y\times[0,1]$ 闭，则其在 $Y$ 的投影闭；因此投影为闭映射，综上完美。假定 $Y$ 完全正则 Hausdorff，则积空间亦完全正则 Hausdorff。应用定理188.2，即得 $Y\times[0,1]$ Čech 完备当且仅当 $Y$ Čech 完备。这里反向在一般积保持定理中没有自动给出，使用的是完美满射的双向保持性质。

</div>

<div data-mb-solution="ch188-ex04-answer" data-mb-for="ch188-ex04">

**188.4** 记离散定义域为 $D$。恒等集合映射 $f:D\to\mathbb Q$ 是满射；目标任一开集的逆像为 $D$ 的某个子集，因离散拓扑而开，所以连续。每个纤维是单点，紧。它却不是闭映射：$S=\{1/n:n\ge1\}$ 在 $D$ 中闭，像仍为这一集合，在通常有理数拓扑下以0为极限点而不包含0，所以不闭。因此缺少完美映射的闭性。定义域 $D$ 局部紧 Hausdorff 故 Čech 完备，而通常 $\mathbb Q$ 不 Baire 故不是 Čech 完备，与定理188.2并不矛盾。

</div>

<div data-mb-solution="ch188-ex05-answer" data-mb-for="ch188-ex05">

**188.5** 两空间可度量，所以都是完全正则 Hausdorff。由定理186.3，可度量空间完全可度量当且仅当它 Čech 完备。再由完美映射的双向保持定理188.2，
$$
X\text{ 完全可度量}
\Longleftrightarrow X\text{ Čech 完备}
\Longleftrightarrow Y\text{ Čech 完备}
\Longleftrightarrow Y\text{ 完全可度量}.
$$
这些等价性均是关于空间拓扑的性质，所说“完全可度量”只是存在一个诱导该拓扑的完备度量。定理并没有比较某两个预先给定的距离，所以不保证映射前后任意相容度量都完备。例如通常开区间的距离不完备，但它依然完全可度量。

</div>

## 第一百八十九章

<div data-mb-solution="ch189-ex01-answer" data-mb-for="ch189-ex01">

**189.1** 对连续 $g:K\to[0,1]$，零点集为 $Z(g)=\bigcap_{n\ge1}g^{-1}([0,1/n))$，因为非零正值总会超过某个 $1/n$。每个相对区间 $[0,1/n)$ 开，故零点集为 $G_\delta$。若子空间 $X$ 为 $G_\delta$ 稠密，则当然与每个非空零点集相交。反过来若 $X$ 与所有非空零点集相交，任给非空 $G_\delta$ 集 $G$，任选其中点并用引理189.1找到包含该点的零点集 $Z(g)\subseteq G$。由假设 $X\cap Z(g)\ne\varnothing$，从而 $X\cap G\ne\varnothing$。所以两性质等价。

</div>

<div data-mb-solution="ch189-ex02-answer" data-mb-for="ch189-ex02">

**189.2** 函数 $h$ 连续且取值在 $(0,1]$，故由 Stone–Čech 延拓性质存在连续 $\bar h:\beta\mathbb R\to[0,1]$。又 $h(n)=1/(1+n)\to0$，故其下确界为0；延拓非负且保留这些值，因而在紧空间 $\beta\mathbb R$ 上取得的最小值就是0。所以 $Z(\bar h)$ 非空，是 $G_\delta$ 集，但它与原实线不交，因为每个有限实数的 $h(x)>0$。由定理189.3，实线不伪紧。也可用 $h$ 的倒数 $1+|x|$ 是连续无界函数直接得到同一结论。

</div>

<div data-mb-solution="ch189-ex03-answer" data-mb-for="ch189-ex03">

**189.3** 若某个 $z\in K\setminus X$ 满足 $\{z\}$ 为 $K$ 中 $G_\delta$ 集，则这是一个非空 $G_\delta$ 集而与 $X$ 不交。定理189.2说明伪紧空间在任意紧 Hausdorff 紧化中 $G_\delta$ 稠密，故这不可能发生。因此余部中的任何单点都不是 $G_\delta$ 单点。注意结论并非说这些点不闭：Hausdorff 情形中的单点仍闭，只是不一定能表示成可数个开集的交。闭性与 $G_\delta$ 性在这里必须区分。

</div>

<div data-mb-solution="ch189-ex04-answer" data-mb-for="ch189-ex04">

**189.4** 因 $g$ 连续，且 $X$ 伪紧，命题189.4给出 $g(X)$ 是非空紧实数子集，故有最小值 $m\in g(X)$。由于每个函数值严格正，$m$ 为严格正数。也可用倒数：$1/g$ 连续且由伪紧性有界，故 $g$ 一致下有正界，再利用像紧性得到取得最小值。而仅仅 $g$ 有界时，取 $X=(0,1)$、$g(x)=x$，它严格正且有界，但下确界为0且不取到，故无法保证严格正的最小值。

</div>

<div data-mb-solution="ch189-ex05-answer" data-mb-for="ch189-ex05">

**189.5** 因 $f(X)=(0,1)$，每个 $f(x)>0$，所以 $g(x)=1/f(x)$ 在整个 $X$ 上连续实值。对任意 $N\ge2$，存在 $x_N\in X$ 使 $f(x_N)=1/N$，从而 $g(x_N)=N$。因此 $g$ 无界，这与伪紧条件矛盾。另一种方法是由命题189.4，伪紧空间的连续实值像必须紧闭；而开区间 $(0,1)$ 虽有界却不闭，不可能作为这样一个像集。这个例子说明仅检查某个特定函数有界远不足以证明空间伪紧。

</div>

## 第一百九十章

<div data-mb-solution="ch190-ex01-answer" data-mb-for="ch190-ex01">

**190.1** 紧 Hausdorff 空间完全正则，故其所有实值函数的求值映射 $e_K:K\to\mathbb R^{\mathcal R_K}$ 为拓扑嵌入，如190.1所证明。由于 $K$ 紧，连续像 $e_K(K)$ 紧；实数直线积 Hausdorff，所以该像闭。因而 $K$ 同胚于实数积的闭子空间，按定义实紧。也可只使用有界连续函数作为坐标：这些函数已足以分离点与闭集，而所得像仍紧闭于相应实数积。无需要求实数积本身紧。

</div>

<div data-mb-solution="ch190-ex02-answer" data-mb-for="ch190-ex02">

**190.2** 实线本身就是一个以单个指标为坐标的实数积，并且作为整个空间闭，故实紧。它不是伪紧，因为恒等函数 $x\mapsto x$ 连续且无界。由190.2的结论，实紧空间自身等于其实紧化，所以 $v\mathbb R=\mathbb R$（在保持原空间同胚的意义下），它非紧。另一方面 $\beta\mathbb R$ 必为紧 Hausdorff 空间，故不能与非紧的 $\mathbb R$ 同胚。因此两个扩张在此例确实不同：实紧化保留了无界连续读数，而 Stone–Čech 紧化是紧的。

</div>

<div data-mb-solution="ch190-ex03-answer" data-mb-for="ch190-ex03">

**190.3** 首先 $\mathbb N$ 可识别为实线中的整数点集合，采用子空间拓扑确为离散，而且在 $\mathbb R$ 中闭（任何非整数实数有一个不接触整数点的小开区间）。因此它已是一个实数积的闭子空间，实紧。第二种方法是 $\mathbb N$ 为可数离散空间，故完全正则 Hausdorff，且从任意开覆盖中对每个点选一个覆盖成员，即得到至多可数子覆盖，所以它 Lindelöf。由定理190.2也得实紧性。这两种理由分别使用闭嵌入的直接模型与一般 Lindelöf 充分条件。

</div>

<div data-mb-solution="ch190-ex04-answer" data-mb-for="ch190-ex04">

**190.4** 由 $X$ 非空完全正则 Hausdorff 且 Lindelöf，定理190.2推出 $X$ 实紧，也就是 $X=vX$。另一方面 $X$ 伪紧，命题190.3推出 $vX$ 紧。因此 $X$ 与紧空间 $vX$ 同胚，故自身紧。作用分工是：Lindelöf 性使我们在实紧化的可数分离函数证明中排除了新增点；伪紧性使每个实坐标有界，从而使实紧化闭包落在紧的有界区间积中。两个条件合用才给出这里的紧性结论。

</div>

<div data-mb-solution="ch190-ex05-answer" data-mb-for="ch190-ex05">

**190.5** 若 $X$ 伪紧，对每个实坐标函数 $f$ 设置 $M_f=\sup_{x\in X}|f(x)|<\infty$。则求值像落入紧积
$$
P=\prod_{f\in C(X,\mathbb R)}[-M_f,M_f].
$$
该积在实数积中闭，所以其内包含的 $e_X(X)$ 的环境闭包 $vX$ 仍包含于 $P$。又 $vX$ 在此紧积中为闭子集，所以紧。每个坐标投影在 $vX$ 上的值绝对值仍至多 $M_f$，而在稠密 $X$ 上它恰等于 $f$，故其绝对值上确界事实上恰为 $M_f$。因此延拓不会增长该函数的取值上界，尽管可能取得原来只有极限趋近的边界值。

</div>

## 第一百九十一章

<div data-mb-solution="ch191-ex01-answer" data-mb-for="ch191-ex01">

**191.1** 由命题191.1，伪紧空间的连续满射像仍伪紧，因此 $A$ 为伪紧的实数子空间。由第114章，度量空间伪紧当且仅当紧，于是 $A$ 紧。或者直接将给定映射视为一个实值连续函数 $f:X\to\mathbb R$，其像恰为 $A$，由命题189.4，伪紧空间的每个连续实值函数像均紧。这不仅说明实数子集 $A$ 有界，还必须闭；若不闭，可以利用到缺失像点的距离倒数构造无界连续函数。

</div>

<div data-mb-solution="ch191-ex02-answer" data-mb-for="ch191-ex02">

**191.2** 区间 $[0,1]$ 非空紧，因此若 $X$ 伪紧，定理191.3直接给出 $X\times[0,1]$ 伪紧。具体而言，任一连续实函数 $f(x,t)$ 在每个竖直紧纤维上取到绝对值最大值 $h(x)=\max_{0\le t\le1}|f(x,t)|$；该最大值按定理证明随 $x$ 连续，所以在伪紧 $X$ 上有界，从而控制整个乘积上的 $f$。反向若 $X\times[0,1]$ 伪紧，连续坐标投影至 $X$ 由于区间非空而满射，所以由命题191.1，$X$ 本身伪紧。

</div>

<div data-mb-solution="ch191-ex03-answer" data-mb-for="ch191-ex03">

**191.3** 例如 $F=[0,1/2]$ 在 $[0,1]$ 中闭，其相对内部为 $[0,1/2)$，后者在 $[0,1]$ 中的闭包正好为 $[0,1/2]$，所以是非空正则闭集。另一方面，$D=\{1/2\}$ 是非空闭集，但由于在实区间拓扑中每个点的邻域都含其他点，其相对内部为空，所以内部的闭包也为空，不等于 $D$。故它不是正则闭集。两者均紧、从而伪紧，但定理191.2给出的特殊遗传性只要求正则闭子空间，不是关于任意闭子集的统一结论。

</div>

<div data-mb-solution="ch191-ex04-answer" data-mb-for="ch191-ex04">

**191.4** 任取连续实函数 $f:Y\to\mathbb R$，限制到两个子空间 $X_1,X_2$ 都连续。由它们各自伪紧，存在有限非负常数 $M_i$ 使 $|f(x)|\le M_i$ 对 $x\in X_i$ 成立。由于 $Y=X_1\cup X_2$，所以在全体 $Y$ 上有 $|f|\le\max(M_1,M_2)$，故 $Y$ 伪紧。可数并时无法保证这些界的最大值有限，例如离散的自然数空间是单点子集 $\{n\}$ 的可数并，每项紧且伪紧，但连续函数 $f(n)=n$ 无界，故总空间不伪紧。这说明“有限”是重要限制。

</div>

<div data-mb-solution="ch191-ex05-answer" data-mb-for="ch191-ex05">

**191.5** 任意离散空间的开覆盖都可被所有单点集组成的开覆盖细化，该单点族局部有限，因为每个点的单点邻域只与本身相交。因此无限离散空间仿紧。若在其中选不同点 $x_1,x_2,\ldots$，定义 $f(x_n)=n$，其余点函数值为0，则因拓扑离散，该函数连续且无界，故不是伪紧。也可直接用第114章局部有限开集族判据。若它还伪紧，由定理191.4将推出紧致；但所有单点构成的覆盖无有限子覆盖，显然不紧，故两项性质确不能同时成立。

</div>

## 第一百九十二章

<div data-mb-solution="ch192-ex01-answer" data-mb-for="ch192-ex01">

**192.1** 有限群 $G$ 无论给定何种 Hausdorff 群拓扑，对任意单位元开邻域 $U$ 都可取有限集 $F=G$，因为 $e\in U$，有 $G\subseteq FU\subseteq G$，所以式 (192.1) 满足。对于无限离散群，$\{e\}$ 是单位元开邻域。若存在有限 $F$ 使 $G=F\{e\}$，则右边就是有限集 $F$，矛盾。因此它不预紧。此证明直接使用有限平移覆盖定义，并不需要构造相容度量。

</div>

<div data-mb-solution="ch192-ex02-answer" data-mb-for="ch192-ex02">

**192.2** 取单位元0的开邻域 $U=(-1,1)$。任何有限集 $F=\{a_1,\ldots,a_k\}\subseteq\mathbb R$ 的平移并为
$$
F+U=\bigcup_{i=1}^k(a_i-1,a_i+1).
$$
它包含在有界区间 $(\min_i a_i-1,\max_i a_i+1)$ 内，不能覆盖整个无界的实线（若 $F$ 为空则更显然）。因此式 (192.1) 在这一单位元邻域失败，通常拓扑的实加法群不预紧。这与定理192.1一致，因为实线上恒等实函数连续无界，实加法群也不伪紧。

</div>

<div data-mb-solution="ch192-ex03-answer" data-mb-for="ch192-ex03">

**192.3** $\mathbb Q/\mathbb Z$ 采用从圆群 $\mathbb R/\mathbb Z$ 继承的子空间拓扑；它是紧 Hausdorff 圆群的一个子群，因此由命题192.2预紧。它在圆群中稠密而非整个圆群，因为整数模意义下的无理数类不属于它。如果它紧，则作为 Hausdorff 圆群中的紧子集应闭；稠密加闭会迫使它等于圆群，矛盾。所以它不紧。因圆群可度量，其有理数子群也可度量，而第114章说明伪紧度量空间必紧，所以该子群不是伪紧空间。这直接给出预紧不蕴含伪紧的例子。

</div>

<div data-mb-solution="ch192-ex04-answer" data-mb-for="ch192-ex04">

**192.4** 固定任意 $g\in G$，取开邻域 $gV$。若它同时与 $x_iV$ 和 $x_jV$ 相交（$i<j$），由 $V=V^{-1}$，可写 $x_i=ga,x_j=gb$，其中 $a,b\in V^2$：例如 $gv=x_iw$ 给出 $x_i=gvw^{-1}$。于是
$$
x_i^{-1}x_j=a^{-1}b\in V^4,
$$
与假设矛盾。因此 $gV$ 至多命中一个 $x_iV$。对每个点均找到这样的开邻域，故开集族局部有限。这个验证没有使用群的交换性，所有乘法保持了原有次序。

</div>

<div data-mb-solution="ch192-ex05-answer" data-mb-for="ch192-ex05">

**192.5** 由定理192.3，预紧性保证双边相容度量 $D=\max(d_L,d_R)$ 全有界。题设又假定 $(G,D)$ 完备，所以由度量空间紧致性的完备加全有界刻画，$(G,D)$ 紧。$D$ 诱导原群拓扑，因此原拓扑群紧。这里使用双边度量是为了同时控制左、右相对位移；第28章的双边完备化保证乘法及取逆连续延拓。一方面全有界性的证明通过左右有限覆盖的交同时控制 $d_L,d_R$，另一方面只有已假定相应的 $D$ 完备，才可直接使用完备全有界推出紧致，而不是默认为随便一个相容度量都完备。

</div>

## 第一百九十三章

<div data-mb-solution="ch193-ex01-answer" data-mb-for="ch193-ex01">

**193.1** 若 $G$ 交换，则对于任意 $g,x\in G$，有 $gxg^{-1}=x$。因此每个单位元开邻域都共轭不变，SIN 条件直接成立。若 $G$ 还可度量，则在单位元处有可数邻域基，定理193.3给出相容双不变度量。也可以用第27章先构造相容左不变度量：在交换群中共同左平移和共同右平移是同一个操作，因此左不变性已经蕴含右不变性。两种论证一致，且均不要求群紧或完备。

</div>

<div data-mb-solution="ch193-ex02-answer" data-mb-for="ch193-ex02">

**193.2** 离散度量满足非负、对称及分离性，三角不等式因不同点距离仅为1而显然成立。半径 $1/2$ 的开球为单点，所以其拓扑恰为离散拓扑。任何左乘或右乘固定群元素都是 $G$ 的双射，故 $x=y$ 当且仅当 $ax=ay$，也当且仅当 $xa=ya$。因此 $d(ax,ay)=d(x,y)=d(xa,ya)$，两种不变性均成立，无需群交换。有限性在此不是度量存在的必要条件；对无限离散群，同一度量也双不变，只是不预紧。

</div>

<div data-mb-solution="ch193-ex03-answer" data-mb-for="ch193-ex03">

**193.3** 更换 $x,y$ 的整数代表只会将求最小时的整数 $k$ 改变一个固定整数，故距离定义良好。共同加上任一实数代表 $a$ 后，差 $(x+a)-(y+a)=x-y$ 不变，所以同时平移保持距离；圆群交换，左右不变相同。它确为度量：非负、对称明显，最小距离为零恰在两者差为整数；将分别逼近两个最小距离的整数相加并使用实数三角不等式即得三角不等式。设 $q:\mathbb R\to\mathbb R/\mathbb Z$，则半径 $r$ 的商度量球恰为 $q((x-r,x+r))$，因为存在某个整数使代表差在半径 $r$ 内。因此这些球给出通常商拓扑的开邻域基。

</div>

<div data-mb-solution="ch193-ex04-answer" data-mb-for="ch193-ex04">

**193.4** 由左不变性，$d(x^{-1},y^{-1})=d(e,xy^{-1})$。再对两个参数同时右乘 $y$，由右不变性，
$$
d(e,xy^{-1})=d(y,x).
$$
最后由度量对称性，$d(y,x)=d(x,y)$。将三步等式合并即得
$$
d(x^{-1},y^{-1})=d(x,y).
$$
因此映射 $x\mapsto x^{-1}$ 保持所有点对距离，且它自身就是逆映射，所以确为等距变换。该证明在左右平移不变性各使用一次，不需要交换性。

</div>

<div data-mb-solution="ch193-ex05-answer" data-mb-for="ch193-ex05">

**193.5** 根据仿射群乘法与逆元公式，
$$
(a,0)(1,1/10)(a^{-1},0)
=(a,a/10)(a^{-1},0)=(1,a/10).
$$
因此当 $a$ 变大，所得纯平移参数 $a/10$ 可任意大。给定任意有限平移参数上界 $M>0$，只需取 $a>10M$，共轭所得的参数就超过 $M$。这说明任何含有 $(1,1/10)$ 的共轭不变集合都不能限制在有界的正平移参数范围内。更一般地，对任意 $t>0$ 的小平移都可用同样方式放大，这正是193.4中 SIN 条件失败的原因。

</div>

## 第一百九十四章

<div data-mb-solution="ch194-ex01-answer" data-mb-for="ch194-ex01">

**194.1** 根据 (194.1)，令取下确界的变量 $h=e\in H$，立即得到
$$
\delta(q(x),q(y))=\inf_{h\in H}d(x,yh)\le d(x,y).
$$
因此 $q$ 是1-Lipschitz。若 $H$ 非平凡，可在 $H$ 中取 $h_0\ne e$。则 $q(e)=H=q(h_0)$，故商距离为零；而原度量 $d(e,h_0)>0$。所以此时 $q$ 不可能等距。它的作用正是将每条陪集识别为一个点，因而可能严格缩小某些点对距离。

</div>

<div data-mb-solution="ch194-ex02-answer" data-mb-for="ch194-ex02">

**194.2** 在第一对陪集中，代表差为 $1/4-3/4=-1/2$，它离最近整数 $0$ 或 $-1$ 的距离都为 $1/2$，所以商距离为 $1/2$。第二对代表差为 $1/5-9/10=-7/10$，离0的距离为 $7/10$，离 $-1$ 的距离为 $3/10$，其他整数更远。因此
$$
\delta([1/5],[9/10])=\frac3{10}.
$$
两个结果都来自对整个整数子群取最小，而不是选择固定代表后的直接通常距离；第二对尤其说明跨过商群接缝的较短方向可减少距离。

</div>

<div data-mb-solution="ch194-ex03-answer" data-mb-for="ch194-ex03">

**194.3** 对 $(x_1,x_2,x_3),(y_1,y_2,y_3)\in\mathbb R^3$，沿 $H$ 改变第二个代表只会改动第三坐标，所以
$$
\delta=\inf_{t\in\mathbb R}\sqrt{(x_1-y_1)^2+(x_2-y_2)^2+(x_3-y_3-t)^2}
=\sqrt{(x_1-y_1)^2+(x_2-y_2)^2}.
$$
下确界在 $t=x_3-y_3$ 处取得。因每个陪集恰由具有相同前两个坐标的点组成，映射 $(x_1,x_2,x_3)+H\mapsto(x_1,x_2)$ 为双射，所得距离正好是通常 $\mathbb R^2$ 的 Euclidean 距离。所以它是等距同胚，并且商度量是完备、真度量。

</div>

<div data-mb-solution="ch194-ex04-answer" data-mb-for="ch194-ex04">

**194.4** 固定 $x,y$，定义 $h\mapsto d(x,yh)$，它在 $H$ 上连续（群乘法与距离都连续）。由于 $H$ 为非空紧集，该函数必取得最小值，正是式 (194.1) 的下确界；此论证不需要原度量的闭球紧。反例取实加法群 $G=\mathbb R$，度量 $d(x,y)=\min(1,|x-y|)$ 相容且双不变，但半径1闭球为全实线，非紧，故不真。取紧闭子群 $H=\{0\}$，陪集空间与 $G$ 自然同一，式 (194.1) 给 $\delta=d$，所以商度量也不真。由此可知下确界取得与商闭球紧是不同性质。

</div>

<div data-mb-solution="ch194-ex05-answer" data-mb-for="ch194-ex05">

**194.5** 选择任意代表 $x_1\in C_1$。由于 $\delta(C_j,C_{j+1})<3^{-j}$，给定 $x_j$ 后，由定义可选择代表 $x_{j+1}\in C_{j+1}$ 使 $d(x_j,x_{j+1})<3^{-j}$。因此当 $m>j$，
$$
d(x_j,x_m)\le\sum_{i=j}^{m-1}3^{-i}<\sum_{i=j}^\infty3^{-i}=\frac32\,3^{-j}.
$$
右边随 $j\to\infty$ 趋于0，故 $(x_j)$ 为 Cauchy 序列。由 $G$ 完备，它收敛至某个 $x\in G$。再用 $\delta(C_j,xH)\le d(x_j,x)$ 得 $\delta(C_j,xH)\to0$，即原陪集序列收敛。这直接展示了可求和相邻变化下的商完备性控制。

</div>

## 第一百九十五章

<div data-mb-solution="ch195-ex01-answer" data-mb-for="ch195-ex01">

**195.1** 若不同点之间距离至少为 $\eta>0$，则对任意函数 $f:X\to[0,1]$ 和任意误差阈值 $\varepsilon>0$，取 $\delta=\eta$。当 $d(x,y)<\delta$，只能有 $x=y$，所以 $|f(x)-f(y)|=0<\varepsilon$。故每个此类函数一致连续，当然也连续。于是 $\mathcal U_X=C(X,[0,1])$，Samuel 紧化和 Stone–Čech 紧化的求值坐标族完全相同，闭包构造也相同，故在固定 $X$ 的意义下同胚。这不要求原空间紧；任意无限一致离散空间也满足结论。

</div>

<div data-mb-solution="ch195-ex02-answer" data-mb-for="ch195-ex02">

**195.2** 若 $X$ 紧度量，则求值映射是连续嵌入，因此求值像紧，在积 Hausdorff 空间中闭。取其闭包不会增加点，所以 $s_dX=e(X)$ 与原空间同胚。另一方面，紧度量空间完备且全有界，其完备化就是自身；195.4的全有界结论给出 Samuel 紧化等于完备化，恰与这里相同。另外，紧度量空间的每个连续实函数均一致连续，因此它的 Stone–Čech 紧化也不增加点。

</div>

<div data-mb-solution="ch195-ex03-answer" data-mb-for="ch195-ex03">

**195.3** $(0,1)$ 的通常距离全有界，其度量完备化为闭区间 $[0,1]$。由195.4，Samuel 紧化与这个完备化保持 $(0,1)$ 同胚。取连续函数 $f(x)=(1+\sin(1/x))/2$，它在 $(0,1)$ 上有界，但不是一致连续：令 $x_n=1/(2\pi n+\pi/2)$、$y_n=1/(2\pi n+3\pi/2)$（$n\ge1$），两点距离趋于0，而函数值始终分别为1和0。故根据定理195.1，$f$ 不能连续延拓到 $s_dX$；然而它是 $[0,1]$ 值连续函数，必延拓至 $\beta X$。于是两个紧化不同。

</div>

<div data-mb-solution="ch195-ex04-answer" data-mb-for="ch195-ex04">

**195.4** 绝对值函数满足 $||x|-|y||\le|x-y|$，标量截断函数 $u(t)=\min(1,t)$ 在 $[0,\infty)$ 上为1-Lipschitz。因此复合 $f$ 满足
$$
|f(x)-f(y)|\le||x|-|y||\le|x-y|.
$$
它的 Lipschitz 常数可取1（在 $[0,1]$ 上取不同两点即达到该比值），且值域包含于 $[0,1]$。故 $f\in\mathcal U_X$，在 Samuel 紧化上的连续延拓就是 (195.2) 中第 $f$ 个坐标投影。由稠密性与 Hausdorff 目标，延拓也唯一。

</div>

<div data-mb-solution="ch195-ex05-answer" data-mb-for="ch195-ex05">

**195.5** 紧度量空间 $K$ 完备，而 $p$ 一致连续，因此由第16章的度量完备化延拓定理，$p$ 唯一一致连续延拓为 $\widehat p:\widehat X\to K$。由于 $X$ 全有界，其完备化紧，且195.4证明 Samuel 紧化正是 $\widehat X$。在这一保持 $X$ 的同胚下，定理195.2的延拓与 $\widehat p$ 都是相同稠密子空间上的同一个映射 $p$ 的连续延拓；目标 Hausdorff，故两者处处相同。这里不需要原空间 $X$ 本身完备；所有额外极限点由其完备化提供。

</div>

## 第一百九十六章

<div data-mb-solution="ch196-ex01-answer" data-mb-for="ch196-ex01">

**196.1** 通常离散度量对于不同点的距离为1。给任意实值函数和任意 $\varepsilon>0$，取 $\delta=1$，当 $d(x,y)<\delta$ 时只能 $x=y$，函数值差为0，故一致连续。因此所有连续实函数尤其一致连续，该空间为 Atsuji 空间。若集合无限，所有单点构成开覆盖，任意有限子族仅覆盖有限多个点，故无有限子覆盖，所以空间并不紧。这个例子证明 Atsuji 性严格弱于度量紧致性。

</div>

<div data-mb-solution="ch196-ex02-answer" data-mb-for="ch196-ex02">

**196.2** 在此子空间里，$1/n\to0$，故0为非孤立点；每个非零的 $1/n$ 与其最近的不同相邻项有正距离，所以孤立。每个整数 $n+2$ 与相邻整数的距离至少1，且与 $\{0\}\cup\{1/n\}$ 至少相差2，故也孤立。所以 $X'=\{0\}$，是紧集。给任意 $\varepsilon>0$，当 $1/n\ge\varepsilon$ 时只有有限多个 $n$ 可取，每个这样的点具有正隔离半径，故这些半径可取一个统一的正下界。所有整数部分的点已有统一隔离下界1。将这两类下界取最小，若前一类为空则只使用后一类，得到 $D_\varepsilon$ 在整个 $X$ 中一致隔离。由定理196.2，$X$ 为 Atsuji 空间。

</div>

<div data-mb-solution="ch196-ex03-answer" data-mb-for="ch196-ex03">

**196.3** 对每个固定 $1/n$，它与其他 $1/m$ 的最近距离为某个正数，故该点孤立。但相邻点距离
$$
\left|\frac1n-\frac1{n+1}\right|=\frac1{n(n+1)}\to0,
$$
所以不一致隔离。定义 $f(1/n)=0$ 当 $n$ 为偶数、$f(1/n)=1$ 当 $n$ 为奇数。由于 $X$ 的拓扑离散，该函数连续且取值于 $[0,1]$。相邻点的函数值差恒为1，而距离趋于0，因此它不一致连续。这直接验证条件2失败，空间不为 Atsuji；注意缺失的极限点0不属于 $X$。

</div>

<div data-mb-solution="ch196-ex04-answer" data-mb-for="ch196-ex04">

**196.4** 实线中任一点的任意邻域都含有相异点，因此 $X'=\mathbb R$，它非紧。不满足定理196.2的第一条件，故实线不是 Atsuji 空间。明确反例如连续函数 $f(x)=x^2$，取 $x_n=n,y_n=n+1/n$。则
$$
|x_n-y_n|=1/n\to0,\qquad
|f(y_n)-f(x_n)|=2+1/n^2\not\to0.
$$
因此函数不一致连续，这些点对也没有在实线上收敛的子列，与定理196.1的接近点对判据一致。

</div>

<div data-mb-solution="ch196-ex05-answer" data-mb-for="ch196-ex05">

**196.5** 反设 Atsuji 空间有一个没有极限的 Cauchy 序列 $(z_n)$。Cauchy 序列若存在收敛子列，则整个序列都会收敛到同一极限，所以本列不具有任何收敛子列。同时它不能最终常值。于是对每个 $n$，可以选择两个大于等于 $n$ 的指标 $i_n,j_n$，使 $x_n=z_{i_n}\ne y_n=z_{j_n}$；还可递归使 $i_n,j_n$ 都大于以前选出的所有指标。由 Cauchy 性 $d(x_n,y_n)\to0$，故得到接近点对序列。定理196.1保证 $(x_n)$ 有收敛子列，而它本身是原 $(z_n)$ 的子列，矛盾。所以任意 Cauchy 序列有极限，空间完备。

</div>
