# 第十章　局部上同调怎样读出面环的深度

一个满三角形加上一条尾边，整体没有洞，面环却不一定有与最大面大小相同的深度。要看到问题，应把眼光移到尾边附近：尾边是极大面，但只有两个点。在局部上同调里，可以通过令这两个变量的次数为负，把该处的链接单独取出来。留下的是只含空面的复形，在约化上同调的 $-1$ 次还有一维信息。

[第五章](05_hochster_formula_and_induced_cohomology.md)从诱导子复形读 Betti 数，[第九章](09_squarefree_stability_and_shifted_complexes.md)比较了对偶理想的线性分解和链接的低次消失。这里证明另一条桥梁：链接的低次消失如何直接决定原面环的深度。

## 10.1　先看把哪些变量变成可逆

设 $\Delta$ 是标签集 $[n]$ 上的有限含空面复形，$R=k[\Delta]=k[x_1,\ldots,x_n]/I_\Delta$，其中 $k$ 是域。以下同样用 $x_i$ 表示余类，记 $\mathfrak m=(x_1,\ldots,x_n)$。对 $F\subseteq[n]$，令 $x_F=\prod_{i\in F}x_i$。$R_{x_F}$ 表示使 $x_F$ 可逆的局部化，故对每个 $i\in F$，$x_i$ 也可逆。$F=\varnothing$ 时 $R_{x_F}=R$；$F$ 不是面时 $x_F=0$，该局部化为零环。

**定义 10.1（带增广项的 Čech 复形）。** 第 $p$ 个上链群为
$$
C^p=\bigoplus_{\substack{F\subseteq[n]\\|F|=p}}R_{x_F},\qquad 0\le p\le n.
$$
从 $F$ 的分量到 $F\cup\{j\}$ 的分量取自然局部化映射，乘符号 $(-1)^{\nu_F(j)}$，其中 $\nu_F(j)=|\{i\in F:i<j\}|$；对 $j\notin F$ 求和即得 $d:C^p\to C^{p+1}$。添两个不同标签的两种顺序给出相同的局部化映射，且符号反号，所以 $d^2=0$。记上同调为 $H^p_{\mathfrak m}(R)$。

这里使用两个标准代数事实。其一，有限生成理想的局部上同调可用上述带增广项的 Čech 复形计算，见 [Stacks Project 关于局部上同调的 §47.9](https://stacks.math.columbia.edu/tag/0952)。其二，Noether 局部环上有限非零模的深度，等于以极大理想为支撑的第一个非零局部上同调次数；深度也可定义为该极大理想中的最长模正则序列长度，见 [Stacks Project 引理 47.11.1](https://stacks.math.columbia.edu/tag/0AVZ)。对本章的 $R$，先局部化到 $\mathfrak m$ 不改变有关局部上同调的消失性：这些群是 $\mathfrak m$-幂挠的，若 $s\notin\mathfrak m$，$s$ 在 $R/\mathfrak m^k$ 上可逆，故每个被 $\mathfrak m^k$ 消去的元素都不因局部化丢失。我们把这两项作为先修；下面的多分次计算不依赖现成的面环上同调公式。

## 10.2　负次数固定一个面，正次数给出可消去的配对

给每个 $x_i$ 赋多次数 $e_i$，在 $C^\bullet$ 中允许整数坐标的多次数。对 $\mathbf a\in\mathbb Z^n$，记
$$
N=\{i:a_i<0\},\qquad P=\{i:a_i>0\}.
$$

**引理 10.2（一个局部化的多次数）。** $(R_{x_F})_{\mathbf a}$ 恰在 $N\subseteq F$ 且 $F\cup P\in\Delta$ 时一维，基向量可记为 $x^{\mathbf a}$，其余为零。若某个局部化映射两端的这两个向量空间都非零，则在这组基中映射系数为 $1$。

**证明。** 将分式写成分母 $x_F^t$（$t$ 可以任意增大）、分子次数 $\mathbf a+t\mathbf 1_F$ 的形式。如果负次数发生在 $F$ 之外，无论取多大的 $t$ 都无法形成分子单项式。否则取足够大的 $t$，使 $F$ 内的分子指数都为正，分子的支撑正好是 $F\cup P$。[第一章](01_introduction_to_combinatorial_commutative_algebra.md)的单项式基命题说明，当这个支撑为面，该多次数恰有一个基项；再增大 $t$ 也保持同一支撑和非零性。若支撑不是面，增大 $t$ 后分子消失，原分式为零。局部化映射只把同一个分式当作在更大的局部化中读取，若它仍非零，得到同名基项及系数 $1$。

**定理 10.3（链接形式的多分次局部上同调）。** 若 $P\ne\varnothing$ 或 $N\notin\Delta$，则 $H^p_{\mathfrak m}(R)_{\mathbf a}=0$ 对一切 $p$ 成立。若 $P=\varnothing$ 且 $N\in\Delta$，则
$$
H^p_{\mathfrak m}(R)_{\mathbf a}\ \cong\
\widetilde H^{\,p-|N|-1}(\operatorname{lk}_\Delta N;k).
\tag{10.1}
$$
这里 $\operatorname{lk}_\Delta N=\{U\subseteq[n]\setminus N:U\cup N\in\Delta\}$，空面的链接是 $\Delta$ 自己。

**证明。** 若 $N$ 不是面，引理 10.2 中的条件不可能成立。再设 $P\ne\varnothing$，固定 $j\in P$。多次数切片内以 $b_F$ 表示仍存的单位基项。加入或删去 $j$ 不改变「包含 $N$」和「$F\cup P$ 是面」这两个要求，所以 $F$ 和 $F\cup\{j\}$ 成对出现。定义降一度的映射 $h(b_F)=(-1)^{\nu_F(j)}b_{F\setminus\{j\}}$ 当 $j\in F$，否则为零。若 $j\notin F$，在 $hd$ 中仅先添 $j$ 再删 $j$ 的项留下，等于 $b_F$。若 $j\in F$，$dh$ 中先删再添 $j$ 仍留下 $b_F$；对于另一个可添标签 $i\ne j$，先添 $i$ 再删 $j$ 与先删 $j$ 再添 $i$ 的两项反号，因为 $i<j$ 与 $j<i$ 恰有其一。若目标项不存，两项都没有。于是 $dh+hd=\mathrm{id}$，对应上同调为零。

若 $P=\varnothing$ 且 $N$ 是面，引理中的基项正是 $F=N\cup U$，$U\in\operatorname{lk}_\Delta N$。当 $|F|=p$，$|U|=p-|N|$，[第五章](05_hochster_formula_and_induced_cohomology.md)的约化上链次数为 $|U|-1$。为核对添点符号，将基项换为
$$
b_{N\cup U}\longmapsto
(-1)^{\sum_{i\in U}\nu_N(i)}\,U^*.
$$
添 $j$ 时，原符号比链接的符号多出 $(-1)^{\nu_N(j)}$，这正被换基在 $U$ 与 $U\cup\{j\}$ 间的同一个因子消去。因此链群和上边界都对应，便得 (10.1)。$U=\varnothing$ 时得到第 $-1$ 次的上链，不应删掉。

## 10.3　比较最大的面和最早出现的上同调

令 $d=\max_{F\in\Delta}|F|$。面环的 Krull 维数（也就是 $\dim R_{\mathfrak m}$）为 $d$。为核查这一点，对每个极大面 $\sigma$，设 $P_\sigma=(x_i:i\notin\sigma)\subseteq k[x_1,\ldots,x_n]$。从单项式的支撑可见 $I_\Delta=\bigcap_\sigma P_\sigma$：一个单项式在所有这些坐标理想里，恰表示它的支撑没有被任何极大面包含。含 $I_\Delta$ 的素理想至少包含其中一个 $P_\sigma$，因为这些理想的乘积已在交里。所以任意一条在商环中的素理想链，提升后能放到某个商 $k[x_1,\ldots,x_n]/P_\sigma$ 中比较，长度不超过 $|\sigma|\le d$。反过来，取一个大小为 $d$ 的极大面，在对应的 $d$ 变量多项式环中逐个添坐标变量，得到一条长度 $d$ 的链，且最后落在齐次极大理想。局部化到 $\mathfrak m$ 后仍保留这条链，结论成立。

**定理 10.4（Reisner 判据）。** 面环 $R$ 在齐次极大理想处是 Cohen–Macaulay 的，即 $\operatorname{depth}R_{\mathfrak m}=d$，当且仅当对每个面 $N\in\Delta$，
$$
\widetilde H^j(\operatorname{lk}_\Delta N;k)=0
\quad\text{对所有 }j<d-|N|-1.
\tag{10.2}
$$
这必然要求 $\Delta$ 是纯复形，即所有极大面的大小相同；若已知纯性，$d-|N|-1$ 恰为该链接的维数。

**证明。** 由深度的局部上同调刻画，需要且只需要 $H^p_{\mathfrak m}(R)=0$ 对 $p<d$ 成立。第 $d$ 次确有非零项：任选大小为 $d$ 的面 $F$，令 $\mathbf a$ 在 $F$ 上为 $-1$、在其余坐标为 $0$。因 $F$ 是极大面，其链接只有空面，在 $-1$ 次的约化上同调为 $k$；式 (10.1) 给 $H^{d}_{\mathfrak m}(R)_{\mathbf a}\cong k$。这也包括 $d=0$，此时面环就是 $k$。对于更低的 $p$，定理 10.3 排除了有正坐标的次数和 $N$ 不是面的次数，留下的条件正是将 $j=p-|N|-1$ 代入 (10.2)。每个面 $N$ 都可以取在它上面次数为 $-1$，所以没有漏掉哪一个链接。低于 $-1$ 的次数本来就为零。

若有大小小于 $d$ 的极大面，它的链接同样只有空面，$-1<d-|N|-1$，所以产生一个低于 $d$ 的非零局部上同调，违反 (10.2)。反之，在纯复形中，含 $N$ 的极大面去掉 $N$ 后给链接的极大面，故链接维数为 $d-|N|-1$。这是 [Hochster 讲义中 Reisner 判据](https://sites.lsa.umich.edu/hochster/wp-content/uploads/sites/1337/2024/08/comb2.pdf#page=8)的多分次表述。在第九章的纯且非全单纯形条件下，结合该章 (9.3)，也就得到这一消失条件与对偶理想相应线性分解的联系。

**例题 10.5（纯图）。** 若复形所有极大面都是边，则 $d=2$。空面的链接就是整张图，(10.2) 要求其约化零次上同调为零，即图连通；$-1$ 次已经因有顶点而消失。每个单点的链接有顶点，故所要求的 $-1$ 次亦为零。每条边是极大面，只要求低于 $-1$ 次的群为零。于是纯图的面环是 Cohen–Macaulay 当且仅当图连通。连通的图可以有圈：其一次约化上同调处在允许的顶次数，不能因为有圈就判为不满足条件。

## 习题

[查看本章题解](SOLUTIONS.md#第十章)

<div data-mb-exercise="ch10-ex01">

**练习 10.1。** 设 $\Delta$ 是边 $12,23$ 组成的路径。分别求次数 $(-1,0,1)$、$(1,-1,0)$、$(0,-1,0)$ 的 Čech 切片的非零链项、映射与上同调。对第三个次数用链接核对上同调。

</div>

<div data-mb-exercise="ch10-ex02">

**练习 10.2。** 对 $d\ge1$，设 $\Delta=2^{[d]}$ 是全单纯形。找出所有使局部上同调非零的多次数与上同调次数。说明这是多项式环的情形。

</div>

<div data-mb-exercise="ch10-ex03">

**练习 10.3。** 两条不相交的边 $12,34$ 给出一个纯复形。求其面环在齐次极大理想处的维数及深度，并指定一个最早出现非零上同调的多次数。

</div>

<div data-mb-exercise="ch10-ex04">

**练习 10.4。** 取三角形边界 $\Delta$，逐类检查空面、顶点、边的链接，判定面环是否 Cohen–Macaulay。再算 $H^2_{\mathfrak m}(R)_{\mathbf 0}$ 的维数。

</div>

<div data-mb-exercise="ch10-ex05">

**练习 10.5。** 令极大面为 $123$ 与 $14$。说明整体的约化上同调都为零仍不足以判为 Cohen–Macaulay，给出一个非零的低次局部上同调，并算出深度。

</div>
