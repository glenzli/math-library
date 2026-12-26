# 第一章　有限网格的计数怎样跨过可数分割

把 $[0,1)$ 分成 $n$ 份，选每段左端点作为网格。在任何固定区间内，网格点所占比例很容易计算。然而，可数多个事件在网格越来越细时可能彼此错开，单有每张网格上的有限可加性并不足以直接交换两个极限。我们先把挑出的有限点集组织成一族内部事件，再用一次对角选择证明这族事件的可数覆盖具有有限子覆盖。有限计数由此获得扩张为测度所需的前测度性质。

## 1.1 指标上的自由超滤与实数读数

记 $\mathbb N_+=\{1,2,\ldots\}$。其上的真滤子 $\mathcal U$ 包含全集、排除空集，对有限交封闭且向上封闭。若每个 $E\subseteq\mathbb N_+$ 恰有 $E$ 和 $\mathbb N_+\setminus E$ 中的一个属于 $\mathcal U$，称它为超滤。若还排除每个有限集合，称它为自由超滤。固定一份自由超滤 $\mathcal U$，把它的成员叫作 $\mathcal U$-大集。余有限集合都是大集。

自由超滤的存在性可以由 Zorn 引理取得。包含余有限滤子的真滤子按包含排序，一条非空链的并仍是真滤子，因此有极大元。若极大元既不含 $E$ 也不含 $E^c$，其任意成员 $D$ 都与 $E$ 相交，否则 $E^c$ 会因向上封闭而属于它。把 $E$ 添入后，用原有集合与 $E$ 的交生成更大的真滤子，矛盾。因此极大元是超滤，也因含全部余有限集合而排除有限集。

对有界实序列 $(r_n)$，它的**超滤极限**为唯一实数 $\ell$，使得每个 $\varepsilon>0$ 都有 $\{n:|r_n-\ell|<\varepsilon\}\in\mathcal U$，记作 $\lim_{\mathcal U}r_n$。为证存在性，令

$$
T=\{t\in\mathbb R:\{n:r_n\le t\}\in\mathcal U\}.
$$

集合 $T$ 非空、向上封闭，且有下界。令 $\ell=\inf T$。给定 $\varepsilon>0$，$\ell+\varepsilon/2\in T$，而 $\ell-\varepsilon/2\notin T$，由超滤的二选一性质，$\ell-\varepsilon/2<r_n\le\ell+\varepsilon/2$ 在大集上成立。这给出定义所需的邻域。不同的两个候选极限有不交的小邻域，相应大集无法同时属于滤子，故极限唯一。

若两个有界序列在大集上相等，则超滤极限相同。两序列若在大集上有 $r_n\le s_n$，则 $\lim_{\mathcal U}r_n\le\lim_{\mathcal U}s_n$，否则可用两个分离的小邻域与该大集相交而导出矛盾。实数线性运算与超滤极限交换，因为常系数线性组合的误差可以用两个序列各自的误差控制。普通收敛的序列有同一个超滤极限，因为满足误差界的指标包含一个余有限集。

## 1.2 哪些集合可以在每张网格上取代表

对每个 $n\ge1$，给定非空有限集合 $X_n$。在序列空间 $\prod_nX_n$ 上令 $(x_n)\sim(y_n)$ 当且仅当 $\{n:x_n=y_n\}\in\mathcal U$。有限交性质给出传递性，另外两条等价关系公理直接成立。令 $X=(\prod_n X_n)/{\sim}$，记序列类为 $[x_n]$。这是有限集合族构成的一个超有限集合。

若给定 $A_n\subseteq X_n$，定义**内部集合**

$$
[A_n]=\{[x_n]\in X:\{n:x_n\in A_n\}\in\mathcal U\}.
$$

若改换点的代表，新的代表与旧代表在大集上相同，故对集合的归属一致。内部集合非空当且仅当 $\{n:A_n\ne\varnothing\}\in\mathcal U$。正向由点的归属推出，反向在这个大集的各指标挑一个 $A_n$ 中的点，其余指标挑 $X_n$ 中的任意点，就构造出内部集合中的元素。

令 $\mathcal A$ 为全部内部集合。取有限交可逐指标求交，取补可逐指标求补，由超滤的二选一性质可知这两项运算与点的归属相容。因此 $\mathcal A$ 是 $X$ 上的集合代数，包含 $X=[X_n]$ 与 $\varnothing=[\varnothing]$。两个代表族 $[A_n]=[B_n]$ 当且仅当 $\{n:A_n=B_n\}\in\mathcal U$。确实，它们的对称差是 $[A_n\triangle B_n]$，用刚才的非空判据即可。

给每个内部集合 $A=[A_n]$ 赋予实数概率

$$
p_0(A)=\lim_{\mathcal U}\frac{|A_n|}{|X_n|}\in[0,1].
$$

分母始终正，且改换代表族不改变大集上的分数，因此定义良好。若 $A,B$ 不交，则 $A_n,B_n$ 在大集上不交，将有限计数等式在大集上取极限，得到 $p_0(A\cup B)=p_0(A)+p_0(B)$。$p_0(X)=1$，$p_0(\varnothing)=0$。

在均匀网格 $X_n=\{0,1,\ldots,n-1\}$ 中，令 $A_n$ 为偶数点。比值 $|A_n|/n=\lceil n/2\rceil/n$ 普通收敛到 $1/2$，故 $p_0([A_n])=1/2$。如果只选每张网格中的一个点 $x_n$，得到的内部集合 $[\{x_n\}]$ 等于单点 $\{[x_n]\}$，它的概率 $\lim_{\mathcal U}1/n$ 为零。

## 1.3 一次对角选择把所有内部条件同时实现

**引理 1.1（可数有限交性质）。** 设 $A^1,A^2,\ldots\in\mathcal A$，且对每个 $m\ge1$ 有 $\bigcap_{j=1}^m A^j\ne\varnothing$。则 $\bigcap_{j=1}^\infty A^j\ne\varnothing$。

**证明。** 取各自的代表 $A^j=[A^j_n]$。令

$$
D_m=\{n\ge m:\bigcap_{j=1}^m A^j_n\ne\varnothing\}\qquad(m\ge1),
\qquad D_0=\mathbb N_+.
$$

非空判据和 $\{n:n\ge m\}\in\mathcal U$ 保证每个 $D_m\in\mathcal U$，并且 $D_{m+1}\subseteq D_m$。对每个固定 $n$，令 $m(n)=\max\{m\ge0:n\in D_m\}$。这个最大值存在，因为 $D_0$ 包含 $n$，且 $m>n$ 时 $n\notin D_m$。若 $m(n)>0$，选 $x_n\in\bigcap_{j=1}^{m(n)}A^j_n$，否则选任一 $x_n\in X_n$。给定 $j\ge1$，在 $D_j$ 上有 $m(n)\ge j$，从而 $x_n\in A^j_n$。所以 $[x_n]\in A^j$ 对每个 $j$ 成立。$\square$

这里取得的交集可能只是 $X$ 的一个子集。引理保证交集含有点，后面用不到它是否仍为内部集合。

**推论 1.2（内部集合的可数覆盖）。** 若 $A,A^1,A^2,\ldots\in\mathcal A$，且 $A\subseteq\bigcup_{j\ge1}A^j$，则存在 $m$ 使 $A\subseteq\bigcup_{j=1}^mA^j$。

**证明。** 假如不存在这样的 $m$，则 $B^m=A\setminus\bigcup_{j=1}^m A^j$ 构成递减的非空内部集合列。由引理 1.1，其交非空，交内点属于 $A$，却不属于给定的任何覆盖集合，与覆盖假设矛盾。$\square$

## 1.4 计数赋值已经是前测度

**定理 1.3（内部代数上的计数前测度）。** 对任意这样的非空有限集合族 $(X_n)$ 与自由超滤 $\mathcal U$，$p_0$ 是 $\mathcal A$ 上总质量一的前测度。也就是说，当 $A^j\in\mathcal A$ 两两不交且 $A=\bigcup_{j\ge1}A^j$ 属于 $\mathcal A$ 时，$p_0(A)=\sum_{j\ge1}p_0(A^j)$。

**证明。** 推论 1.2 给出 $A=\bigcup_{j=1}^m A^j$ 对某个有限的 $m$ 成立。因为各 $A^j$ 两两不交，所有 $j>m$ 对应的集合必为空。有限可加性于是给出所求等式。$\square$

一般集合代数的有限可加概率未必具备此性质。例如，在 $\mathbb N_+$ 的有限余有限代数上令有限集质量为零、余有限集质量为一，就得到一个有限可加概率。全集却是无限多个单点的不交并，每个单点都具有零质量。这个分割在超有限网格的内部代数中无法覆盖整个内部全集。下一章将把前测度扩展到允许任意可数并的 $\sigma$ 代数上。

## 习题

<div data-mb-exercise="loeb-01-two-ultrafilters">

**1.1　交替序列怎样读数。** 令 $r_n=0$ 当 $n$ 为偶数，$r_n=1$ 当 $n$ 为奇数。说明可以各选一个自由超滤，使 $\lim_{\mathcal U}r_n$ 分别等于 $0$ 和 $1$。

</div>

<div data-mb-exercise="loeb-01-counting-intersections">

**1.2　半张网格上的偶数点。** 对 $X_n=\{0,\ldots,n-1\}$，令 $A_n=\{k\in X_n:k<n/2\}$、$B_n=\{k\in X_n:k\text{ 为偶数}\}$。求 $p_0([A_n]\cap[B_n])$ 与 $p_0([A_n]\cup[B_n])$。

</div>

<div data-mb-exercise="loeb-01-bounded-fiber-size">

**1.3　网格大小有界时。** 如果在某个大集上 $1\le |X_n|\le M$，其中 $M$ 是正整数，证明存在唯一的 $m\in\{1,\ldots,M\}$ 使 $\{n:|X_n|=m\}\in\mathcal U$。证明 $X$ 恰有 $m$ 个点，且每个单点的内部概率为 $1/m$。

</div>

<div data-mb-exercise="loeb-01-unbounded-grid-index">

**1.4　穿过每一个有限门槛的点。** 在 $X_n=\{0,\ldots,n-1\}$ 中，令 $A^m=[\{k\in X_n:k\ge m\}]$，其中 $m\ge1$。求 $p_0(A^m)$，构造一个落在所有 $A^m$ 内的点，并解释为何任意固定非负整数给出的最终常值点都不在此交集内。

</div>

<div data-mb-exercise="loeb-01-external-countable-union">

**1.5　有限坐标的全体是内部集合吗。** 沿用上一题的网格。对每个固定整数 $k\ge0$，令 $x^k=[\min(k,n-1)]$。证明 $S=\{x^k:k\ge0\}$ 不是内部集合，尽管它是可数多个内部单点的并。

</div>
