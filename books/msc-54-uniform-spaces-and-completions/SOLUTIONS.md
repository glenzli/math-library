# 习题解答

## 第一章　从点对的邻近关系得到拓扑

<div data-mb-solution="usc-clipped-metric-answer" data-mb-for="usc-clipped-metric">

**解答 1.1。** 除了三角不等式，其余度量条件从 $d$ 直接保留。对 $a,b\ge0$，有 $\min(1,a+b)\le\min(1,a)+\min(1,b)$。因为若有一项至少为一，右边至少为一。否则右边是 $a+b$。应用到 $d$ 的三角不等式就得到 $d_1$ 的三角不等式。对 $0<\varepsilon<1$，$d_1(x,y)<\varepsilon$ 等价于 $d(x,y)<\varepsilon$。这些半径已分别生成两种度量一致结构，所以两结构相等。

</div>

<div data-mb-solution="usc-pseudometric-fibers-answer" data-mb-for="usc-pseudometric-fibers">

**解答 1.2。** 基本关系按任意正阈值比较第一坐标，所以它们的交是 $\{((s,t),(u,v)):s=u\}$。每个开集若含某点 $(s,t)$，就必须含沿第一坐标展开的一个伪度量球，因而含整条第一坐标为 $s$ 的竖直纤维。若同一纤维的两点在连续映射下有不同的像，Hausdorff 性给出含一个像但不含另一个像的开集。取原像得到把这两点区分开的开集，矛盾。故连续映射在每条纤维上常值。

</div>

<div data-mb-solution="usc-square-function-answer" data-mb-for="usc-square-function">

**解答 1.3。** 取 $x_j=j$、$y_j=j+1/j$（$j\ge1$）。输入差距为 $1/j\to0$，而输出差距 $|y_j^2-x_j^2|=2+1/j^2$ 始终大于二，违反一致连续性。若 $x,y\in[-M,M]$，则 $|x^2-y^2|=|x-y||x+y|\le2M|x-y|$。给输出阈值 $\varepsilon>0$，取统一的输入阈值 $\varepsilon/(2M)$ 即可。

</div>

<div data-mb-solution="usc-subspace-answer" data-mb-for="usc-subspace">

**解答 1.4。** 所有基本关系都含 $\Delta_A$，两者的交及反向关系仍通过限制得到。若 $V\circ V\subseteq U$，把 $V$ 限制到 $A\times A$ 后，合成关系时中间点也在 $A$，所以合成包含于 $U\cap(A\times A)$。基本关系的任意上集因此满足一致结构的四条条件。对 $a\in A$，该基本关系的截面恰是 $U[a]\cap A$。这些集合由命题 1.2 同时给新拓扑和 $X$ 的子空间拓扑的邻域基，故二者相同。

</div>

<div data-mb-solution="usc-equivalence-relation-answer" data-mb-for="usc-equivalence-relation">

**解答 1.5。** 记关系为 $E$。它是等价关系，故包含对角线、对称且 $E\circ E=E$，所有包含 $E$ 的关系就构成一致结构。每个 $E[x]$ 是 $x$ 所在的奇数类或偶数类。开集是这些类的并，恰为 $\varnothing$、全体奇数、全体偶数和 $\mathbb Z$。不同的两个偶数始终落在相同开集中，因此诱导拓扑不是 Hausdorff。

</div>

## 第二章　有限支撑函数如何逼近整个积

<div data-mb-solution="usc-countable-product-metric-answer" data-mb-for="usc-countable-product-metric">

**解答 2.1。** 若两对 $(x,y)$、$(y,z)$ 都在前 $m$ 个坐标相同，则 $x,z$ 也在这 $m$ 个坐标相同。等价地，第一处不同的坐标不会早于另外两对首次不同坐标中较早的一个。于是 $d(x,z)\le\max\{d(x,y),d(y,z)\}$，给出比三角不等式更强的界。对称、非负、非退化由定义直接得到。且 $d(x,y)<2^{-m}$ 当且仅当 $x,y$ 在前 $m$ 个坐标相同。任一有限坐标集都包含在某个初段里，因此这组阈值关系在积一致性和度量一致性中都构成基本关系。两结构相同。

</div>

<div data-mb-solution="usc-closed-complete-subsets-answer" data-mb-for="usc-closed-complete-subsets">

**解答 2.2。** 若 $A$ 闭，$A$ 中的 Cauchy 网由子空间关系定义也是 $X$ 中的 Cauchy 网，故在 $X$ 中收敛。闭性使其极限在 $A$，于是该网在子空间中收敛。反过来，设 $A$ 完备而 $x\in\overline A$，对每个有限 $F\subseteq I$ 取 $a_F\in A\cap U_F[x]$。有限集按包含有向，所以 $a_F\to x$，并且它是 $A$ 中的 Cauchy 网。由完备性它在 $A$ 收敛到某点，在大空间中的极限也相同。由分离性得到这个点就是 $x$，所以 $A$ 闭。

</div>

<div data-mb-solution="usc-discrete-output-answer" data-mb-for="usc-discrete-output">

**解答 2.3。** 离散值域的对角线本身是基本邻近关系。故一致连续蕴含存在某个 $U_F$ 使在 $F$ 上相等的输入有相同的函数值，即函数只依赖 $F$ 上的数据。反过来，对这样的函数，$U_F$ 已经使两点的像相等，因此对所有输出邻近关系都可使用它。在 $D$ 上同样用限制的 $U_F$，得到同一个判据。任给 $x\in X$，令 $\bar f(x)=f(x^F)$。它只依赖 $F$，因而一致连续，且对 $x\in D$ 给出 $f(x)$。连续扩张的唯一性也由定理 2.4 得到。

</div>

<div data-mb-solution="usc-binary-series-answer" data-mb-for="usc-binary-series">

**解答 2.4。** 若两个有限支撑函数在前 $m$ 个坐标上一致，像的差距至多

$$
\sum_{i>m}2^{-i}|x(i)-y(i)|\le\sum_{i>m}2^{-i}=2^{-m}.
$$

对任意阈值可取足够大的 $m$，故 $f$ 一致连续。对 $x\in X$，相同的级数绝对收敛，并且同一尾项估计保持成立。因此它在 $X$ 上也一致连续，并扩张原函数。由 $D$ 稠密或定理 2.4，扩张唯一。

</div>

<div data-mb-solution="usc-nonsequential-approximation-answer" data-mb-for="usc-nonsequential-approximation">

**解答 2.5。** 对有限 $F$，其指示函数 $\mathbf 1_F$ 属于 $D$，在 $F$ 上与全一函数一致。故全一函数的每个基本邻域遇到 $D$，且网 $F\mapsto\mathbf 1_F$（按包含有向）收敛到它。任一 $D$ 中的序列的所有支撑之并却是可数集。取并外的坐标 $i$，每项在该处都为零，因而该序列始终不进入要求第 $i$ 个坐标为一的邻域。故不存在这样的收敛序列。

</div>
