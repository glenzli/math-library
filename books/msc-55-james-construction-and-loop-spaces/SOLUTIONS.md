# 习题解答

## 第一章　按标记串长度过滤约化积

<div data-mb-solution="jcl-three-discrete-letters-answer" data-mb-for="jcl-three-discrete-letters">

**解答 1.1。** 约化串只用 $a,b$，所以长度为 $i\in\{0,1,2,3\}$ 时有 $2^i$ 个，空串也算在其中。总数是 $1+2+4+8=15$。例如 $(a,e,b)$ 与 $(e,a,b)$ 都约化为 $ab$。拼接 $a$ 再拼接 $b$ 给 $ab$，反过来给 $ba$，两串没有可删除的标记且相异。

</div>

<div data-mb-solution="jcl-second-stage-fold-answer" data-mb-for="jcl-second-stage-fold">

**解答 1.2。** 从不交并 $(X\times X)\sqcup X$ 出发，把 $(x,e)$、$(e,x)$ 与第二项中的 $x$ 都识别。对 $X\times X$ 用 $q_2$、对第二项用单标记串映射，两边在识别的点上一致，所以诱导到 $J_2(X)$ 的连续映射。它是双射，因为长度为二的串只有乘积中两个坐标都非基点的代表，较短串都在第二项中有唯一代表。粘合空间紧，$J_2(X)$ 为 Hausdorff，因而该映射是同胚。第二项的像就是 $J_1(X)$。再压缩它，则乘积的两条坐标轴的并都变成同一个点，所得正是 $X\wedge X$。

</div>

<div data-mb-solution="jcl-open-top-length-answer" data-mb-for="jcl-open-top-length">

**解答 1.3。** 当且仅当元组没有基点标记时，它的约化串长为 $m$。每个这样的元组是自己等价类的唯一成员，故限制映射双射。它还连续且开。实际上 $(X\setminus\{e\})^m$ 在 $X^m$ 中开，所以其任一相对开集在整个乘积中也开。该开集是等价饱和的，因为其中每个等价类都是单点。因此它在商中的像开，得到同胚。若只有双射而缺少这种拓扑控制，逆映射未必连续。

</div>

<div data-mb-solution="jcl-based-map-filtration-answer" data-mb-for="jcl-based-map-filtration">

**解答 1.4。** 对元组逐坐标施 $f$，并把结果中的基点删去。若两元组约化串相同，它们只差基点的位置，且这些基点的像仍是基点，所以结果约化后也相同。由商拓扑得到连续的 $J_m(f)$。$f$ 可能把更多标记送到基点，但不会增加长度，故映射保持较短的阶段。又因 $f^m$ 把胖楔积送入目标的胖楔积，在两边压去较短串后，映射正是由 $f^m$ 在压缩积上诱导的 $f^{\wedge m}$。

</div>

<div data-mb-solution="jcl-wedge-circles-smash-answer" data-mb-for="jcl-wedge-circles-smash">

**解答 1.5。** 每个圆由一个区间把左右端都送到共同基点得到。在乘积中选择第一因子的一条区间和第二因子的一条区间，有四种有序选择，每种对应一个正方形。两条区间若不同，它们的内部在 $X$ 中互不相交，所以四个正方形的内部也互不相交。而每个正方形的边界都有一个坐标是区间端点，在 $X\wedge X$ 中统统成为同一个基点。因此每块经商变成一个 $S^2$，四块仅在基点相接。从四个球面楔和到压缩积的映射是连续双射，定义域紧而值域为 Hausdorff，故为同胚。由这个粘合模型得到四个二维胞腔以及一个公共零维胞腔。

</div>

## 第二章　从球面的一个胞腔读出环路空间的同调

<div data-mb-solution="jcl-euler-odd-even-answer" data-mb-for="jcl-euler-odd-even">

**解答 2.1。** 对 $J_3(S^2)$，非零同调出现在 $0,2,4,6$ 维，均为 $\mathbb Z$。四个胞腔都是偶数维，Euler 示性数为 $4$。对 $J_2(S^3)$，胞腔在 $0,3,6$ 维各一个，交错和是 $1-1+1=1$。

</div>

<div data-mb-solution="jcl-loop-sphere-degrees-answer" data-mb-for="jcl-loop-sphere-degrees">

**解答 2.2。** 取 $d=3$，这段范围内 $0,3,6,9$ 维同调各为 $\mathbb Z$，其他维数为零。$J_2(S^3)$ 的胞腔在 $0,3,6$ 维，它们的同调生成元经阶段包含和 James 比较映射送至对应的环路空间生成元。九维生成元需要长度三的阶段，因为长二阶段还没有该维胞腔，且其九维同调为零。

</div>

<div data-mb-solution="jcl-top-cell-collapse-answer" data-mb-for="jcl-top-cell-collapse">

**解答 2.3。** 在 $H_2$ 上映射为零，因为目标 $S^6$ 的二次同调为零，也可从二胞腔被压入基点看出。在 $H_6$ 上映射是同构。给六维乘积圆盘选定乘积定向后，给 $S^6$ 的开六胞腔取同一个定向。商映射在该开胞腔上是带这个定向的同胚，因此把第六次胞腔链生成元送到生成元。同调边界为零，得到同调上的生成元对应。

</div>

<div data-mb-solution="jcl-circle-square-boundary-answer" data-mb-for="jcl-circle-square-boundary">

**解答 2.4。** 正方形的两个坐标分别给两个圆的元组标记。沿四条边走时，总有一个坐标是端点，会被删去，另一坐标给圆上的相应标记。以底边从左向右，再沿右边向上的方向绕边界，底边和右边都按正向走一圈，顶边与左边都按反向走一圈。因此度数为 $1+1-1-1=0$。这是二维胞腔边界的系数。唯一的一维胞腔的两个端点都粘到同一个零维胞腔，故它的边界也为零。于是 $H_k(J_2(S^1);\mathbb Z)$ 在 $k=0,1,2$ 时各为 $\mathbb Z$，其他维为零。

</div>

<div data-mb-solution="jcl-reflection-sign-answer" data-mb-for="jcl-reflection-sign">

**解答 2.5。** 反射保存圆盘边界，所以诱导保持基点的 $f$。在第 $i$ 层的新开胞腔中，它逐一反射 $i$ 个圆盘块的第一坐标。每块的行列式符号是 $-1$，所以乘积上的定向符号是 $(-1)^i$。因此它在该层的胞腔链生成元上乘以此符号。因 $d\ge2$，整个胞腔链复形的边界为零，所算的链群作用就是对应的同调作用。

</div>
