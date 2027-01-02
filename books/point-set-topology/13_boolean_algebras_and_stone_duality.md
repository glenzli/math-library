# 第十三章　Boolean 代数与 Stone 对偶

在具有开闭集基的紧空间中，每一点确定包含它的全部开闭集；该集合族具有有限交封闭性及对每个开闭集与其补集的二择一性质。本章引入 Boolean 代数的超滤子，建立其与具有开闭集基的紧 Hausdorff 空间的 Stone 对偶，并讨论离散空间的 Stone–Čech 紧化。

## 13.1 Boolean 代数及其超滤子

Boolean 代数 $B$ 指带最小元 $0$、最大元 $1$ 和取补 $\neg$ 的分配格，满足 $b\wedge\neg b=0$、$b\vee\neg b=1$。偏序可由 $b\le c$ 当且仅当 $b\wedge c=b$ 描述。允许 $0=1$ 的单元代数。空间的全体开闭集构成 Boolean 代数 $\operatorname{Clop}(X)$，运算分别为交、并与补。Boolean 同态保持两个二元运算、补、最小元和最大元。

用格的偏序可定义 $B$ 的滤子：包含 $1$、排除 $0$，向上封闭，且对有限交封闭。若一族元素的每个有限交均非零（空交取 $1$），取包含某个有限交的全部上界元素即可生成真滤子。所有包含给定滤子的真滤子按包含关系排序；非空链的并仍是包含该滤子的真滤子，空链以给定滤子为上界，故由 Zorn 引理存在极大滤子。对超滤子 $u$ 和 $b\in B$，恰有 $b,\neg b$ 中一个属于 $u$。若 $b$ 不在 $u$ 而每个 $c\in u$ 都满足 $c\wedge b\ne0$，加入 $b$ 后仍可生成真滤子，矛盾。否则某个 $c\in u$ 满足 $c\wedge b=0$，由分配律
$$
c=c\wedge(b\vee\neg b)=(c\wedge b)\vee(c\wedge\neg b)
$$
可知 $c\le\neg b$，所以 $\neg b\in u$。若同时包含二者，则滤子包含 $0$。反过来，满足此二选一性质的滤子必极大，因为任何真扩张新增的元素与原滤子中已有的补元素互斥。

## 13.2 Stone 空间与代数表示

令 $\operatorname{Stone}(B)$ 是 $B$ 的超滤子集合，对每个 $b$，记 $[b]=\{u:b\in u\}$。有
$$
[0]=\varnothing,\quad [1]=\operatorname{Stone}(B),\quad
[b\wedge c]=[b]\cap[c],\quad [\neg b]=\operatorname{Stone}(B)\setminus[b].
$$
这些集合构成一个开集基，且其补集也为开集。不同超滤子对某个 $b$ 的成员关系不同，因而可由 $[b]$ 和 $[\neg b]$ 分离。若一族基开集 $[b_i]$ 覆盖却无有限子覆盖，所有 $\neg b_i$ 的有限交必非零，因为任意有限个基开集不能覆盖时，存在一个不属于这些开集的超滤子。将这些补元素生成的滤子延拓为超滤子，便得到不属于任何 $[b_i]$ 的点，矛盾。任意开覆盖可细化成基开集覆盖，再取相应的有限个原覆盖成员。因此 $\operatorname{Stone}(B)$ 紧 Hausdorff。

$b\mapsto[b]$ 是代数同态，保持交与补，故也保持并。若 $b\ne c$，$b\wedge\neg c$ 与 $c\wedge\neg b$ 至少一个非零，取包含该非零元素的超滤子即可区分 $b,c$。故它单射。任一开闭子集为紧空间中的闭集，因而可由有限个包含在其中的基开集覆盖，写成 $[b_1\vee\cdots\vee b_n]$（空并取 $0$），故同态满射。单元代数没有超滤子，其 Stone 空间为空，结论仍成立。

## 13.3 Stone 对偶与自然同构

设 $X$ 紧 Hausdorff 且有开闭基。将 $x$ 映至包含 $x$ 的全体开闭集 $u_x$。该集合族包含全集而不含空集，向上封闭且对有限交封闭；每个开闭集和它的补正好有一个含 $x$，故由二择一性质它是超滤子。不同点由开闭基区分，故此映射单射。任给开闭代数的超滤子，其成员有限交非空，且都闭，故由紧致性，存在 $x$ 属于它们的交集。每一成员含 $x$，故该超滤子包含于 $u_x$，由极大性相等。对基开集 $[U]$ 的逆像正是 $U$，从而映射连续。它是紧空间到 Hausdorff 空间的连续双射，故同胚。

在上述重建框架中，设 $X,Y$ 都是有开闭集基的紧 Hausdorff 空间。连续映射 $f:X\to Y$ 通过逆像给出从 $\operatorname{Clop}(Y)$ 到 $\operatorname{Clop}(X)$ 的 Boolean 同态。反过来，Boolean 同态 $a:B\to C$ 通过逆像将 $C$ 的超滤子送到 $B$ 的超滤子，公式为 $u\mapsto a^{-1}(u)$。同态保 $0,1$、有限交和偏序，使逆像是滤子；再由保补和二选一性质知它是超滤子，基开集 $[b]$ 的逆像为 $[a(b)]$，故这张反向映射连续。评估一个点是否在开闭集里，立刻可见 $f$ 在点的重建下对应上述两次逆像操作。类似地，$[a(b)]$ 的公式说明每个初始代数同态在重建时取回。这两个反向构造和自然同构给出 Stone 对偶。

下面验证上述两条自然同构的相容性。对 $x\in X$ 及 $V\in\operatorname{Clop}(Y)$，$V$ 属于将 $u_x$ 沿 $\operatorname{Clop}(f)$ 取逆像所得的超滤子，当且仅当 $f^{-1}(V)\in u_x$，当且仅当 $f(x)\in V$。所以该超滤子恰为 $u_{f(x)}$。在代数方向，对 $u\in\operatorname{Stone}(C)$，条件 $a^{-1}(u)\in[b]$ 等价于 $a(b)\in u$，所以所得开闭集为 $[a(b)]$。由于 $b\mapsto[b]$ 与点的重建都已证明为同构，上述等式唯一恢复原映射。特别地，任给 Boolean 同态 $\operatorname{Clop}(Y)\to\operatorname{Clop}(X)$，先将 $x$ 映至 $u_x$，再按同态取逆像并取相应的唯一原空间点，就得到连续映射 $X\to Y$，其开闭逆像正是给定同态。

## 13.4 离散空间的 Stone–Čech 紧化

对离散集合 $D$，令 $\beta D=\operatorname{Stone}(\mathcal P(D))$。点 $d$ 所对应的主超滤子是所有含 $d$ 的子集。所得映射为以 $D$ 为定义域的离散嵌入，因为 $[\{d\}]$ 只有该主超滤子；所得主超滤子集稠密，因为每个非空基开集 $[A]$ 都含有对应于某个 $d\in A$ 的主超滤子。

若 $f:D\to K$ 且 $K$ 紧 Hausdorff，对每个超滤子 $u$ 令 $\bar f(u)$ 为像超滤子 $f_*u$ 的唯一极限。存在性由紧致性判据得到，唯一性由 Hausdorff 分离得到。主超滤子的像收敛于 $f(d)$，故该映射延拓 $f$。若 $O$ 是 $\bar f(u)$ 的开邻域，取开集 $V$ 含 $\bar f(u)$ 使 $\overline V\subseteq O$。由收敛，$f^{-1}(V)\in u$。任意 $w\in[f^{-1}(V)]$ 的像超滤子包含 $V$，其极限必须在 $\overline V$ 中（否则极限的开邻域 $K\setminus\overline V$ 与 $V$ 不相交）。这证明 $\bar f$ 在 $u$ 处连续。任意两连续延拓的相等集合是到 $K\times K$ 的对角线逆像，闭且包含稠密的主超滤子，故它们处处相同。由此建立离散空间的 Stone–Čech 紧化的泛性质。

## 习题

[查看本章题解](SOLUTIONS.md#第十三章)

<div data-mb-exercise="stone-finite-atoms">

**练习 13.1.** 求有限集合 $D$ 的幂集代数的 Stone 空间。

</div>

<div data-mb-exercise="stone-image-function">

**练习 13.2.** 给任意函数 $f:D\to E$，说明怎样用 Boolean 同态得到 $\beta D\to\beta E$，并检验它在主超滤子上的取值。

</div>

<div data-mb-exercise="stone-subset-closure">

**练习 13.3.** 对 $A\subseteq D$，把 $A$ 当作 $\beta D$ 中相应主超滤子的集合，求它的闭包。

</div>
