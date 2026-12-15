# 第十三章　Boolean 代数与 Stone 对偶

在一个有开闭集基的紧空间里，每个点都决定哪些开闭集包含它。有限个这类判断可以交在一起，任一个开闭集或它的补都必须被选中。若把点遗忘、只留下开闭集之间的并交补运算，还能不能把所有点找回来？Stone 对偶的构造从这些判断的相容性重建点，再让代数中的每个元素回到一个开闭集。

## 13.1 Boolean 代数和它的超滤子

这里的 Boolean 代数 $B$ 指带最小元 $0$、最大元 $1$ 和取补 $\neg$ 的分配格，满足 $b\wedge\neg b=0$、$b\vee\neg b=1$。偏序可由 $b\le c$ 当且仅当 $b\wedge c=b$ 描述。允许 $0=1$ 的单元代数。空间开闭集组成代数 $\operatorname{Clop}(X)$，运算分别为交、并与补。Boolean 同态保存两个二元运算、补、最小元和最大元。

把第 4 章的滤子改用格偏序描述，得到 $B$ 的滤子：包含 $1$、排除 $0$，向上封闭，且对有限交封闭。有限交不为零的一族元素可生成滤子，极大滤子的 Zorn 证明与集合滤子相同。对超滤子 $u$ 和 $b\in B$，恰有 $b,\neg b$ 中一个属于 $u$。若 $b$ 不在 $u$ 而每个 $c\in u$ 都满足 $c\wedge b\ne0$，把 $b$ 加入仍能生成滤子，矛盾。否则某个 $c\in u$ 满足 $c\wedge b=0$，由分配律
$$
c=c\wedge(b\vee\neg b)=(c\wedge b)\vee(c\wedge\neg b)
$$
可知 $c\le\neg b$，所以 $\neg b\in u$。同时包含两者会包含 $0$。反过来，满足此二选一性质的滤子必极大，因为真扩张加入的新元素与原有的补相冲突。

## 13.2 从代数构造空间

令 $\operatorname{Stone}(B)$ 是 $B$ 的超滤子集合，对每个 $b$ 写 $[b]=\{u:b\in u\}$。有
$$
[0]=\varnothing,\quad [1]=\operatorname{Stone}(B),\quad
[b\wedge c]=[b]\cap[c],\quad [\neg b]=\operatorname{Stone}(B)\setminus[b].
$$
这些集合构成一个开集基，且都有开补。不同超滤子在某个 $b$ 上判断不同，故被 $[b]$ 和 $[\neg b]$ 分开。若一族基开集 $[b_i]$ 覆盖却无有限子覆盖，所有 $\neg b_i$ 的有限交必非零，因为每个有限子覆盖的失败由一个同时避开这几项的超滤子见证。延伸成超滤子便得到避开全部 $[b_i]$ 的点，矛盾。任意开覆盖可细化成基开集覆盖，再抽取有限个原成员。因此 $\operatorname{Stone}(B)$ 紧 Hausdorff。

$b\mapsto[b]$ 是代数同态，保交与补即保并。若 $b\ne c$，$b\wedge\neg c$ 与 $c\wedge\neg b$ 至少一个非零，把它延伸成超滤子便区分了 $b,c$。故它单射。任一开闭子集为紧空间中的闭集，因而可由有限个包含在其中的基开集覆盖，写成 $[b_1\vee\cdots\vee b_n]$，故同态满射。单元代数没有超滤子，其 Stone 空间为空，结论照样成立。

## 13.3 从空间重建点和映射

设 $X$ 紧 Hausdorff 且有开闭基。把 $x$ 送到包含 $x$ 的全体开闭集 $u_x$。这是一只超滤子，因为每个开闭集和它的补正好有一个含 $x$。不同点由开闭基区分，故此映射单射。任给开闭代数的超滤子，其成员有限交非空，且都闭，所以由紧致性可取 $x$ 在它们的全交。每一成员含 $x$，所以该超滤子包含于 $u_x$，由极大性相等。对基开集 $[U]$ 的逆像正是 $U$，从而映射连续。它是紧空间到 Hausdorff 空间的连续双射，故同胚。

连续映射 $f:X\to Y$ 通过逆像给出从 $\operatorname{Clop}(Y)$ 到 $\operatorname{Clop}(X)$ 的 Boolean 同态。反过来，Boolean 同态 $a:B\to C$ 通过逆像将 $C$ 的超滤子送到 $B$ 的超滤子，公式为 $u\mapsto a^{-1}(u)$。保 $0,1$ 和补保证逆像确为超滤子，基开集 $[b]$ 的逆像为 $[a(b)]$，故这张反向映射连续。评估一个点是否在开闭集里，立刻可见 $f$ 在点的重建下对应上述两次逆像操作。类似地，$[a(b)]$ 的公式说明每个初始代数同态在重建时取回。这两个反向构造和自然同构给出 Stone 对偶。

具体核对这两条重建等式。对 $x\in X$ 及 $V\in\operatorname{Clop}(Y)$，$V$ 属于将 $u_x$ 沿 $\operatorname{Clop}(f)$ 取逆像所得的超滤子，当且仅当 $f^{-1}(V)\in u_x$，当且仅当 $f(x)\in V$。所以该超滤子恰为 $u_{f(x)}$。在代数方向，对 $u\in\operatorname{Stone}(C)$，条件 $a^{-1}(u)\in[b]$ 等价于 $a(b)\in u$，所以新算出的开闭集是 $[a(b)]$。由于 $b\mapsto[b]$ 与点的重建都已证明为同构，每一张原映射被这些相容等式唯一恢复。特别地，任给 Boolean 同态 $\operatorname{Clop}(Y)\to\operatorname{Clop}(X)$，先将 $x$ 送到 $u_x$，再按同态取逆像并取其唯一对应点，就得到连续映射 $X\to Y$，其开闭逆像正是给定同态。

## 13.4 离散空间的 Stone–Čech 紧化

对离散集合 $D$，令 $\beta D=\operatorname{Stone}(\mathcal P(D))$。点 $d$ 所对应的主超滤子是所有含 $d$ 的子集。它们组成 $D$ 的一个离散嵌入，因为 $[\{d\}]$ 只有该主超滤子；它们稠密，因为每个非空基开集 $[A]$ 都含来自某个 $d\in A$ 的主超滤子。

若 $f:D\to K$ 且 $K$ 紧 Hausdorff，对每个超滤子 $u$ 令 $\bar f(u)$ 为像超滤子 $f_*u$ 的唯一极限。存在性由紧致性判据得到，唯一性由 Hausdorff 分离得到。主超滤子的像就在 $f(d)$ 收敛，所以这延拓 $f$。若 $O$ 是 $\bar f(u)$ 的开邻域，取开集 $V$ 含 $\bar f(u)$ 使 $\overline V\subseteq O$。由收敛，$f^{-1}(V)\in u$。任何 $w\in[f^{-1}(V)]$ 的像超滤子包含 $V$，其极限必须在 $\overline V$ 中（否则极限的开邻域 $K\setminus\overline V$ 与 $V$ 不相交）。这证明 $\bar f$ 在 $u$ 处连续。任意两连续延拓的相等集合是到 $K\times K$ 的对角线逆像，闭且包含稠密的主超滤子，故它们处处相同。这样得到离散集合的 Stone–Čech 性质。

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
