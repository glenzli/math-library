# 第十二章　解析关系中怎样为每个参数选一份见证

投影说「至少有一个见证」，却没有告诉我们怎样随参数挑见证。倘若固定住一个参数，每一步都选最小的下一个数字，看起来是天然规则。困难不在“选最小”，而在于判断某个前缀是否还能走到底：这个判断通常只有解析复杂度，未必是 Borel 的。把两件事分开，就能准确说明选择函数是在哪个 $\sigma$-代数下可测。

## 12.1　保留仍可延长的前缀

写 $\mathcal N=\mathbb N^{\mathbb N}$，$[s]=\{u\in\mathcal N:s\preceq u\}$ 表示[第一章](01_descriptive_set_theory_foundations.md)的前缀柱集。对关系 $A\subseteq X\times Y$，写 $A_x=\{y:(x,y)\in A\}$、$D=\{x:A_x\ne\varnothing\}$。一个选择函数是 $f:D\to Y$ 且 $f(x)\in A_x$；它的图恰为 $A$ 中在每个非空截面选择一点的**一致化**。

令 $\mathscr A=\sigma(\Sigma^1_1(\mathcal N))$ 为由解析集生成的 $\sigma$-代数。$\mathscr A|D=\{D\cap H:H\in\mathscr A\}$ 是它在 $D$ 上的迹。由于所有 Borel 集都解析，$\mathscr A$ 包含 Borel $\sigma$-代数；它还允许对解析条件取补，这是下面判断“此前所有较小候选都不行”实际需要的。

**引理 12.1（闭关系的贪心见证）。** 若 $C\subseteq\mathcal N\times\mathcal N$ 闭，令 $D=\pi_1(C)$。则对每个 $x\in D$，按最小数字贪心可得一个属于 $C_x$ 的见证 $u(x)$，且 $u:D\to\mathcal N$ 对 $\mathscr A|D$ 可测。

**证明。** 对有限前缀 $s$，先定义「仍有路可走」的条件
$$
P_s=\pi_1\bigl(C\cap(\mathcal N\times[s])\bigr).
$$
因 $[s]$ 开闭，右边是闭集的投影，故 $P_s$ 解析。$P_\varnothing=D$。固定 $x\in D$，从空前缀开始；若当前前缀是 $s$ 且 $x\in P_s$，至少存在一个 $j\in\mathbb N$ 使 $x\in P_{s^\frown j}$。选最小的 $j$。这样确定了 $u(x)$ 的每个数字，且对每个 $n$，$C_x$ 都与柱集 $[u(x)\upharpoonright n]$ 相交。

对固定 $x$，$C_x$ 闭；而这些柱集是 $u(x)$ 的一组递减邻域基，因此 $u(x)$ 属于 $C_x$。注意这一点用的是每个被选中的前缀都真的能接成某个见证，以及闭性让一列越来越长的前缀在极限处仍满足关系；不能用“每层有某个有限节点”来代替。

令 $D_s=\{x\in D:s\preceq u(x)\}$。由最小选择规则，
$$
D_{s^\frown j}
=D_s\cap P_{s^\frown j}\setminus\bigcup_{i<j}P_{s^\frown i}.
\tag{12.1}
$$
从 $D_\varnothing=D$ 归纳，每个 $D_s$ 在 $\mathscr A|D$ 中。任一开集是可数个柱集的并，故 $u$ 的所有开集原像可测。反过来，所选路径也是 $C_x$ 的字典序最小元素：若另一条路径更小，在首次不同的地方它本能继续，贪心却没有选择它，矛盾。

## 12.2　一般解析关系：先连同隐藏见证一起选

**定理 12.2（Jankov–von Neumann 一致化）。** 若 $A\subseteq\mathcal N\times\mathcal N$ 解析，则在 $D=\pi_1(A)$ 上存在 $\mathscr A|D$-可测的选择函数。用标准 Borel 空间的闭 Baire 模型表述时，同一结论也适用于任意两个标准 Borel 空间。

**证明。** 由[第三章](03_analytic_sets_and_universal_projection.md)的定义，存在闭关系 $F\subseteq\mathcal N^3$，使 $(x,y)\in A$ 等价于存在 $w$ 满足 $(x,y,w)\in F$。将 $(y,w)$ 的两条序列分别放到偶数与奇数坐标，由此得到 $\mathcal N^2\cong\mathcal N$ 的同胚。因此 $F$ 可看作闭关系 $C\subseteq\mathcal N\times\mathcal N$，其投影恰是 $D$。对 $C$ 应用引理 12.1，得到同时包含目标 $y$ 与隐藏见证 $w$ 的可测序列。取偶数坐标读出 $y$，这是一个连续操作，因此仍可测，且选出的点保证在 $A_x$ 中。

对标准 Borel 空间，按[第十一章](11_standard_borel_spaces_and_cardinality_classification.md)选择各自的闭 Baire 模型，先按上段在模型中选点，再运回原空间。为核对不依赖模型：两个闭模型间的 Borel 同构，其图在环境 Baire 空间的积中为 Borel 集（用目标序列逐坐标检验，等式是可数个 Borel 条件）。解析集在这个同构下的像，是它与该图相交后再投影所得，仍解析；反方向同理。于是由解析集生成的 $\sigma$-代数在换模型时不变，子域上的可测性也随同构传递。

**例 12.3（按候选优先级选择）。** 若一列解析集合 $A_j\subseteq\mathcal N$ 分别表示候选 $j$ 是否可用，在 $\bigcup_j A_j$ 上选最小可用编号。选到 $j$ 的参数恰在 $A_j\setminus\bigcup_{i<j}A_i$ 中，故是 $\mathscr A$-可测的。引理 12.1 每一步就是这个规则，只是候选资格还受已选前缀约束。

## 12.3　定义域、函数和图不要混为一谈

闭关系的投影也可能不是 Borel：第三章构造了非 Borel 的解析集 $P$，按定义它是某个闭关系的投影。若该关系有一个图为环境积空间中 Borel 集的选择函数，则在这个图上，第一坐标投影是 Borel 单射；[Lusin–Souslin 定理](05_borel_injections_and_lusin_souslin.md)将使其像 $P$ 成为 Borel 集，矛盾。这给出明确边界：定理 12.2 没有承诺一个 Borel 图，也没有承诺定义域在环境中 Borel。

另一方面，定义域不 Borel 也不自动意味着每个选择函数在**迹** Borel 意义下都不可测。对 $P\times\{0^\infty\}$，唯一选择函数在 $P$ 上是常值，对任何迹 $\sigma$-代数都可测；可是它的图在环境中仍不是 Borel。这两种要求在非 Borel 定义域上必须分开。[下一章](13_closed_valued_measurable_selection.md)会在定义域的开集命中条件本身可测时，直接构造可测选择，不再需要把解析集全部加入 $\sigma$-代数。

进一步阅读：[Cornell 的描述集合论讲义，Jankov–von Neumann 一致化](https://pi.math.cornell.edu/~justin/Limited2Cornell/DST_lecture_notes.pdf#page=47)。

## 习题

[查看本章题解](SOLUTIONS.md#第十二章)

<div data-mb-exercise="ch12-ex01">

**练习 12.1。** 设 $C_x$ 始终含 $1^\frown x$，并且只在 $x(0)>0$ 时还含 $0^\frown x$。证明 $C$ 是闭关系，写出引理 12.1 给出的选择函数，并检查它是否连续。

</div>

<div data-mb-exercise="ch12-ex02">

**练习 12.2。** 令某个参数的候选集为 $\mathcal N\setminus\{0^\infty\}$。逐步选取仍有候选的最小数字会得到什么？解释这个结果为何不能推翻引理 12.1。

</div>

<div data-mb-exercise="ch12-ex03">

**练习 12.3。** 取第三章的一份非 Borel 解析集 $P$ 和关系 $P\times\{0^\infty\}$。证明唯一选择函数对 $P$ 的迹 Borel $\sigma$-代数可测，但它的图不是环境空间中的 Borel 集。

</div>

<div data-mb-exercise="ch12-ex04">

**练习 12.4。** 设 $f:\mathcal N\to\mathcal N$ 是处处定义的函数，其图是解析集。利用正、负两个成员条件都可以写成投影，证明 $f$ 其实 Borel 可测。

</div>

<div data-mb-exercise="ch12-ex05">

**练习 12.5。** 设关系 $A_j\subseteq\mathcal N\times\mathcal N$ 都解析，且每份关系已经有在其投影上 $\mathscr A$-可测的选择函数 $f_j$。先选最小的可用编号，再用相应 $f_j$，证明这构成 $\bigcup_j A_j$ 的一个可测选择。

</div>
