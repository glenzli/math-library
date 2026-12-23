# 第二十五章　根栈上的线丛：稳定子权何时看得见

沿除子取根以后，新的通用线丛有一个幂已经来自底空间，但它自己一般不是底空间的拉回。怎样检查任一条线丛是否真的从底来？只看模秩毫无帮助，因为每条线都是秩一；只看域上的自同构点也会漏掉正特征里的非约化群概形。正确的读数是一整个稳定子角色。本章先把角色翻译成分次模，证明零权是可以下降的充要条件，再由这一条信息算出整 Picard 群。

## 25.1　稳定子按整份群概形读权

设 $X$ 为局部 Noether 概形，$D$ 是有效 Cartier 除子。为先说明公式，暂设 $D$ 非空且连通，令 $\mathcal X=\sqrt[r]{(X,D)}$，$L=\mathcal O_X(D)$。Picard 群用线丛同构类的张量积，写成加法。通用根线 $\mathcal M$ 与忘根映射 $\pi$ 沿用[第二十四章](24_root_stacks_along_divisors_and_inertia.md)。

在通用根的零截面上，$\mu_r$ 以标量作用在根对象上，故也作用在任一栈上线丛 $\mathcal N$ 的纤维上。这个零截面局部由 $z=0$ 给出，是底除子上的根 gerbe；它不必等于整个 $\pi^{-1}(D)$，后者只要求 $z^r=0$。在几何点的纤维上，作用是某个角色 $\lambda\mapsto\lambda^w$，其中 $w\in\mathbb Z/r\mathbb Z$。按照这个定义，$\mathcal M$ 的权为 1：自同构 $\lambda$ 原本就按乘 $\lambda$ 作用在它上面。任何底线丛的拉回权为零。

**为什么真的只有这 $r$ 种角色？** 群概形的坐标代数有基 $1,\zeta,\ldots,\zeta^{r-1}$，余乘法送 $\zeta^j$ 到 $\zeta^j\otimes\zeta^j$。对一个余作用 $\rho:P\to P\otimes A[\zeta]/(\zeta^r-1)$，写 $\rho(p)=\sum_j p_j\otimes\zeta^j$；比较两次余作用的系数可知每个 $p_j$ 自身就是第 $j$ 个齐次分量，余单位给 $p=\sum_jp_j$，并由基的独立性得到直和。反方向用这条式子定义余作用。因此一维域向量空间只能有一个分次，结论对非约化 $\mu_r$ 也成立。两份线丛张量时分次相加，给权的同态。

在根图 $Y=\operatorname{Spec}B$，$B=A[z]/(z^r-a)$，栈上线丛由 $Y$ 上带等变下降数据的线丛描述，亦即一个带 $\mathbb Z/r\mathbb Z$ 分次的秩一投射 $B$ 模 $P$，乘法满足 $B_jP_k\subseteq P_{j+k}$。原因是商图的重叠为 $Y\times\mu_r$，它的添边条件正是上述余作用的乘法与相容条件。可统一取函数 $z$ 为 1 次，用截面的约定 $\rho(p)(y,\lambda)=\lambda^{-1}p(\lambda y)$，其中 $\lambda^{-1}$ 表示沿群作用把纤维移回 $y$；在不动点上，截面的次数是纤维角色权的负数。下文只以次数是否为零判断下降，不会因约定换符号而变。

限制到 $z=0$ 后，系数环 $A/(a)$ 全在零次，$P/zP$ 是按次数分解的一条线。各分量作为该环上的模都是这条线的直和项；它们的秩局部常数，且秩的总和为 1。故纤维角色沿除子局部常数。不同标架算的是同一个自然标量自同构，结果可在图之间粘合；在连通的 $D$ 上只剩一个 $w$。

## 25.2　零权在除子内外都能下降

**定理 25.1（零权下降）。** $\mathcal N$ 是某条底线丛的拉回，当且仅当它在 $D$ 上的权为零；这条底线丛的同构类唯一。

**证明。** 必要性已经说明。为证充分性，在任一根图使用上节分次，考虑自然乘法
$$
B\otimes_A P_0\longrightarrow P.
\tag{25.1}
$$
其中 $B_0=A$，$P_0$ 是等变不变截面。分次分解与在 $A$ 中局部化相容，故可以在每个底点处验证。

若 $a$ 在该点可逆，则 $z$ 也可逆。每个 $P_j$ 都是 $z^j P_0$：给一个 $j$ 次元，乘 $z^{-j}$ 就成为零次。这既证明 (25.1) 是同构，也仍需说明 $P_0$ 是底线。此处 $B$ 关于 $A$ 有限自由且忠实平坦，且 $P$ 是 $B$ 上的线丛。更直接地，在局部底环选一个有限生成投射模的基：$P_0$ 是 $P$ 作为 $A$ 模的直和项，$P$ 作为 $A$ 模又是有限投射（它是有限自由 $B$ 模的直和项）。所以 $P_0$ 是有限投射，在底局部自在。借 (25.1) 延伸到 $B$ 后秩为 1，由 $B$ 忠实平坦可知原秩为 1。

若 $a$ 位于底局部环 $A_{\mathfrak m}$ 的极大理想中，$B_{\mathfrak m}$ 仍然只含一个极大理想 $\mathfrak n$：因有限整扩张，极大理想落在 $\mathfrak m$ 上，而剩余代数 $k(\mathfrak m)[z]/(z^r)$ 只有一个极大理想。这个 $\mathfrak n=(\mathfrak m,z)$ 是齐次的。因权为零，$P/\mathfrak nP$ 的非零一维分量在零次。将生成元提升到 $P_0$，Nakayama 引理表明它生成 $P$；$P$ 是局部环上的自由秩一模，因此此提升就是一个基。它为零次，故 $P_0$ 的基正是同一个元在 $B_0=A$ 上生成；(25.1) 于是同构。

最后这些 $P_0$ 不依赖图上坐标的重新选择：它们本来就是 $\pi_*\mathcal N$ 在仿射底开集上的截面，改图只改写等变条件，不改不变截面。故局部构造粘成底线丛，(25.1) 是实际下降同构的局部形式。若原线丛为 $\pi^*N$，局部截面是不变系数乘 $N$ 的标架，而 $B_0=A$，所以 $\pi_*\pi^*N=N$，也证明唯一性。后一比较没有把「都来自底」误用成「拉回自动保留同构类」的假定。

## 25.3　把权变成整群呈示

用 $\operatorname{wt}$ 记上一节的权映射。推导给出正合列
$$
0\longrightarrow\operatorname{Pic}(X)
\xrightarrow{\pi^*}\operatorname{Pic}(\mathcal X)
\xrightarrow{\operatorname{wt}}\mathbb Z/r\mathbb Z
\longrightarrow0 .
\tag{25.2}
$$
满射来自 $\mathcal M$ 的权 1。对任一 $\mathcal N$，选整数 $j$ 表示其权，乘 $\mathcal M^{-j}$ 后下降，因此 $\operatorname{Pic}(\mathcal X)$ 由底拉回加上 $\mathcal M$ 生成。所有关系也能读尽：若 $\pi^*N\otimes\mathcal M^j$ 平凡，先取权可知 $j=rk$，再用通用标记与拉回单射可知 $N\otimes L^{\otimes k}$ 平凡。故
$$
\operatorname{Pic}(\mathcal X)\simeq
(\operatorname{Pic}(X)\oplus\mathbb Z)/\langle ([L],-r)\rangle .
\tag{25.3}
$$
特别不能看到 (25.2) 就自动取 $\operatorname{Pic}(X)\oplus\mathbb Z/r$，因为新线的 $r$ 次幂可能是一个非平凡的底类。这里的呈示可与 [Cadman，§3.1](https://www.charlescadman.com/raw/pdf/stacks.pdf) 的线丛描述对照；本章直接用分次下降证明所用结论。

**两个对照。** 若 $X=\mathbf A^1$、$D$ 是原点，底 Picard 群为零（多项式一元环是主理想整环），故 $\operatorname{Pic}(\mathcal X)\cong\mathbb Z/r$，通用线真有这一阶。若 $X=\mathbf P^1$，$D$ 是一个有理点，则 $L=\mathcal O(1)$，底 Picard 群由这个类生成。关系变成 $[\pi^*\mathcal O(1)]=r[\mathcal M]$，所以总 Picard 群是 $\mathbb Z$，底的注入是乘 $r$。后一序列在 $r>1$ 时不分裂：无限循环群没有一个阶为 $r$ 的非零元。两个例子的几何稳定子相同，整群却不一样。

## 习题

<div data-mb-exercise="ch25-ex01">

**练习 25.1。** 在特征 $p$ 的域上，取 $\mathbf A^1$ 原点的 $p$ 次根栈。写出局部根图上的分次与 $\mathcal M$ 的截面标架次数，说明为什么 $\mathcal M$ 虽然被所有几何点的群元素固定，仍然不从底下降。

</div>

<div data-mb-exercise="ch25-ex02">

**练习 25.2。** 对任一域上的原点 $r$ 次根栈，求 $0\le j<r$ 时 $\Gamma(\mathcal X,\mathcal M^{\otimes j})$ 作为 $k[t]$ 模的生成元；两个指数之和越过 $r$ 时，截面相乘怎样表现出额外的底坐标因子？

</div>

<div data-mb-exercise="ch25-ex03">

**练习 25.3。** 在复射影平面上取光滑二次曲线 $D$，作四次根栈。以底超平面类和通用根类写出 Picard 群，找出一份具体的非零挠类及其阶。

</div>

<div data-mb-exercise="ch25-ex04">

**练习 25.4。** 在 $\mathbf P^1$ 的两个不同有理点分别取二次根、四次根，记通用线为 $\mathcal M_0,\mathcal M_\infty$。从零权下降推导这个纤维积的 Picard 群，不要将两份权合并成一个数。

</div>

<div data-mb-exercise="ch25-ex05">

**练习 25.5。** 设 $f:\mathbf P^1_k\to\mathbf P^1_k$ 送 $[u:v]$ 到 $[u^a:v^a]$，其中 $a\ge1$。目标在点 $[0:1]$ 作 $r$ 次根栈。证明 $f$ 提升到该栈，当且仅当 $r\mid a$，并在可提升时写出根的线丛和截面。

</div>

[查看本章完整题解](SOLUTIONS.md#第二十五章)
