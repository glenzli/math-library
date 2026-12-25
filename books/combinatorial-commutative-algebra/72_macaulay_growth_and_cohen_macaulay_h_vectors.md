# 第七十二章　哪些 $h$ 向量能由 Cohen–Macaulay 复形实现

取一个四面体的边界，再贴上一张只与原边界共享一个顶点的三角面。所得复形有六个顶点、九条边和五个三角面。按[第三章的计数](03_join_and_cone_hilbert.md)，它的 $h$ 向量是 $(1,3,0,1)$，每项都非负。然而如果这些数是一个由一次元生成的代数在各次的维数，二次部分为零就会使三次部分也为零。这个断点正好提示了两步要做的事：先从 Cohen–Macaulay 面环得到一个这样的有限维代数，再找出它的分次维数允许怎样增长。

## 72.1 按一次参数取商，留下 Hilbert 分子

设 $\Delta$ 是有限单纯复形，只有实际顶点参与编号。取域 $k$，记 $R=k[\Delta]$，并令 $d$ 为面的最大顶点数。沿用第三章的约定，记
$$
 \operatorname{Hilb}_R(t)=\frac{h_\Delta(t)}{(1-t)^d},
 \qquad h_\Delta(t)=\sum_{j=0}^d h_jt^j.
\tag{72.1}
$$
当 $d=0$ 时，$\Delta=\{\varnothing\}$，$R=k$，$h_\Delta(t)=1$。以下先设 $d\ge1$。

**命题 72.1（线性 Artinian 约化）。** 若 $R$ 在齐次极大理想处 Cohen–Macaulay，则在某个无穷扩域 $K/k$ 上存在一次式 $\theta_1,\ldots,\theta_d\in K[\Delta]_1$，使
$$
 A=K[\Delta]/(\theta_1,\ldots,\theta_d)
 \quad\text{满足}\quad
 \operatorname{Hilb}_A(t)=h_\Delta(t).
\tag{72.2}
$$
当 $k$ 已无穷时可取 $K=k$。这里 $A$ 是有限维标准分次 $K$ 代数，即 $A_0=K$ 且 $A$ 由 $A_1$ 生成。

**证明。** 每条链接的有限约化链复形在扩域后就是张量 $K$，其同调也随之张量，因为域扩张是平坦且忠实的。因此[定理 10.4 的 Reisner 判据](10_cech_local_cohomology_and_reisner.md)在 $k$ 与 $K$ 上等价。面数和 $h_\Delta(t)$ 也保持。可取 $K=k$ 或无穷的有理函数域 $K=k(u)$，在 $K$ 中为 $n$ 个顶点挑选互异标量 $\lambda_1,\ldots,\lambda_n$。在 $R_K=K[\Delta]$ 中置
$$
 \theta_j=\sum_{i=1}^n\lambda_i^{j-1}x_i,\qquad 1\le j\le d.
$$
验证这些式子是线性参数组。设 $S=K[x_1,\ldots,x_n]$，对每个极大面 $F$ 记 $P_F=(x_i:i\notin F)$。一个单项式落在每个 $P_F$ 中，当且仅当其支撑不含于任何极大面，故 $I_\Delta=\bigcap_F P_F$，且 $\dim R_K=\max_F|F|=d$。任一包含 $I_\Delta+(\theta_1,\ldots,\theta_d)$ 的素理想包含某个 $P_F$，因为 $\prod_F P_F\subseteq I_\Delta$。模 $P_F$ 后，前 $|F|$ 个参数的系数矩阵是在 $F$ 上的 Vandermonde 矩阵，行列式非零。这些参数生成 $S/P_F$ 中所有变量，故该素理想必须包含所有 $x_i$。于是 $A$ 中每个 $x_i$ 的像都幂零，有限个这样的生成元使 $A$ 有限维。

在齐次极大理想处，$R_K$ 是维数 $d$ 的 Cohen–Macaulay 局部环，而模掉 $d$ 个参数的商维数为零，故参数组在那里是正则序列。这使用了第三十章同样采用的局部代数定理。[Stacks Project，引理 10.104.2](https://stacks.math.columbia.edu/tag/02JN)

在每一个分次商中，乘下一个参数的核是分次的。若核含非零齐次元，任何齐次极大理想之外的元素都有非零常数项，乘这个核元后最低次分量仍非零。故该核元在上述局部化中仍非零，和局部正则性矛盾。记 $B$ 为除去前若干参数后的分次商，每一步都有
$$
 0\longrightarrow B(-1)\xrightarrow{\ \cdot\theta_j\ }B
   \longrightarrow B/(\theta_j)\longrightarrow 0.
$$
因而每除去一个参数，Hilbert 级数乘一个 $1-t$。迭代 $d$ 次得到 (72.2)。$A$ 作为面环的齐次商，仍由一次部分生成。

## 72.2 Macaulay 增长给出可以逐次计算的上界

给定整数 $m>0$ 和 $j\ge1$，沿用[第四十六章的贪心二项式展开](46_kruskal_katona_colex_shadows_and_compressions.md)，写成
$$
 m={a_j\choose j}+{a_{j-1}\choose j-1}+\cdots+{a_\ell\choose\ell},
 \qquad a_j>a_{j-1}>\cdots>a_\ell\ge\ell\ge1.
$$
在每个位置选不超过剩余数的最大二项式项，余数归零便停止。定义
$$
 m^{\langle j\rangle}
   ={a_j+1\choose j+1}+{a_{j-1}+1\choose j}+\cdots
      +{a_\ell+1\choose\ell+1},
 \qquad 0^{\langle j\rangle}=0.
\tag{72.3}
$$
这里的二项式项同时提高上下标。例如 $4={3\choose2}+{1\choose1}$，故 $4^{\langle 2\rangle}={4\choose3}+{2\choose2}=5$。二次部分只有四维的标准分次代数，三次部分至多五维。

称整数向量 $(h_0,\ldots,h_d)$ 为 **$M$ 序列**（也称有限 $O$ 序列），若各项非负，$h_0=1$，并在约定 $h_j=0$（$j>d$）后满足
$$
 h_{j+1}\le h_j^{\langle j\rangle}\qquad (j\ge1).
\tag{72.4}
$$
检验有限向量时只需检查 $1\le j<d$。特别地，一旦某个正次数项为零，其后所有项都为零。

**外部输入 72.2（Macaulay 定理）。** 设 $H=(H_j)_{j\ge0}$ 是最终为零的非负整数序列，且 $H_0=1$。它是某个有限维标准分次代数的 Hilbert 函数，当且仅当对所有 $j\ge1$ 都有 $H_{j+1}\le H_j^{\langle j\rangle}$。满足条件时可直接造单项式基。令 $c=H_1$，在多项式环 $K[y_1,\ldots,y_c]$ 的第 $j$ 次中，按指数列 $(\alpha_c,\ldots,\alpha_1)$ 的字典序从小到大取前 $H_j$ 个单项式。各次合在一起是一个单项式序理想，即它包含 $1$，并且与每个单项式同时包含其所有因子。其补集生成单项式理想，取商后恰以所列单项式为基。数值条件与这一初段结论见 [Stanley，《Hilbert Functions of Graded Algebras》（1978），定理 2.2，第 60–61 页](https://math.mit.edu/~rstan/pubs/pubfiles/30.pdf#page=5)。

这里把最大变量指标放在最先比较的位置。若原来采用变量次序 $z_1>\cdots>z_c$，先取字典序最小的标准单项式，则令 $y_i=z_{c+1-i}$ 得到同样的约定。对取出的一个单项式，把一个因子 $y_b$ 换成 $y_a$（$1\le a<b\le c$），指数列在指标 $b$ 首次改变，且这项减少，所以新单项式排得更早，也在初段中。这一降指标性质和取因子的封闭性将分别用来降低指标和减少次数。

由命题 72.1 和 Macaulay 定理，Cohen–Macaulay 复形的 $h$ 向量必为 $M$ 序列。章首的 $(1,3,0,1)$ 在 $j=2$ 就越过了上界 $0^{\langle2\rangle}=0$。第四十七章的 Kruskal–Katona 判据则检验复形的面数，所处理的是由子集封闭性给出的下影约束。章首的复形已经实现了自己的面数，仍无法使相应的 $h$ 向量通过 (72.4)。

## 72.3 把单项式的次数变成壳化限制面的大小

**定理 72.3（Cohen–Macaulay 复形的 $h$ 向量实现）。** 设 $d\ge0$，给定整数向量 $h=(h_0,\ldots,h_d)$。下列条件等价。

1. $h$ 是某个 $(d-1)$ 维有限复形的 $h$ 向量，且该复形在某个域上 Cohen–Macaulay。
2. $h$ 是 $M$ 序列。
3. $h$ 是某个纯可壳化的 $(d-1)$ 维复形的 $h$ 向量，可用同一个复形在每个域上实现。

关于这三个等价条件的经典出处，可参见 [Björner、Frankl、Stanley，《The number of faces of balanced Cohen–Macaulay complexes and a generalized Macaulay theorem》（1987），定理 1 的单色情形](https://math.mit.edu/~rstan/pubs/pubfiles/68.pdf#page=1)。

**证明。** $d=0$ 时三者都正好要求 $h=(1)$，由 $\{\varnothing\}$ 实现。设 $d\ge1$。前两节已证明条件 1 推出条件 2。[推论 11.5](11_shellings_links_and_h_vectors.md)给出条件 3 推出条件 1。以下把条件 2 给出的单项式名单变成条件 3 的一份壳化。

令 $c=h_1$，以 $\mathcal M$ 表示按外部输入 72.2 取得的序理想。把它的任一 $r$ 次单项式 $y_{i_1}\cdots y_{i_r}$ 写成 $1\le i_1\le\cdots\le i_r\le c$，在左端补 $d-r$ 个零，得到
$$
 (a_1,\ldots,a_d)=(\underbrace{0,\ldots,0}_{d-r},i_1,\ldots,i_r),
 \qquad
 F(a)=\{a_1+1,\ldots,a_d+d\}\subseteq[d+c].
\tag{72.5}
$$
因为 $a_j$ 非降，右边确有 $d$ 个不同的元素。将它们升序排列后逐项减去 $1,\ldots,d$ 可以恢复 $a$，所以不同单项式给出不同的集合。令 $\Delta$ 为这些集合及其全部子集构成的复形。它纯 $(d-1)$ 维，极大面正是这些 $F(a)$。常数单项式给出 $[d]$，而 $c$ 个一次单项式分别给出以 $d+1,\ldots,d+c$ 为最后一项的极大面，所以实际顶点数是 $d+c$。

先说明极大面在逐项降低时封闭。假设 $F=\{f_1<\cdots<f_d\}$ 来自 $\mathcal M$，而 $G=\{g_1<\cdots<g_d\}\subseteq[d+c]$ 满足 $g_j\le f_j$。减去各自位置 $j$ 后得到 $0\le b_j=g_j-j\le a_j=f_j-j$，且 $b_j$ 非降。对于 $a_j>0$ 的位置，若 $b_j=0$ 就删掉相应因子，若 $0<b_j<a_j$ 就用 $y_{b_j}$ 替换 $y_{a_j}$，其余位置照旧。每步用到的封闭性都已在 72.2 验证，故 $G$ 来自 $\mathcal M$。特别地，把 $F$ 中某个元素换成一个更小的缺席元素，再升序排列后各项都不增，因而仍是极大面。

把极大面按升序元素列的字典序排列。对 $F=\{f_1<\cdots<f_d\}$ 记
$$
 Q(F)=\{f_j:f_j>j\}.
\tag{72.6}
$$
若 $F$ 对应的 $a$ 有 $s$ 个前导零，也就是 $f_j=j$ 在 $j=1,\ldots,s$ 成立，则 $F=[s]\cup Q(F)$，且 $Q(F)$ 的每个元素都大于 $s$。在所有包含 $Q(F)$ 的 $d$ 元集合中，用最小的 $s$ 个可用元素 $1,\ldots,s$ 来补足会得到字典序首个集合，恰是 $F$。所以任一更早的极大面 $G$ 定会漏掉某个 $v=f_j\in Q(F)$。

这个 $v$ 下面有 $v-1$ 个正整数，而 $F$ 中只有 $j-1$ 个元素小于 $v$。因 $v>j$，可取某个 $u<v$ 且 $u\notin F$。令 $F'=(F\setminus\{v\})\cup\{u\}$；由上述封闭性，$F'$ 是比 $F$ 更早的极大面，并且
$$
 G\cap F\subseteq F\setminus\{v\}=F'\cap F.
\tag{72.7}
$$
所以[引理 11.2 的两两核查条件](11_shellings_links_and_h_vectors.md)成立，这个面序确实是壳化。同一替换对 $Q(F)$ 中每个元素都可用，因此漏掉它的子面在前面已经出现。包含整个 $Q(F)$ 的子面则没有被任何更早的极大面包含。故 $Q(F)$ 正是 $F$ 的限制面。由 (72.5)，其大小为 $r$，即原单项式的次数。按[定理 11.6 的限制面计数](11_shellings_links_and_h_vectors.md)，第 $r$ 个 $h$ 系数就是 $\mathcal M$ 的 $r$ 次单项式数，所造复形具有给定的 $h$ 向量。

## 72.4 在五个顶点上核对一个实现

取 $d=3$ 和 $h=(1,2,2,1)$。有 $2^{\langle1\rangle}=3$、$2^{\langle2\rangle}=2$，所以两项增长检验都通过。在变量 $y_1,y_2$ 上所取的基依次为 $1$、$y_1,y_2$、$y_1^2,y_1y_2$、$y_1^3$。公式 (72.5) 给出六张三角面，表中用连续数字缩写顶点集。

| 单项式 | 极大面 | 限制面 |
| --- | --- | --- |
| $1$ | $123$ | $\varnothing$ |
| $y_1$ | $124$ | $4$ |
| $y_2$ | $125$ | $5$ |
| $y_1^2$ | $134$ | $34$ |
| $y_1y_2$ | $135$ | $35$ |
| $y_1^3$ | $234$ | $234$ |

例如加入 $135$ 时，边 $13$ 和 $15$ 早已出现，而边 $35$ 是新的，因此新增子面恰是包含 $35$ 的两个子面。也可完全按面数反核：共有五个顶点、九条边（只有 $45$ 缺席）和六个三角面，故
$$
 (1-t)^3+5t(1-t)^2+9t^2(1-t)+6t^3=1+2t+2t^2+t^3.
$$
定理 72.3 回答的是给定数列的实现问题。若手中已经有一个具体复形，它是否 Cohen–Macaulay 仍可用链接的同调判定。练习 72.5 给出两张面数完全相同而连通性不同的图。

## 72.5 练习

<div data-mb-exercise="ch72-ex01">

**练习 72.1。** 写出 $11$ 的三次二项式展开，然后计算 $11^{\langle3\rangle}$。在纯三维复形的 $h$ 向量候选 $(1,4,8,11,16)$ 与 $(1,4,8,11,17)$ 中，逐次检验哪些可由 Cohen–Macaulay 复形实现。

</div>

<div data-mb-exercise="ch72-ex02">

**练习 72.2。** 令 $d\ge1$，取顶点集 $[d+1]$ 的单纯形边界。写出它的面环，证明 $x_i-x_{d+1}$（$1\le i\le d$）是一个正则序列，并求商的 Hilbert 函数。说明计算对所有域有效。

</div>

<div data-mb-exercise="ch72-ex03">

**练习 72.3。** 取 $d=3$ 与 $h=(1,2,3,2)$。列出按 72.2 取得的单项式，构造 (72.5) 的复形，然后按字典序列出极大面和各自的限制面。从边数和三角面数再核对一次 $h$ 向量。

</div>

<div data-mb-exercise="ch72-ex04">

**练习 72.4。** 设 $d\ge1$。用 Macaulay 增长说明当 $h_1=0$ 或 $h_1=1$ 时，$M$ 序列 $(h_0,\ldots,h_d)$ 各有哪些形状。并用单纯形、单纯形边界和连接给出这些序列的 Cohen–Macaulay 实现。

</div>

<div data-mb-exercise="ch72-ex05">

**练习 72.5。** 将六边形图和两个互不相交的三角形图都视为一维复形，三角形只取其顶点和边。计算两者的 $h$ 向量并验证 Macaulay 条件。用 Reisner 判据分别判断这两个给定复形是否 Cohen–Macaulay。

</div>

[本章习题解答](SOLUTIONS.md#第七十二章)
