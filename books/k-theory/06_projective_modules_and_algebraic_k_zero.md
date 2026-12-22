# 第六章　有限投射模与代数 K₀

在两个分开的点上，可以分别取一条线和一个零空间。代数里也能做到这件事：在环 $k\times k$ 上，乘上 $(1,0)$ 只留下第一块。这样得到的模不是自由模，却和第二块拼成了整个环。本章要从这种「自由模的一部分」出发，弄清楚哪些模能取形式差，以及两个形式差何时真的相等。

前置：第一章的交换幺半群及群化；自由模、线性映射和张量积的基本性质。全文的环均交换且有单位，环同态保持单位；所有模均满足 $1m=m$。

## 6.1 一张幂等矩阵为何描述一个投射模

**定义 6.1（投射模）。** 若对任意满射 $q:M\to N$ 以及映射 $a:P\to N$，都存在 $b:P\to M$ 使 $qb=a$，则称 $P$ 为投射模。下文说「有限投射」是指有限生成且投射。

**命题 6.2（有限自由模中的直和因子）。** 对 $R$-模 $P$，以下条件等价：

1. $P$ 是有限投射模。
2. 存在非负整数 $n$ 与模 $Q$，使 $P\oplus Q\cong R^n$。
3. 存在矩阵 $E\in M_n(R)$，满足 $E^2=E$，且 $P\cong\operatorname{im}E$。

**证明。** 若 $P$ 有限投射，由有限个生成元取得满射 $u:R^n\to P$。把投射性的定义用在 $\operatorname{id}_P$ 上，得 $s:P\to R^n$ 且 $us=\operatorname{id}_P$。于是每个 $x\in R^n$ 都有唯一分解
$$
x=s(u(x))+(x-su(x)),\qquad x-su(x)\in\ker u.
$$
所以 $R^n\cong P\oplus\ker u$。反过来，若 $P$ 是自由模 $R^n$ 的直和因子，则把 $a$ 与到 $P$ 的投影复合，在标准基上逐个沿 $q$ 取原像，再限制到 $P$ 即可提升 $a$。标准基在投影下的像还生成 $P$，故 $P$ 有限投射。

给定直和分解，把 $R^n$ 投影到 $P$ 后再嵌回，就得到这样的 $E$。反过来，由 $E^2=E$ 有
$$
x=Ex+(1-E)x,\qquad \operatorname{im}(1-E)=\ker E .
$$
交集为零：$E$ 在其像上是恒等，在其核上是零。因此 $R^n=\operatorname{im}E\oplus\ker E$。这也说明补模可以取为有限投射模。

**推论 6.3（投射商的序列劈裂）。** 在短正合列 $0\to A\xrightarrow{i}B\xrightarrow{q}C\to0$ 中，若 $C$ 投射，则 $B\cong A\oplus C$。

**证明。** 取 $q$ 的截面 $s:C\to B$。映射 $(a,c)\mapsto i(a)+s(c)$ 的逆把 $b$ 送到 $(i^{-1}(b-sq(b)),q(b))$，其中 $i^{-1}$ 只定义在 $\operatorname{im}i=\ker q$ 上。

例如 $R=k\times k$ 时，$R$ 的幂等元 $e_1=(1,0)$ 给出有限投射模 $e_1R$。如果它是自由模 $R^n$，乘以 $e_1$ 后得到维数 $n=1$，乘以 $e_2=(0,1)$ 后却得到 $n=0$。这比「不是一个矩阵的整列」更有力：它排除了任何自由基的可能。

## 6.2 相等的是形式差，不一定是原来的模

**定义 6.4（代数 $K_0$）。** 令 $V(R)$ 为有限投射 $R$-模的同构类在直和下组成的交换幺半群。定义 $K_0(R)$ 为它的 Grothendieck 群。元素写成 $[P]-[Q]$；这里的方括号表示在群中的像，而不是宣称 $P$ 是 $Q$ 的某个包络。

按照第一章的普遍性质，$V(R)$ 上任何对直和可加的阿贝尔群值不变量，都经由唯一的 $K_0(R)$ 同态因子分解。由推论 6.3，若三个模均有限投射，短正合列给出的关系就是直和关系；并没有额外关系。

**命题 6.5（稳定相等可用自由模见证）。** 对任意有限投射 $R$-模 $P,Q,P',Q'$，
$$
[P]-[Q]=[P']-[Q']
$$
当且仅当存在 $a\ge 0$，使
$$
P\oplus Q'\oplus R^a\cong P'\oplus Q\oplus R^a.
$$

**证明。** 群化的等价关系先给出某个有限投射模 $T$，使 $P\oplus Q'\oplus T\cong P'\oplus Q\oplus T$。命题 6.2 给出 $T$ 的补模 $T'$，使 $T\oplus T'\cong R^a$。两边再加上 $T'$ 即得所求。反之，对所给同构取类，并在群中消去 $a[R]$，便得到两形式差相等。

这里消去的是群元素。不能倒过来从相等的类直接消去模同构两端的自由因子。如果 $Q\oplus Q'\cong R^n$，则
$$
[P]-[Q]=[P\oplus Q']-n[R].
$$
所以每个虚类都能写成「有限投射模减自由模」，但不要求这个写法唯一。

## 6.3 换环与乘法

**命题 6.6（张量积与换环）。** 对有限投射 $R$-模 $P,Q$，$P\otimes_R Q$ 仍有限投射。公式 $[P][Q]=[P\otimes_R Q]$ 把 $K_0(R)$ 变成单位为 $[R]$ 的交换环。对任意环同态 $f:R\to S$，扩张标量给出保单位的环同态
$$
K_0(f):K_0(R)\to K_0(S),\qquad
[P]-[Q]\longmapsto[S\otimes_R P]-[S\otimes_R Q].
$$
这些映射保持恒等与复合，不要求 $S$ 作为 $R$-模平坦。

**证明。** 若 $P\oplus P'\cong R^m$、$Q\oplus Q'\cong R^n$，则把两式张量相乘并展开直和，可见 $P\otimes_R Q$ 是 $R^{mn}$ 的一个直和因子。张量积在每个变量中保持直和，因此乘法先在幺半群中对每个变量可加，再分别由群化普遍性质延伸为双线性乘法。交换律、结合律及单位律在生成元上分别来自换位、重结合及 $R\otimes_R P\cong P$，故在整个群上成立。

张量 $S\otimes_R-$ 作用于直和分解，给出
$$
(S\otimes_R P)\oplus(S\otimes_R P')\cong S^m.
$$
这里用的是直和，不是张量保持任意短正合列。在任意基中，若 $P$ 是 $E$ 的像，则扩张后是逐项应用 $f$ 所得幂等矩阵的像，因为分解上的投影在扩张后仍是投影。保持乘法来自
$$
(S\otimes_R P)\otimes_S(S\otimes_R Q)\cong
S\otimes_R(P\otimes_R Q),
$$
正向映射把 $(s\otimes p)\otimes(s'\otimes q)$ 送到 $ss'\otimes(p\otimes q)$，逆映射把 $s\otimes(p\otimes q)$ 送到 $(s\otimes p)\otimes(1\otimes q)$。同理，$T\otimes_S(S\otimes_R P)\cong T\otimes_R P$ 给出复合法则，而 $R\otimes_R P\cong P$ 给出恒等法则。

## 6.4 从局部秩读出虚类的信息

**引理 6.7（局部环上的有限投射模）。** 设 $(R,\mathfrak m)$ 是有唯一极大理想的非零交换环，$k=R/\mathfrak m$。每个有限投射 $R$-模均同构于唯一秩的自由模 $R^r$，其中 $r=\dim_k(P/\mathfrak mP)$。

**证明。** 先证所需的消去事实：若有限生成模 $M$ 满足 $M=\mathfrak mM$，取生成列 $u=(u_1,\ldots,u_d)^{\mathsf T}$，把各 $u_i$ 表成系数在 $\mathfrak m$ 中的生成元线性组合，得 $u=Au$。用 $I-A$ 的伴随矩阵左乘，得 $\det(I-A)u=0$。这个行列式模 $\mathfrak m$ 为 $1$，在局部环中是单位，故所有生成元为零。

取 $P/\mathfrak mP$ 的一组基的提升 $p_1,\ldots,p_r$。用消去事实处理 $P/\sum_i Rp_i$，可知这些元素生成 $P$。满射 $R^r\to P$ 因投射性劈裂，其核 $L$ 是有限直和因子。模去 $\mathfrak m$ 仍保留直和分解；由所选向量在商中是基，$L/\mathfrak mL=0$。再用消去事实，得到 $L=0$。任何自由秩在模去 $\mathfrak m$ 后都等于同一个维数，故唯一。

**命题 6.8（逐点秩与局部常值）。** 设 $\operatorname{Spec}R$ 为 $R$ 的素谱，基本开集为 $D(s)=\{\mathfrak p:s\notin\mathfrak p\}$。令 $\kappa(\mathfrak p)=R_{\mathfrak p}/\mathfrak pR_{\mathfrak p}$。有限投射模的函数
$$
\mathfrak p\longmapsto r_P(\mathfrak p)
 =\dim_{\kappa(\mathfrak p)}(\kappa(\mathfrak p)\otimes_R P)
$$
局部常值，且逐点满足 $r_{P\oplus Q}=r_P+r_Q$、$r_{P\otimes_R Q}=r_P r_Q$，所以给出从 $K_0(R)$ 到局部常值整函数之环的同态。

**证明。** 表示 $P=\operatorname{im}E\subset R^n$。在任一 $\mathfrak p$ 处，标量扩张把它及补模变成局部环 $R_{\mathfrak p}$ 上的有限投射模，按引理 6.7 都是自由的。在两部分选基并合起来，得可逆矩阵 $U$ 和关系
$$
EU=U\operatorname{diag}(I_r,0)
$$
在 $R_{\mathfrak p}$ 中成立。把 $U,U^{-1}$ 的有限多个分母相乘，选出 $\mathfrak p$ 外的 $s_0$，使两张矩阵先能写在 $R_{s_0}$ 上。考察互逆关系和上述等式在该环中两边作差的各项。每一差项在 $R_{\mathfrak p}$ 中为零，由局部化的零判别可再乘一个 $\mathfrak p$ 外的元素使它在 $R_{s_0}$ 中为零。把有限多个这种元素并入分母，得到 $s\notin\mathfrak p$，使这些等式都已在 $R_s$ 成立。于是对每个 $\mathfrak q\in D(s)$，在 $\kappa(\mathfrak q)$ 上仍为同一个对角投影，秩皆是 $r$。直和和张量的秩公式由各剩余域上的有限维向量空间相应公式给出。

特别地，引理 6.7 给出非零局部环的 $K_0(R)\cong\mathbb Z$，$[R]$ 对应 $1$。命题 6.8 一般只给出不变量，尚未证明秩函数决定所有虚类。局部的自由基也不自动拼成全局自由基。

## 6.5 一个有两个秩的环

**命题 6.9（直积环）。** 对两个环 $R_1,R_2$，令 $R=R_1\times R_2$。从两个投影环同态得来的映射给出
$$
K_0(R)\cong K_0(R_1)\times K_0(R_2)
$$
的环同构。

**证明。** 记 $e_1=(1,0),e_2=(0,1)$。任何 $R$-模 $M$ 都由 $e_1+e_2=1$ 及 $e_1e_2=0$ 分解为 $e_1M\oplus e_2M$。第一部分的作用来自 $R_1$，第二部分来自 $R_2$，分别就是沿两投影扩张标量的模。模映射保留这两块。有限投射模若是 $R^n$ 的直和因子，两个分量就是 $R_1^n,R_2^n$ 的直和因子。反过来，若两块分别是自由秩 $n_1,n_2$ 的直和因子，取 $n\ge\max(n_1,n_2)$，各自在补模一侧再加自由模，把自由秩补齐为 $n$。两个直和分解合起来就给出 $R^n$ 的直和因子。这个对应在同构类上互逆，保持直和，所以群化后给出同构；由命题 6.6，两投影本来就是环同态，故所得是环同构。

**例题 6.10（自由模遗漏的一条轴）。** 若 $k$ 是域，求 $R=k\times k$ 中 $[e_1R]$、$[e_2R]$ 和 $[R]$ 的坐标。

**解。** 两个分量的有限投射模都是向量空间，群化以维数同构到 $\mathbb Z$。所以 $K_0(R)=\mathbb Z\times\mathbb Z$，三个元素依次为 $(1,0),(0,1),(1,1)$。只用自由模来群化，会只看见对角线 $\{(n,n):n\in\mathbb Z\}$。遗漏的是允许两块单独改变秩的投射模类。

本章的加法只依赖可劈裂的短正合列。下一章改用所有有限生成模和所有短正合列，于是「在 $K_0$ 中的一份」与「在另一群中的一份」有时不再是同一个量。进一步阅读可参看 [Stacks Project 的有限投射模等价刻画](https://stacks.math.columbia.edu/tag/00NX) 及 [Weibel《The K-book》第二章 §2](https://sites.math.rutgers.edu/~weibel/Kbook/Kbook.II.pdf)。

## 习题

<div data-mb-exercise="ch06-ex01">

**练习 6.1。** 设 $a\in R$，令 $E=\begin{pmatrix}1&a\\0&0\end{pmatrix}$。验证 $E$ 幂等，求其像与核，并给出可逆矩阵 $U$ 使 $U^{-1}EU=\operatorname{diag}(1,0)$。

</div>

<div data-mb-exercise="ch06-ex02">

**练习 6.2。** 设 $R=k\times k$，$P=(e_1R)^3\oplus e_2R$，$Q=e_1R\oplus(e_2R)^2$。求 $[P]-[Q]$、$[P][Q]$ 的坐标，判断前者是不是某个自由模的类的整数倍。再求沿对角映射 $k\to k\times k$ 的群同态。

</div>

<div data-mb-exercise="ch06-ex03">

**练习 6.3。** 不用有限生成阿贝尔群结构定理，证明 $\mathbb Z^n$ 的任一子模都是有限自由模，进而算出 $K_0(\mathbb Z)$。提示：投影到第一坐标，先在像非零时选取一个生成元的提升。

</div>

<div data-mb-exercise="ch06-ex04">

**练习 6.4。** 给定有限投射 $R$-模 $P$ 和整数 $r\ge0$，证明 $[P]=r[R]$ 当且仅当存在 $a\ge0$ 使 $P\oplus R^a\cong R^{a+r}$。再证明若 $P\oplus Q\cong R^n$ 且前式成立，则补模 $Q$ 也能通过加自由模变成自由模；明确写出加的自由模和所得自由秩。

</div>

<div data-mb-exercise="ch06-ex05">

**练习 6.5。** 令 $R=k[x,y]/(xy)$，继续用 $x,y$ 表示其像。利用基本开集及命题 6.8，证明每个有限投射模的秩在两条坐标轴的所有素点上相同。解释为什么这个论证本身并未给出 $K_0(R)\cong\mathbb Z$。

</div>
