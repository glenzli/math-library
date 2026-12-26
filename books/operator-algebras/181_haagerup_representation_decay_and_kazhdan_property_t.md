# 第一百八十一章　Haagerup 衰减表示与 Kazhdan 性质 T 的不相容性

上一章构造了自由群的指数词长正定函数，它们逐点接近常函数一，但各自沿逃向群无穷远的元素趋于零。本章将这种张力转化为酉表示：每个正定函数生成一个带循环向量的表示，衰减性迫使其中没有非零不变向量，而逐点接近一却能令这些循环向量越来越接近不变。利用直和把这些向量放进同一个表示，得到近似不变而不具真正不变向量的例子。这恰好与 Kazhdan 性质 T 的定义相反，因此为自由群的 Haagerup 性质和刚性之间给出一个无需分类定理的对照。

## 181.1　归一化正定函数的循环酉表示

设 $G$ 为离散群，$\varphi:G\to\mathbb C$ 为归一化正定函数。内积约定对第二变量线性。正定性蕴含 $\varphi(g^{-1})=\overline{\varphi(g)}$，且 $|\varphi(g)|\le1$，这是元素 $e,g$ 的二阶正定矩阵的 Hermite 性及行列式非负的结果。

**定理 181.1（正定函数的循环表示构造）。** 存在 Hilbert 空间 $H_\varphi$、酉表示 $\pi_\varphi:G\to U(H_\varphi)$ 和单位循环向量 $\xi_\varphi$，满足
$$
\langle \xi_\varphi,\pi_\varphi(g)\xi_\varphi\rangle=\varphi(g).
\tag{181.1}
$$

**证明。** 从形式线性空间 $\mathbb C^{(G)}$ 的基 $[g]$ 出发，令
$$
\Big\langle\sum_g c_g[g],\sum_h d_h[h]\Big\rangle
=\sum_{g,h}\overline{c_g}d_h\varphi(g^{-1}h).
$$
所有和有限；由正定性得非负平方半范数。半内积的 Cauchy–Schwarz 不等式说明零平方范数向量与所有向量正交，故除以零空间得到内积空间，再完备为 $H_\varphi$。

左乘置换 $[g]\mapsto[kg]$ 保持半内积，因为 $(kg)^{-1}(kh)=g^{-1}h$；从而保持零空间，下降为等距映射，以 $k^{-1}$ 对应映射为逆，延拓为酉元 $\pi_\varphi(k)$。群乘法关系在稠密有限向量上成立而延拓。取 $\xi_\varphi=[e]$ 的商类，范数为 $\sqrt{\varphi(e)}=1$，其群轨道正是基向量的商类，故循环。根据半内积定义得 (181.1)。证毕。

**推论 181.2（循环向量的位移公式）。** 对任意 $g\in G$，
$$
\|\pi_\varphi(g)\xi_\varphi-\xi_\varphi\|^2
=2(1-\operatorname{Re}\varphi(g)).
\tag{181.2}
$$

**证明。** 展开平方，两个向量的范数均为一；交叉项之和为 $2\operatorname{Re}\langle\xi_\varphi,\pi_\varphi(g)\xi_\varphi\rangle$。由 (181.1) 即得公式。证毕。

## 181.2　系数衰减排除不变向量

称酉表示 $\pi$ 的矩阵系数全部衰减，若对任何 $\eta,\zeta$，函数 $g\mapsto\langle\eta,\pi(g)\zeta\rangle$ 属于 $c_0(G)$。

**定理 181.3（循环正定函数衰减时全部系数衰减）。** 若 $\varphi\in c_0(G)$，则定理 181.1 的循环表示全部矩阵系数衰减。

**证明。** 首先对两个群轨道向量 $\pi(h)\xi_\varphi,\pi(k)\xi_\varphi$，系数为
$$
\langle\pi(h)\xi_\varphi,\pi(g)\pi(k)\xi_\varphi\rangle
=\varphi(h^{-1}gk).
$$
左右平移是群的双射，故保持 $c_0(G)$；有限轨道线性组合的系数是有限个这样的函数之线性组合，仍属于 $c_0(G)$。给任意 $\eta,\zeta$，用有限轨道线性组合 $\eta_m,\zeta_m$ 范数逼近。由酉性，
$$
|\langle\eta,\pi(g)\zeta\rangle-
\langle\eta_m,\pi(g)\zeta_m\rangle|
\le\|\eta-\eta_m\|\|\zeta\|+\|\eta_m\|\|\zeta-\zeta_m\|.
$$
右侧与 $g$ 无关且趋零。因此任意系数均为 $c_0(G)$ 函数的一致极限，仍属 $c_0(G)$（给定正阈值，足够近的单个逼近函数的超阈值集合有限）。证毕。

**推论 181.4（无限群中的不变向量障碍）。** 若 $G$ 无限且 $\varphi$ 为归一化正定 $c_0$ 函数，则 $\pi_\varphi$ 没有非零不变向量。

**证明。** 若 $\eta$ 不变，则系数 $\langle\eta,\pi_\varphi(g)\eta\rangle=\|\eta\|^2$ 是常数。无限群上非零常数函数不属 $c_0(G)$，由定理 181.3 可知只能 $\|\eta\|^2=0$。证毕。

这里的无限性不可省：在有限群上每个函数都属于 $c_0(G)$，故不能由衰减条件排除不变向量。

## 181.3　性质 T、近似不变与直和构造

称酉表示 $\pi$ 有近似不变单位向量，若对任意有限集 $F\subseteq G$ 及 $\varepsilon>0$，存在单位向量 $\eta$ 使 $\|\pi(g)\eta-\eta\|<\varepsilon$ 对所有 $g\in F$ 成立。群具有 Kazhdan 性质 T，若每个有近似不变单位向量的酉表示均有非零不变向量。

**命题 181.5（有限群具有性质 T）。** 任意有限群具有性质 T。

**证明。** 对任意酉表示，若存在单位向量 $\eta$ 使全部 $g\in G$ 的位移范数小于 $1/2$，则平均向量
$$
\bar\eta=\frac1{|G|}\sum_{g\in G}\pi(g)\eta
$$
在左乘置换求和下不变，且 $\|\bar\eta-\eta\|<1/2$，从而不为零。近似不变条件允许取整个有限群为测试集，故结论成立。证毕。

**定理 181.6（无限可数 Haagerup 群不具有性质 T）。** 若无限可数离散群 $G$ 具有 Haagerup 性质，则 $G$ 不具有性质 T。特别地 $F_r$（$2\le r<\infty$）不具有性质 T。

**证明。** 枚举 $G$ 为递增有限集 $F_n$ 的并，由 Haagerup 性质选归一化正定 $\varphi_n\in c_0(G)$，使
$$
\sup_{g\in F_n}|1-\varphi_n(g)|<1/n^2.
$$
构造各自的循环表示 $(\pi_n,H_n,\xi_n)$。由推论 181.4，各 $\pi_n$ 均无非零不变向量。考虑 Hilbert 直和 $H=\bigoplus_{n\ge1}H_n$ 和逐分量作用 $\pi(g)=\bigoplus_n\pi_n(g)$。它是酉表示；若一个向量不变，其每个分量都必须在对应表示中不变，故为零。

另一方面，把 $\xi_n$ 嵌入直和第 $n$ 个分量，记为 $\widehat\xi_n$，仍为单位向量。由 (181.2)，
$$
\sup_{g\in F_n}\|\pi(g)\widehat\xi_n-\widehat\xi_n\|^2<2/n^2.
$$
给定有限集 $F$ 和 $\varepsilon>0$，取 $n$ 足够大使 $F\subseteq F_n$ 且 $\sqrt2/n<\varepsilon$，于是 $\widehat\xi_n$ 满足近似不变条件。直和表示具有近似不变单位向量但没有非零不变向量，违反性质 T。自由群的结论由定理 180.2 应用。证毕。

当 $G=F_r$ 时，也可直接取 $\varphi_{1/n}(g)=e^{-|g|/n}$，无需对有限测试集另外选函数；固定有限词长上界 $L$，位移平方至多 $2(1-e^{-L/n})$。

## 181.4　均匀刚性常数的解释

对于可数离散群，如果具有性质 T，还会得到一个有限测试集及正阈值，统一排除所有无不变向量酉表示中的近似不变单位向量。

**命题 181.7（可数群的有限 Kazhdan 测试）。** 对可数离散群，性质 T 等价于存在有限集 $F\subseteq G$ 和 $\varepsilon>0$，使每个无非零不变向量的酉表示 $\pi$ 及每个单位向量 $\eta$ 都有
$$
\max_{g\in F}\|\pi(g)\eta-\eta\|\ge\varepsilon .
\tag{181.3}
$$

**证明。** 若有 (181.3)，显然不存在既无非零不变向量又具有近似不变单位向量的表示，故性质 T 成立。反向假设没有这样的 $F,\varepsilon$。取递增有限集 $F_n$ 覆盖群；每个 $n$ 存在无非零不变向量的表示 $\pi_n$ 及单位向量 $\eta_n$，使 $F_n$ 上最大位移小于 $1/n$。与定理 181.6 同样取表示直和，在第 $n$ 分量中的 $\eta_n$ 构成近似不变单位向量，而任何不变向量各分量均为零，违反性质 T。证毕。

这说明性质 T 的要求并不是某一个给定表示有谱隙，而是对所有无不变向量的表示给出同一有限集及正的统一常数。第 178 章的自由群共轭表示确实有显式谱隙，但定理 181.6 给出另一个无不变向量而有近似不变向量的表示，两结论并不冲突。Haagerup 紧逼近性质与性质 T 是两种实质不同的结构工具。

## 习题

[查看本章题解](SOLUTIONS.md#第一百八十一章)

<div data-mb-exercise="ch181-ex01">

**练习 181.1（两点正定条件）。** 使用 $e,g$ 两个群元素的正定矩阵，推导 $\varphi(g^{-1})=\overline{\varphi(g)}$ 以及 $|\varphi(g)|\le1$。

</div>

<div data-mb-exercise="ch181-ex02">

**练习 181.2（位移定量估计）。** 对 $F_r$ 的 $\varphi_t$ 循环表示，求长度为 $\ell$ 的群字对循环向量的位移平方。若测试集的最大长度为 $L>0$，证明 $t<\varepsilon^2/(2L)$ 足以使所有位移严格小于 $\varepsilon$。

</div>

<div data-mb-exercise="ch181-ex03">

**练习 181.3（衰减的交叉系数）。** 取 $F_2$ 中 $\varphi_t(g)=e^{-t|g|}$，设 $\eta=\pi_t(a)\xi_t+\pi_t(e)\xi_t$、$\zeta=\pi_t(b)\xi_t$。写出系数 $\langle\eta,\pi_t(g)\zeta\rangle$ 的显式表达。用词长三角不等式控制其绝对值。

</div>

<div data-mb-exercise="ch181-ex04">

**练习 181.4（直和不变向量）。** 设 $(\pi_n,H_n)$ 为任意可数族酉表示。证明直和表示的不变子空间恰为各不变子空间的 Hilbert 直和，而不需要各表示有共同的位移常数。

</div>

<div data-mb-exercise="ch181-ex05">

**练习 181.5（有限群的统一测试）。** 若 $G$ 有限，$\pi$ 没有非零不变向量，证明对每个单位向量 $\eta$，
$$
\frac1{|G|}\sum_{g\in G}\|\pi(g)\eta-\eta\|^2=2.
$$
给出可用的有限 Kazhdan 测试和常数（无需最优性）。

</div>
