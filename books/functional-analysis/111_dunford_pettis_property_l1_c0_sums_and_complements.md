# 第一百一十一章　Dunford–Pettis 性质的直和与有补子空间稳定性

第109、110章已通过双弱零配对判据证明连续函数空间及 AL 空间的 Dunford–Pettis 性质。现在开始研究这项空间性质在构造新 Banach 空间时是否保持。有限个坐标上的配对容易逐项控制，真正的困难是无限直和中质量可能随序列移到远端坐标。本章用一个滑动块构造严格排除弱零序列的这一现象，并将其用于两类直和。

## 111.1 双弱配对与有补子空间

沿用第109章的 DP 性质及等价判据：Banach 空间 $X$ 有 DP 性质，当且仅当

$$
x_n\rightharpoonup0\text{ 于 }X,\qquad
\varphi_n\rightharpoonup0\text{ 于 }X^*
\quad\Longrightarrow\quad
\varphi_n(x_n)\to0.
$$

这里两者都是真正的弱收敛，而不只是弱星收敛。若 $Y$ 为 $X$ 的有补闭子空间，即存在有界投影 $P:X\to Y$（视作取值于 $Y$ 的映射，满足 $P|_Y=I_Y$），并且 $X$ 有 DP 性质，则 $Y$ 也有。

证明：给定 $y_n\rightharpoonup0$ 于 $Y$、$\psi_n\rightharpoonup0$ 于 $Y^*$。有界包含映射 $J:Y\to X$ 使 $Jy_n\rightharpoonup0$ 于 $X$，有界伴随 $P^*:Y^*\to X^*$ 使 $P^*\psi_n\rightharpoonup0$ 于 $X^*$。由 $X$ 的配对判据，

$$
\psi_n(y_n)=(P^*\psi_n)(Jy_n)\to0.
$$

可见投影提供了保持弱收敛的一致线性泛函提升。对一般无补闭子空间，单独使用 Hahn–Banach 延拓每一个泛函，未必能让延拓后的序列在整个 $X^*$ 中弱零，所以不能沿用该证明。

特别地，DP 性质在 Banach 空间有界线性同构下不变，因为同构和伴随逆同构同样保持相应弱收敛及配对。

## 111.2 弱零序列的直和尾部

设 $(X_j)_{j\ge1}$ 为任意 Banach 空间序列，令 $E=(\bigoplus_j X_j)_{\ell^1}$，范数为 $\|x\|=\sum_j\|x_j\|$。其对偶为 $(\bigoplus_jX_j^*)_{\ell^\infty}$，配对是各坐标配对的绝对收敛级数。具体由有界泛函限制到每个坐标而得 $\sup_j\|\varphi_j\|\le\|\varphi\|$；反过来任一这样的有界泛函族定义总配对，范数至多该上确界，并可通过单坐标逼近范数证明相等。

**引理 111.1。** 若 $x^n\rightharpoonup0$ 于 $E$，则

$$
\lim_{N\to\infty}\sup_n\sum_{j>N}\|x_j^n\|=0.
$$

**证明。** 采取反证。若结论失败，存在 $\epsilon>0$ 使每个 $N$ 均存在 $n$ 满足 $\sum_{j>N}\|x_j^n\|>\epsilon$。我们递归构造互不相交的有限坐标块 $(P_k,Q_k]$ 及递增序列 $n_k$，在每个块上选取一个由范数支撑泛函组成的向量 $\varphi^{(k)}$，使最终拼成的单个有界泛函不能将 $x^{n_k}$ 测成弱零。

假设先前块的泛函总和 $a^{(k-1)}$ 已定义，其支撑位于 $j\le Q_{k-1}$，且范数至多一。弱收敛给某 $N_k>n_{k-1}$，使 $|a^{(k-1)}(x^n)|<\epsilon/8$ 对所有 $n\ge N_k$ 成立。对有限多个 $n<N_k$，每个 $x^n$ 绝对可和；故可选 $P_k\ge Q_{k-1}$，使它们在 $P_k$ 之后的各自范数尾均小于 $\epsilon$。由反设，存在 $n_k$ 在 $P_k$ 之后的尾超过 $\epsilon$，故它一定满足 $n_k\ge N_k$。再取 $Q_k>P_k$ 使 $x^{n_k}$ 在 $Q_k$ 后的尾小于 $\epsilon/8$，便有

$$
\sum_{P_k<j\le Q_k}\|x_j^{n_k}\|>7\epsilon/8.
$$

在这一块上，经 Hahn–Banach 为每个非零坐标选 $\varphi_j$，使 $\|\varphi_j\|=1$ 且 $\varphi_j(x_j^{n_k})=\|x_j^{n_k}\|$（复空间也可选择使值为该正实数），零坐标取零。先前块不变，各块之间的空隙取零。所有块不交，因此最终的单个 $\varphi=(\varphi_j)$ 属于 $\ell^\infty$ 对偶且范数至多一。

对 $x^{n_k}$，先前块的总配对绝对值小于 $\epsilon/8$，本块配对实值超过 $7\epsilon/8$，以后块的总配对绝对值不超过 $Q_k$ 后的尾 $\epsilon/8$。故 $\operatorname{Re}\varphi(x^{n_k})>5\epsilon/8$，与弱零矛盾。引理得证。

该引理不意味着 $\|x^n\|\to0$：每个固定坐标内部仍可能有不趋范数零的弱零序列；它只排除了大范数向不受约束的坐标尾部逃逸。

## 111.3 l¹ 直和的稳定性

假设每个 $X_j$ 有 DP 性质。令 $x^n\rightharpoonup0$ 于 $E$，$\varphi^n\rightharpoonup0$ 于 $E^*$。对每个固定 $j$，坐标投影有界，故 $x_j^n\rightharpoonup0$ 于 $X_j$、$\varphi_j^n\rightharpoonup0$ 于 $X_j^*$，从而各自配对趋零。一致有界原理给 $M=\sup_n\|\varphi^n\|<\infty$。对于任意 $N$，

$$
|\varphi^n(x^n)|
\le\sum_{j\le N}|\varphi_j^n(x_j^n)|+M\sum_{j>N}\|x_j^n\|.
$$

由引理先使第二项一致小，再令 $n\to\infty$ 使有限和趋零，得到全配对趋零。由 DP 判据，$E$ 具有 DP 性质。

对于任意指标集 $I$ 而非可数指标，给定序列 $(x^n)$ 的非零坐标支持并仍至多可数；因此可以限制到该可数直和（坐标投影有界，并且相应对偶限制映射有界，保持弱零）。前述证明仍成立。反过来若整个 $\ell^1$ 直和具有 DP 性质，各坐标空间都是有补闭子空间，故都具有 DP。于是这两者等价。

## 111.4 c₀ 直和的对偶稳定性

定义 $D=(\bigoplus_{j\ge1}X_j)_{c_0}$ 为满足 $\|x_j\|\to0$ 的有界分量族，以 $\sup_j\|x_j\|$ 为范数。其对偶为 $(\bigoplus_jX_j^*)_{\ell^1}$。为证明这一点，给定 $\varphi\in D^*$，限制为各坐标 $\varphi_j$。对任意有限集合 $J$，可以在每个坐标的单位球中选 $u_j$，使各 $\varphi_j(u_j)$ 为接近 $\|\varphi_j\|$ 的非负实数。有限支撑的 $u$ 范数至多一，给 $\sum_{j\in J}\|\varphi_j\|\le\|\varphi\|$（将逼近误差令零）。故分量绝对可和；由有限支撑向量的范数密度，$\varphi(x)=\sum_j\varphi_j(x_j)$，反向范数界也成立。

现在令 $x^n\rightharpoonup0$ 于 $D$、$\varphi^n\rightharpoonup0$ 于 $D^*$。固定坐标仍由 DP 判据给配对趋零。所不同的是引理 111.1 应用于弱零的对偶序列 $\varphi^n$，得到 $\sum_{j>N}\|\varphi_j^n\|\to0$ 一致于 $n$。一致有界原理给 $M=\sup_n\|x^n\|<\infty$，因此

$$
|\varphi^n(x^n)|\le\sum_{j\le N}|\varphi_j^n(x_j^n)|+M\sum_{j>N}\|\varphi_j^n\|.
$$

由同样过程得到 $D$ 的 DP 性质。对任意指标集 $I$，$c_0$ 的定义为每个正阈值以上仅有限个坐标；其对偶的 $\ell^1$ 表示亦由有限支撑证明。可数支持化现在用于整个弱零序列 $(\varphi^n)$，并将 $x^n$ 限制到相应坐标，故证明推广。逆向仍由各坐标的有补性得到。

因此 DP 性质在两种端点直和构造下保持；中间 $\ell^p$ 直和的行为并不相同，下一章给出反例。

## 111.5 习题

<div data-mb-exercise="ch111-ex01">

由双弱配对判据证明 DP 性质在有补闭子空间与 Banach 空间同构下保持。

</div>

<div data-mb-exercise="ch111-ex02">

证明 $\ell^1$ 直和与 $\ell^\infty$ 对偶直和的对应；再完整证明引理 111.1 的滑动块构造，其中如何确保 $n_k$ 递增且攻击配对的早期贡献足够小？

</div>

<div data-mb-exercise="ch111-ex03">

证明任意 $\ell^1$ 直和具有 DP 性质当且仅当所有坐标空间具有，包括不可数指标的情形。

</div>

<div data-mb-exercise="ch111-ex04">

证明 $c_0$ 直和的 $\ell^1$ 对偶表示和 DP 稳定性，明确尾部控制发生在对偶而非原空间。

</div>

<div data-mb-exercise="ch111-ex05">

在 $c_0$ 标量空间中证明标准单位向量列弱零，却不具有统一的 $c_0$ 范数尾；对 $\ell^1$ 标量空间解释其标准单位向量列为何不是弱零。说明两种尾控制结论为何不冲突。

</div>

[本章习题解答](SOLUTIONS.md#第一百一十一章)
