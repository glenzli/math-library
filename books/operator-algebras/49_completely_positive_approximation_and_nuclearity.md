# 第四十九章　有限矩阵逼近怎样消掉两种张量范数的差

同一份代数张量可以受空间表示控制，也可以送入更一般的交换表示。要证明这两种范数在整个代数上相同，一个办法是先把有限多项送到矩阵代数，再把结果送回来。不过，来回两张图都不是星同态，只有完全正性；本章先证明这样的图仍能控制两种张量范数，再把逼近误差限制在所选有限项上。

## 49.1　张量映射的范数控制

本章各代数都是非零含幺 $C^*$ 代数；$\odot$ 及两种张量范数使用[第四十八章](48_spatial_and_maximal_cstar_tensor_norms.md)的约定。对线性 $\phi:\mathcal A\to\mathcal C$，记 $\phi\odot\operatorname{id}_{\mathcal B}$ 为逐项送 $a\otimes b$ 到 $\phi(a)\otimes b$ 的线性映射。

**命题 49.1（含幺完全正映射的张量收缩性）。** 若 $\phi$ 含幺且完全正，则 $\phi\odot\operatorname{id}_{\mathcal B}$ 对最小范数与最大范数分别都是收缩。

**证明。** 对最小范数，先用忠实含幺表示实现各代数。对 $\mathcal B$ 的表示空间取一个有限维子空间 $F$，分别压缩张量映射两端的算子，使 $\mathcal B$ 因子落在 $\mathcal B(F)$ 中。选取 $F$ 的正交基后，张量映射在这些压缩上就是 $\phi$ 的 $\dim F$ 阶放大。[第四十四章](44_stinespring_dilation_and_multiplicative_domain.md)的 Stinespring 公式在每个矩阵阶数仍是用等距嵌入作压缩，所以该放大为收缩。输入压缩的范数不超过输入张量算子的范数。然后让 $F$ 遍历有限维子空间：输出压缩在强拓扑下收敛到输出张量算子，因此所需范数界成立。

对最大范数，取 $\mathcal C,\mathcal B$ 在 $L$ 上的一对交换表示 $\sigma,\rho$，令 $\Theta=\sigma\phi$。它含幺且完全正，所有 $\Theta(a)$ 与 $\rho(b)$ 交换。取 $\Theta$ 的最小膨胀 $(\pi,K,V)$。对每个 $b$，在稠密生成向量上定义
$$
\widehat\rho(b)\sum_i\pi(a_i)V\xi_i
=\sum_i\pi(a_i)V\rho(b)\xi_i.
\tag{49.1}
$$
要证明它良定义，记 $G=[\Theta(a_i^*a_j)]\ge0$，令 $D_b$ 为 $L^{\oplus n}$ 上逐分量的 $\rho(b)$。原向量的范数平方为 $\|G^{1/2}(\xi_i)_i\|^2$，新向量的范数平方为 $\|G^{1/2}D_b(\xi_i)_i\|^2$。因为 $D_b$ 与 $G$ 的各块作用交换，它与 $G$ 及其正平方根交换；故新范数至多为 $\|b\|$ 乘旧范数。特别地，零向量仍送到零向量，(49.1) 良定义且有界。复线性、乘法和保单位可逐项从 $\rho$ 验证。取两组生成向量的内积时，由 $\rho(b)^*\Theta(a_i^*c_j)=\Theta(a_i^*c_j)\rho(b^*)$ 得 $\widehat\rho(b)^*=\widehat\rho(b^*)$。由 $\pi(a)$ 只左乘代数因子，它也与 $\widehat\rho(b)$ 交换。

再取 $a_i=1$ 得 $\widehat\rho(b)V=V\rho(b)$，于是对 $z=\sum_i a_i\otimes b_i$，
$$
\sum_i\sigma(\phi(a_i))\rho(b_i)
=V^*\left(\sum_i\pi(a_i)\widehat\rho(b_i)\right)V.
$$
由于 $V$ 等距且 $\pi,\widehat\rho$ 交换，左侧范数不超过 $\|z\|_{\max}$。对目标中任意 $\sigma,\rho$ 取上确界，证明最大范数下的收缩性。

## 49.2　矩阵代数不会产生额外的范数

**命题 49.2（矩阵因子的两个范数相同）。** 对每个 $n\ge1$ 和 $\mathcal B$，$M_n(\mathbb C)\odot\mathcal B$ 的最小与最大范数相等，其完备化就是 $M_n(\mathcal B)$。

**证明。** 设 $\pi,\rho$ 是同一空间 $L$ 上的一对交换表示，第一份来自 $M_n(\mathbb C)$。零空间的表示不影响范数，以下设 $L\ne0$。令 $L_0=\pi(E_{11})L$，定义 $U:\mathbb C^n\otimes L_0\to L$ 为 $U(e_i\otimes\xi)=\pi(E_{i1})\xi$。因为 $\pi(E_{i1})^*\pi(E_{j1})=\delta_{ij}\pi(E_{11})$，$U$ 等距；其像包含各 $\pi(E_{ii})L$（用 $\pi(E_{i1})\pi(E_{1i})$），它们的正交和是全空间，所以 $U$ 酉。在此坐标下，$\pi(a)=a\otimes I_{L_0}$。$\rho(b)$ 与 $\pi(E_{11})$ 交换，故限制到 $L_0$ 定义一个表示 $\rho_0$；再与每个 $\pi(E_{i1})$ 交换，说明在所有 $n$ 个分量都是同一个 $\rho_0(b)$，即 $\rho(b)$ 在新坐标下为 $I_n\otimes\rho_0(b)$。因此每一对交换实现都等价于一个空间实现，由定理 48.1，其范数不超过最小范数。反向不等式总成立，故两者相等。用忠实 $\mathcal B$ 表示，在空间张量中 $\sum E_{ij}\otimes b_{ij}$ 恰按 $[b_{ij}]$ 表示，所以完成后是 $M_n(\mathcal B)$。

## 49.3　用完全正逼近推出核性

称 $\mathcal A$ 是核的，若对每个非零含幺 $C^*$ 代数 $\mathcal B$，$\mathcal A\odot\mathcal B$ 上的最小与最大范数相同。本章只证明一个足够的逼近判据，不把逆向当作已证事实。

**定理 49.3（完全正逼近推出核性）。** 假定对任意有限集 $F\subseteq\mathcal A$ 和 $\varepsilon>0$，都有某个 $n\ge1$ 及含幺完全正映射
$$
\mathcal A\xrightarrow{\ \phi\ }M_n(\mathbb C)
  \xrightarrow{\ \psi\ }\mathcal A,
\qquad \|\psi\phi(a)-a\|<\varepsilon\quad(a\in F).
\tag{49.2}
$$
则 $\mathcal A$ 是核的。

**证明。** 给 $z=\sum_i a_i\otimes b_i$，取 $F=\{a_i\}_i$，并令 $z_\varepsilon=\sum_i\psi\phi(a_i)\otimes b_i$。简单张量的最大范数等于两因子范数之积，故
$$
\|z-z_\varepsilon\|_{\max}\le \varepsilon\sum_i\|b_i\|.
$$
另外，先用 $\psi\odot\operatorname{id}$ 在最大范数下的收缩性，再用命题 49.2，以及 $\phi\odot\operatorname{id}$ 在最小范数下的收缩性，得到
$$
\|z_\varepsilon\|_{\max}
\le\|(\phi\odot\operatorname{id})(z)\|_{\max}
=\|(\phi\odot\operatorname{id})(z)\|_{\min}
\le\|z\|_{\min}.
$$
令 $\varepsilon\downarrow0$，得到 $\|z\|_{\max}\le\|z\|_{\min}$；相反不等式早已成立。因为只测试一份有限张量和，不必要求 (49.2) 一次逼近整个单位球。

**推论 49.4（紧空间上的连续函数代数）。** 对任意非空紧 Hausdorff 空间 $X$，$C(X)$ 满足 (49.2)，从而是核的。

**证明。** 给有限集 $F\subset C(X)$ 和 $\varepsilon>0$。若 $F=\varnothing$，取任一点态再映入常数即可。否则用紧性选 $x_1,\ldots,x_n$，使每个 $x\in X$ 都有某个 $j$ 满足 $\max_{f\in F}|f(x)-f(x_j)|<\varepsilon/2$。具体地，这些不等式定义以每个 $x_j$ 为中心的开集，取有限子覆盖。令
$$
w_j(x)=\max\bigl(0,\varepsilon/2-\max_{f\in F}|f(x)-f(x_j)|\bigr),
\qquad p_j=w_j/\sum_\ell w_\ell .
$$
分母处处严格正，所以 $p_j$ 连续、非负且和为一。令
$\phi(f)=\operatorname{diag}(f(x_1),\ldots,f(x_n))$，
$\psi(a)(x)=\sum_j p_j(x)a_{jj}$。
$\phi$ 是含幺星同态，故完全正。任一矩阵阶数上，各对角读数是压缩，取 $p_j(x)$ 加权仍正；由于连续矩阵值函数的正性逐点可检验（正平方根可在公共谱区间一致用多项式逼近），$\psi$ 完全正。它含幺，因为 $\sum_jp_j=1$。若 $p_j(x)>0$，则对 $f\in F$ 的相应误差小于 $\varepsilon/2$。加权平均给 $\|\psi\phi(f)-f\|_\infty\le\varepsilon/2<\varepsilon$，应用定理 49.3 即得结论。

## 习题

[查看本章题解](SOLUTIONS.md#第四十九章)

<div data-mb-exercise="ch49-ex01">

**练习 49.1（矩阵值函数的实际张量范数）。** 对非空紧 Hausdorff 空间 $X$，取 $f_{ij}\in C(X)$。证明两个张量范数都使 $\sum E_{ij}\otimes f_{ij}$ 的范数等于 $\sup_{x\in X}\|[f_{ij}(x)]\|$。说明为何这个范数通常不能用所有坐标范数的最大值代替。

</div>

<div data-mb-exercise="ch49-ex02">

**练习 49.2（均匀网格的具体逼近误差）。** 在 $C([0,1])$ 中令 $x_j=j/m$（$j=0,\ldots,m$，$m\ge1$）。令 $\phi$ 取这些点的函数值成为矩阵对角元，令 $\psi$ 将一个矩阵的对角值作分段线性插值。证明两者含幺完全正；说明 $\psi\phi$ 对 $1,t$ 精确，而对 $t^2$ 的一致误差恰为 $1/(4m^2)$。

</div>

<div data-mb-exercise="ch49-ex03">

**练习 49.3（子代数上的期望提供回程）。** 设 $\mathcal A$ 包含一族共享单位的有限维子代数，每个都已给出与某个有限个满矩阵代数的直积的星同构。假设对任意有限集 $F\subset\mathcal A$、任意 $\varepsilon>0$，总可从同一个这样的子代数 $\mathcal D$ 中为每个 $a\in F$ 选到 $d_a$ 使 $\|a-d_a\|<\varepsilon/3$。用内射性构造一个到 $\mathcal D$ 的条件期望，并证明 $\mathcal A$ 满足 (49.2)。

</div>

<div data-mb-exercise="ch49-ex04">

**练习 49.4（收缩不意味着乘法保持）。** 令 $\phi:M_2(\mathbb C)\to M_2(\mathbb C)$ 为保留对角元的映射，令 $\mathcal B$ 为任意非零含幺 $C^*$ 代数。证明 $\phi\odot\operatorname{id}_{\mathcal B}$ 在两种范数下都是收缩，但不保持乘法；给出由两个矩阵单位张成的明确反例。

</div>

<div data-mb-exercise="ch49-ex05">

**练习 49.5（一个可写出坐标的交换提升）。** 取 $\mathcal A=\mathbb C^2$、非零 Hilbert 空间 $L$，令 $\Theta(a_1,a_2)=\tfrac12(a_1+a_2)I_L$。给定任意含幺表示 $\rho:\mathcal B\to\mathcal B(L)$，写出 $\Theta$ 的最小膨胀以及命题 49.1 证明中的 $\widehat\rho$，逐个验证交换关系和 $V$ 的相容性。

</div>
