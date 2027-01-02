# 第一百一十一章　Dunford–Pettis 性质的直和与有补子空间稳定性

第109、110章应用双弱零配对判据，证明了连续函数空间及 AL 空间的 Dunford–Pettis 性质。本章讨论该性质在有补闭子空间以及两类直和中的稳定性。无限直和的关键在于对弱零序列的范数尾部建立一致估计；为此证明一个滑动块引理。

## 111.1 双弱配对与有补子空间

沿用第109章的 DP 性质及等价判据：Banach 空间 $X$ 有 DP 性质，当且仅当

$$
x_n\rightharpoonup0\text{ 于 }X,\qquad
\varphi_n\rightharpoonup0\text{ 于 }X^*
\quad\Longrightarrow\quad
\varphi_n(x_n)\to0.
$$

两项假设均为弱收敛；尤其对偶序列须弱收敛而非仅弱星收敛。若 $Y$ 为 $X$ 的有补闭子空间，即存在有界投影 $P:X\to Y$（视作取值于 $Y$ 的映射，满足 $P|_Y=I_Y$），并且 $X$ 有 DP 性质，则 $Y$ 也有。

证明：给定 $y_n\rightharpoonup0$ 于 $Y$、$\psi_n\rightharpoonup0$ 于 $Y^*$。有界包含映射 $J:Y\to X$ 使 $Jy_n\rightharpoonup0$ 于 $X$，有界伴随 $P^*:Y^*\to X^*$ 使 $P^*\psi_n\rightharpoonup0$ 于 $X^*$。由 $X$ 的配对判据，

$$
\psi_n(y_n)=(P^*\psi_n)(Jy_n)\to0.
$$

由 $PJ=I_Y$，有 $(P^*\psi_n)(Jy_n)=\psi_n(PJy_n)=\psi_n(y_n)$，故 $Y$ 具有 DP 性质。此处由同一个有界线性算子 $P^*$ 延拓所有泛函，保证弱零性：对任意 $F\in X^{**}$，$F\circ P^*\in Y^{**}$，故 $F(P^*\psi_n)\to0$。一般无补闭子空间中，Hahn–Banach 的逐个延拓未必保持整个对偶序列弱零性，因此不能直接应用同一证明。

特别地，DP 性质在 Banach 空间有界线性同构下不变，同构与其逆的伴随均保持弱收敛及相应配对。

## 111.2 ℓ¹ 直和弱零序列的范数尾和一致性

设 $(X_j)_{j\ge1}$ 为 Banach 空间序列，$E=(\bigoplus_jX_j)_{\ell^1}$、$\|x\|=\sum_j\|x_j\|$。记 $i_j:X_j\to E$ 为第 $j$ 个坐标的包含映射。对 $\varphi\in E^*$，定义 $\varphi_j=\varphi\circ i_j\in X_j^*$，于是 $\sup_j\|\varphi_j\|\le\|\varphi\|$。有限支撑向量按范数稠密，故 $\varphi(x)=\sum_j\varphi_j(x_j)$。反之，对任何满足 $M=\sup_j\|\varphi_j\|<\infty$ 的泛函族，该形式的级数绝对收敛，因为 $\sum_j|\varphi_j(x_j)|\le M\|x\|$，并定义范数至多 $M$ 的连续线性泛函。在各单一坐标上近似达到泛函范数，知该范数亦不小于 $\sup_j\|\varphi_j\|$。所以 $E^*$ 等距同构于 $(\bigoplus_jX_j^*)_{\ell^\infty}$，以该级数作配对。

**引理 111.1。** 若 $x^n\rightharpoonup0$ 于 $E$，则

$$
\lim_{N\to\infty}\sup_n\sum_{j>N}\|x_j^n\|=0.
$$

**证明。** 对每个 $N$，令 $b_N=\sup_n\sum_{j>N}\|x_j^n\|$，它由序列范数有界性知有限且随 $N$ 单调不增。若结论不成立，则 $\inf_N b_N>0$，取 $0<\epsilon<\inf_N b_N$。于是每个 $N$ 均存在 $n$ 使 $\sum_{j>N}\|x_j^n\|>\epsilon$。下面递归选取有限坐标块 $(P_k,Q_k]$，要求 $Q_{k-1}\le P_k<Q_k$，并选严格递增的序列索引 $n_k$，在每个块上构造支持泛函，最终得到一个连续线性泛函，其在该子序列上的取值不趋零。

令 $Q_0=n_0=0$、$a^{(0)}=0$。假设前 $k-1$ 个块上的总泛函 $a^{(k-1)}$ 已定义，其坐标支撑包含于 $j\le Q_{k-1}$，且范数不超过一。由 $x^n\rightharpoonup0$，可取 $N_k>n_{k-1}$，使 $|a^{(k-1)}(x^n)|<\epsilon/8$ 对所有 $n\ge N_k$ 成立。对于有限多个 $n<N_k$，利用其范数尾和趋零可统一取 $P_k\ge Q_{k-1}$，使 $\sum_{j>P_k}\|x_j^n\|<\epsilon$ 对这些 $n$ 均成立。再由反设选 $n_k$ 使 $\sum_{j>P_k}\|x_j^{n_k}\|>\epsilon$；该索引必满足 $n_k\ge N_k>n_{k-1}$。最后取 $Q_k>P_k$ 使 $\sum_{j>Q_k}\|x_j^{n_k}\|<\epsilon/8$，于是

$$
\sum_{P_k<j\le Q_k}\|x_j^{n_k}\|>7\epsilon/8.
$$

在这一块上，由 Hahn–Banach 定理 为每个非零坐标选 $\varphi_j$，使 $\|\varphi_j\|=1$ 且 $\varphi_j(x_j^{n_k})=\|x_j^{n_k}\|$（复空间也可选择使值为该正实数），零坐标上取零泛函。先前块不变，各块之间的空隙取零。所有块不交，因此所得整体泛函 $\varphi=(\varphi_j)$ 属于 $\ell^\infty$ 对偶且范数至多一。

对 $x^{n_k}$，先前块的总配对绝对值小于 $\epsilon/8$，当前块配对的实值超过 $7\epsilon/8$，后续各块的总配对绝对值不超过 $Q_k$ 后的尾 $\epsilon/8$。故 $\operatorname{Re}\varphi(x^{n_k})>5\epsilon/8$，与弱收敛于零矛盾。引理得证。

该引理并不蕴涵 $\|x^n\|\to0$：每个固定坐标内部仍可存在不按范数收敛于零的弱零序列；该引理仅保证范数尾和关于序列指标一致趋零。

## 111.3 ℓ¹ 直和的 DP 性质

假设每个 $X_j$ 有 DP 性质。令 $x^n\rightharpoonup0$ 于 $E$，$\varphi^n\rightharpoonup0$ 于 $E^*$。对每个固定 $j$，原空间及对偶空间的坐标投影均有界，故 $x_j^n\rightharpoonup0$ 于 $X_j$、$\varphi_j^n\rightharpoonup0$ 于 $X_j^*$，故对应配对趋于零。一致有界原理给 $M=\sup_n\|\varphi^n\|<\infty$。对于任意 $N$，

$$
|\varphi^n(x^n)|
\le\sum_{j\le N}|\varphi_j^n(x_j^n)|+M\sum_{j>N}\|x_j^n\|.
$$

由引理先使第二项关于序列指标一致地充分小，再令 $n\to\infty$ 有限和即趋于零，得到全配对趋零。由 DP 判据，$E$ 具有 DP 性质。

对任意指标集 $I$，给定双弱零序列 $x^n,\varphi^n$。每个 $x^n$ 的非零坐标至多可数，其并集 $J$ 仍至多可数。取闭直和子空间 $E_J$，坐标截断 $P_J:E\to E_J$ 及包含映射 $i:E_J\to E$ 均有界线性。故 $P_Jx^n\in E_J$ 弱零（且 $iP_Jx^n=x^n$），$\psi^n=i^*\varphi^n\in E_J^*$ 弱零；由已证可数情形知 $\psi^n(P_Jx^n)=\varphi^n(x^n)\to0$。有限或空 $J$ 同理，空集合时所有 $x^n=0$。反之每个坐标空间在整体直和中是范数不超过一的坐标投影所补的闭子空间，故由111.1继承 DP 性质。因此任意 $\ell^1$ 直和有 DP 性质当且仅当全体坐标空间均有 DP 性质。

## 111.4 c₀ 直和的对偶及 DP 性质

定义 $D=(\bigoplus_{j\ge1}X_j)_{c_0}$ 为满足 $\|x_j\|\to0$ 的分量族，范数为 $\sup_j\|x_j\|$。其对偶为 $(\bigoplus_jX_j^*)_{\ell^1}$。事实上，给定 $\varphi\in D^*$，令 $\varphi_j=\varphi\circ i_j$ 为坐标限制。对任意非空有限指标集 $J$ 与 $\eta>0$，在每个坐标的单位球内选 $u_j$，经适当相位调整使 $\varphi_j(u_j)\ge0$ 且 $\varphi_j(u_j)>\|\varphi_j\|-\eta/|J|$。这些向量及其他坐标取零构成 $u\in B_D$，因此 $\sum_{j\in J}\|\varphi_j\|<\varphi(u)+\eta\le\|\varphi\|+\eta$。令 $\eta\downarrow0$，再对有限指标集取上确界，得到 $\sum_j\|\varphi_j\|\le\|\varphi\|$。由有限支撑向量稠密及绝对和估计，$\varphi(x)=\sum_j\varphi_j(x_j)$，且 $\|\varphi\|\le\sum_j\|\varphi_j\|$。反向，任意范数可和的泛函族均由该级数定义连续线性泛函，故上述等距识别成立。

现在令 $x^n\rightharpoonup0$ 于 $D$、$\varphi^n\rightharpoonup0$ 于 $D^*$。假定各坐标空间都有 DP 性质，固定坐标仍由 DP 判据给配对趋零。所不同的是引理 111.1 应用于弱零的对偶序列 $\varphi^n$，得到 $\sum_{j>N}\|\varphi_j^n\|\to0$ 一致于 $n$。一致有界原理给 $M=\sup_n\|x^n\|<\infty$，因此

$$
|\varphi^n(x^n)|\le\sum_{j\le N}|\varphi_j^n(x_j^n)|+M\sum_{j>N}\|\varphi_j^n\|.
$$

先由引理111.1选 $N$ 使第二项关于 $n$ 一致充分小，再令 $n\to\infty$ 使有限和趋零，故 $D$ 有 DP 性质。对任意指标集 $I$，定义 $c_0$ 直和为对任意 $\epsilon>0$、集合 $\{i:\|x_i\|\ge\epsilon\}$ 有限的分量族；有限支撑向量仍稠密，故对偶仍为 $\ell^1$ 直和（用有限指标集测试）。双弱零序列 $x^n,\varphi^n$ 的配对仅涉及 $\varphi^n$ 非零支撑的并集 $J$，该集至多可数。将原序列经有界坐标截断限制到 $D_J$，并将对偶序列经有界包含映射的伴随限制到 $D_J^*$，二者均弱零，且配对不变。由可数情形得结论；逆向仍由各坐标空间的有补性成立。

因此 DP 性质在的两种端点直和中保持；中间 $\ell^p$ 直和的未必保持该性质，下一章给出反例。

## 111.5 习题

<div data-mb-exercise="ch111-ex01">

由双弱配对判据证明 DP 性质在有补闭子空间与 Banach 空间同构下保持。

</div>

<div data-mb-exercise="ch111-ex02">

证明 $\ell^1$ 直和与 $\ell^\infty$ 对偶直和的对应；再完整证明引理 111.1 的滑动块构造，说明选择 $n_k$ 保持严格递增并控制此前各块配对值的步骤。

</div>

<div data-mb-exercise="ch111-ex03">

证明任意 $\ell^1$ 直和具有 DP 性质当且仅当所有坐标空间具有，包括不可数指标的情形。

</div>

<div data-mb-exercise="ch111-ex04">

证明 $c_0$ 直和的 $\ell^1$ 对偶表示和 DP 稳定性，明确尾部控制发生在对偶而非原空间。

</div>

<div data-mb-exercise="ch111-ex05">

在 $c_0$ 标量空间中证明标准单位向量列弱零，却不具有一致的 $c_0$ 范数尾；对 $\ell^1$ 标量空间证明其标准单位向量列不弱收敛于零。说明上述结果与引理的关系。

</div>

[本章习题解答](SOLUTIONS.md#第一百一十一章)
