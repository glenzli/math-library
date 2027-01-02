# 第一百一十三章　有限制集合、Gelfand–Phillips 性质与对偶序列

Dunford–Pettis 性质使用原空间和对偶空间中的双弱零序列刻画空间性质。本章考虑对偶序列在弱星拓扑下收敛于零时在有界集合上的一致收敛性，据此定义有限制集合及 Gelfand–Phillips 性质。本章先建立基本关系，再证明所有具有弱星序列紧对偶球的空间都满足 Gelfand–Phillips 性质，包括可分空间与自反空间。

## 113.1 对偶上的两类一致收敛

设 $X$ 为 Banach 空间，$A\subset X$ 是非空有界集合。称 $A$ 为有限制集合（limited set），若任意弱星零序列 $\varphi_n\rightharpoonup^*0$ 于 $X^*$，均满足

$$
\sup_{x\in A}|\varphi_n(x)|\longrightarrow0.
$$

弱星零表示在每个固定 $x\in X$ 上的配对趋于零；有限制性要求这种收敛在整个 $A$ 上一致。有界性本身并不足以保证有限制性。称 $A$ 为 Dunford–Pettis 集合，如果同一结论只要求对弱零（非仅弱星零）的对偶序列成立。由于 $X^*$ 的弱拓扑强于弱星拓扑，所以有限制集合一定是 DP 集合，逆命题一般不成立。

任何范数相对紧的集合都是有限制集合：若 $\varphi_n$ 弱星零，由一致有界原理 $\sup_n\|\varphi_n\|=M<\infty$。给定 $\epsilon>0$，在 $A$ 的范数紧闭包中取有限 $\epsilon$ 网 $x_1,\ldots,x_N$。对每个 $x\in A$ 选距离小于 $\epsilon$ 的网点，则

$$
|\varphi_n(x)|\le\max_j|\varphi_n(x_j)|+M\epsilon.
$$

有限项最大值趋零，再令 $\epsilon\to0$ 即得一致收敛。空集情形可约定性质自动成立。

若 Banach 空间 $X$ 中每个有限制有界集合均范数相对紧，则称其具有 Gelfand–Phillips 性质（GP 性质）。该性质区别于第109章的 DP 空间性质，两者使用不同的对偶序列要求和紧性目标。

## 113.2 DP 空间的集合刻画

**定理 113.1。** Banach 空间 $X$ 具有 DP 性质，当且仅当它的每个相对弱紧集合都是 DP 集合。

**证明。** 先设 $X$ 有 DP 性质。若相对弱紧的 $A$ 不是 DP 集合，则存在弱零对偶序列 $\varphi_n$ 满足 $\sup_A|\varphi_n(x)|$ 不趋零。取子列后可选 $x_n\in A$ 和 $\epsilon>0$，使 $|\varphi_n(x_n)|\ge\epsilon$。由于 $A$ 相对弱紧，其弱闭包弱紧；Eberlein–Šmulian 定理可取子列 $x_{n_k}\rightharpoonup x$，故 $x_{n_k}-x$ 弱零。第109章的双弱配对判据知 $\varphi_{n_k}(x_{n_k}-x)\to0$，而 $\varphi_{n_k}(x)\to0$，从而 $\varphi_{n_k}(x_{n_k})\to0$，矛盾。

反之，若每个相对弱紧集合都是 DP 集合，任取 $x_n\rightharpoonup0$ 于 $X$，$\varphi_n\rightharpoonup0$ 于 $X^*$。集合 $\{0,x_1,x_2,\ldots\}$ 在弱拓扑中紧，因为收敛序列及其极限组成的集合紧（任一开覆盖中覆盖零的一个开集已覆盖全部充分晚的项，其余至多有限项）。故 $\sup_m|\varphi_n(x_m)|\to0$，从而 $|\varphi_n(x_n)|\to0$。由配对判据得到 DP 性质。

下面给出反例： DP 集合与有限制集合未必一致。在 $c_0$ 中，标准基向量 $e_n$ 弱零（因为对偶为 $\ell^1$），而 $c_0$ 具有 DP 性质（第111章）。因此 $\{e_n:n\ge1\}$ 是 DP 集合，但不是有限制集合：对偶坐标泛函 $e_j^*\in\ell^1$ 是弱星零的，因为每个 $x\in c_0$ 有 $e_j^*(x)=x_j\to0$，而 $\sup_n|e_j^*(e_n)|=1$。

## 113.3 弱星序列紧对偶球与 GP 性质

**定理 113.2。** 若 $B_{X^*}$ 在弱星拓扑下序列紧，则 $X$ 有 GP 性质。

**证明。** 先证明一个有限维逼近引理：若 $A$ 是有界但非范数相对紧的集合，则存在 $\epsilon>0$，对每个有限维子空间 $E\subset X$，均可找 $x\in A$ 使 $\operatorname{dist}(x,E)>\epsilon$。反设结论不成立，对每个 $\epsilon>0$ 存在某有限维 $E$ 使所有 $x\in A$ 与 $E$ 的距离不超过 $\epsilon$。为每个 $x$ 选一个误差至多 $2\epsilon$ 的 $E$ 中近似向量，由有限维有界集全有界，取有限 $\epsilon$ 网覆盖这些近似向量，从而得到 $A$ 的有限 $3\epsilon$ 网。令 $\epsilon$ 任意小便知 $A$ 全有界；因 $X$ 完备，闭包范数紧，矛盾。

设有限制集合 $A$ 不相对紧，由该引理递归选择 $x_n\in A$，使 $\operatorname{dist}(x_n,E_{n-1})>\epsilon$，其中 $E_{n-1}=\operatorname{span}\{x_1,\ldots,x_{n-1}\}$。在商空间 $X/E_{n-1}$ 中对 $x_n+E_{n-1}$ 使用 Hahn–Banach 支持泛函，再与商映射复合，得到 $\varphi_n\in B_{X^*}$ 满足

$$
\varphi_n|_{E_{n-1}}=0,\qquad\varphi_n(x_n)=\operatorname{dist}(x_n,E_{n-1})>\epsilon.
$$

按弱星序列紧性取子列 $\varphi_{n_k}\rightharpoonup^*\varphi$。对每个固定 $j$，当 $n_k>j$ 时 $\varphi_{n_k}(x_j)=0$，所以 $\varphi(x_j)=0$。令 $\psi_k=\varphi_{n_k}-\varphi$，则它弱星零，而

$$
\sup_{x\in A}|\psi_k(x)|\ge|\psi_k(x_{n_k})|=|\varphi_{n_k}(x_{n_k})|>\epsilon.
$$

与有限制性矛盾，定理得证。该论证依赖于序列紧性而非仅拓扑紧性；一般非可度量的弱星紧单位球不能只凭紧性自动抽取收敛子列。

若 $X$ 可分，可在其范数稠密的可数点集上对单位球中的任意序列选取逐点评价收敛的对角子列；一致范数界将其逐点 Cauchy 性推广至所有 $x\in X$，极限定义有界线性泛函。因此其对偶球弱星序列紧。若 $X$ 自反，则 $X^*$ 自反、对偶的弱与弱星拓扑相同，单位球弱紧且由 Eberlein–Šmulian 弱序列紧。因此这两类空间都具有 GP 性质。

## 113.4 有限制算子及反向的限制

有界算子 $T:E\to X$ 称为有限制算子，若 $T(B_E)$ 为有限制集合。等价地每个 $\varphi_n\rightharpoonup^*0$ 于 $X^*$ 都满足

$$
\|T^*\varphi_n\|_{E^*}
=\sup_{u\in B_E}|\varphi_n(Tu)|\to0.
$$

该式由伴随算子的范数定义得到，不需要额外的范数可达性。紧算子一定有限制；若值域 $X$ 有 GP 性质，则任一有限制算子自动紧，因为它的单位球像相对紧。特别地，在可分或自反值域中，所述伴随对弱星零序列的范数检验即是紧算子的充要条件。

此外，有限制集合在改变环境空间时需区别两个方向：若 $Y$ 是 $X$ 的闭子空间、$A\subset Y$ 在 $Y$ 中有限制，则对 $X^*$ 的弱星零序列，其在 $Y$ 上的限制仍弱星零，所以 $A$ 在 $X$ 中也有限制。若 $Y$ 在 $X$ 中有补，则反向也成立：由投影伴随可将 $Y^*$ 的弱星零序列提升为 $X^*$ 的弱星零序列。对一般无补子空间，Hahn–Banach 的逐个延拓未必保持弱星零。这一点与 DP 性质的子空间问题相似，下一章将给出一个明确反例。

## 113.5 习题

<div data-mb-exercise="ch113-ex01">

证明范数相对紧集合有限制，有限制集合是 DP 集合；在 $c_0$ 中构造 DP 集合并证明其不是有限制集合。

</div>

<div data-mb-exercise="ch113-ex02">

使用 Eberlein–Šmulian 和双弱配对判据证明 DP 空间性质等价于每个相对弱紧集合均为 DP 集合。

</div>

<div data-mb-exercise="ch113-ex03">

证明非相对紧的有界集合对任意有限维子空间均存在与其距离超过统一正数的点，再用 Hahn–Banach 与弱星序列紧性证明定理 113.2。

</div>

<div data-mb-exercise="ch113-ex04">

分别证明可分 Banach 空间与自反 Banach 空间具有 GP 性质，说明各自使用的序列紧性依据。

</div>

<div data-mb-exercise="ch113-ex05">

证明有限制算子的伴随弱星范数检验，并证明若值域具有 GP 性质，则有限制算子与紧算子等价。证明有限制集合从闭子空间到母空间的传递及有补时的反传递。

</div>

[本章习题解答](SOLUTIONS.md#第一百一十三章)
