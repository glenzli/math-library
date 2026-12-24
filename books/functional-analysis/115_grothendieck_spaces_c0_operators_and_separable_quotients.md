# 第一百一十五章 Grothendieck 空间、到 c₀ 的算子与可分商

弱星收敛只要求对原空间中的每个向量进行逐点测试，而弱收敛还要求对双对偶的所有泛函进行测试。虽然这两种拓扑一般明显不同，某些 Banach 空间上两种对偶序列收敛却完全一致。本章介绍这一 Grothendieck 性质，并将它转化为到可分空间的算子的弱紧性。这不仅说明其与反身性之间的关系，而且能够解释为什么它对可数坐标、可分商和有界投影产生很强的限制。下一章将用 Phillips 引理及经典测度弱紧判据证明一个重要的非反身例子。

## 115.1 序列性质与算子表述

Banach 空间 $X$ 称为 Grothendieck 空间，若每个 $X^*$ 中的弱星零序列同时为弱零序列：

$$
\varphi_n(x)\to0\quad\forall x\in X
\quad\Longrightarrow\quad
x^{**}(\varphi_n)\to0\quad\forall x^{**}\in X^{**}.
$$

通过减去极限，这也等价于每个弱星收敛的序列均弱收敛于同一极限。弱星收敛已由一致有界原理自动保证序列在范数下有界。这里定义的是序列条件，不声称弱星与弱拓扑在整个对偶上相同。

**定理。** $X$ 为 Grothendieck 空间当且仅当每个有界线性算子 $T:X\to c_0$ 都弱紧。

先假设 $X$ 具有该性质。记 $\varphi_n=T^*e_n$，其中 $e_n$ 是 $c_0^*=\ell^1$ 的标准基。由于 $Tx\in c_0$，有 $\varphi_n(x)=(Tx)_n\to0$，故 $(\varphi_n)$ 弱星零，再由假设得其弱零。另一方面对任一 $x^{**}\in X^{**}$，

$$
(T^{**}x^{**})_n=x^{**}(T^*e_n)=x^{**}(\varphi_n)\to0.
$$

于是 $T^{**}$ 的像落入 $c_0$ 的规范副本（其双对偶为 $\ell^\infty$），由第46章 Gantmacher 判据，$T$ 弱紧。

反过来，给定弱星零列 $(\varphi_n)$，定义 $Tx=(\varphi_n(x))_n$。由弱星零性，$Tx\in c_0$；由一致有界原理，$T$ 有界线性。根据假设它弱紧，故 $T^{**}x^{**}\in c_0$。同一坐标等式给出 $x^{**}(\varphi_n)\to0$，证明弱零性。这个刻画避免了直接描述未知的双对偶中的全部元素。

## 115.2 可分目标的更强结论

若 $X$ 具有 Grothendieck 性质，而 $Y$ 为可分 Banach 空间，则任意有界线性 $T:X\to Y$ 都弱紧。证明：$Y^*$ 单位球弱星序列紧（可由稠密可数测试点的对角抽取及一致范数界证明）。给定 $T^*(B_{Y^*})$ 中的任意序列，从其原像单位球中抽取弱星收敛子列 $\psi_{n_j}\overset{*}{\rightharpoonup}\psi$。由于伴随算子对弱星拓扑连续，$T^*\psi_{n_j}\overset{*}{\rightharpoonup}T^*\psi$，由 Grothendieck 性质知其弱收敛。Eberlein–Šmulian 定理的相对弱紧版本说明 $T^*(B_{Y^*})$ 相对弱紧。因此 $T^*$ 弱紧，而 Gantmacher 定理的伴随等价性给 $T$ 弱紧。

反身空间满足 Grothendieck 性质，因为此时对偶的双对偶测试全来自原空间。若 $X$ 本身可分且 Grothendieck，令 $T=I_X$ 代入上述结论，则单位球相对弱紧且弱闭，故弱紧，$X$ 反身。从而在可分 Banach 空间类中，Grothendieck 性质与反身性等价；只有在可能不可分的空间中，两者才有分离的机会。

## 115.3 商空间与补空间

设 $Q:X\to Y$ 为有界满射。若 $X$ 是 Grothendieck 空间，则 $Y$ 也是。给定 $Y^*$ 中的弱星零列 $(\psi_n)$，$Q^*\psi_n$ 在 $X^*$ 中弱星零，故弱零。另一方面由开映射定理存在常数 $c>0$ 使 $\|Q^*\psi\|\ge c\|\psi\|$，故 $Q^*:Y^*\to Q^*(Y^*)$ 是到闭子空间的同构。任意 $y^{**}\in Y^{**}$，可以先定义在这个子空间上的连续线性泛函

$$
Q^*\psi\longmapsto y^{**}(\psi),
$$

再用 Hahn–Banach 延拓至 $X^*$ 的全空间，即得到 $x^{**}\in X^{**}$ 使 $y^{**}(\psi_n)=x^{**}(Q^*\psi_n)\to0$。这证明商空间的性质。特别地，Grothendieck 空间的任意可分 Banach 商都反身；任意有界投影的像也是其有界满射像，故互补子空间继承该性质。

一般闭子空间未必继承。比如 $c_0$ 不是 Grothendieck：其对偶中的标准基 $e_n\in\ell^1$ 弱星零，但用 $\ell^\infty=(\ell^1)^*$ 中的常一序列测试，读数恒为一。下一章将证明母空间 $\ell^\infty$ 确为 Grothendieck，从而 $c_0$ 是一个反例。这也再次说明 $c_0$ 不可能在 $\ell^\infty$ 中互补，与上一章 Phillips 引理的推论一致。

## 115.4 与有限制集的联系

第113章称有界集 $A\subset X$ 为有限制集（limited set），若每个弱星零列 $\varphi_n$ 都满足 $\sup_{x\in A}|\varphi_n(x)|\to0$；若仅要求对弱零列成立，则称为 DP 集合。在 Grothendieck 空间中两类集合恰好相同，因为序列条件等价。若这样的空间同时有 Dunford–Pettis 性质和 Gelfand–Phillips 性质，则每个相对弱紧集也是 DP 集、继而为有限制集、最后为相对范数紧集。特别对任何弱零序列，其取值集合连同零相对弱紧，故序列的范数必须趋零（否则可取范数远离零的子列，然后从相对紧性取范数收敛子列，矛盾）。因此它具有 Schur 性质。这是一个条件性推论，不将任一性质无条件归于所有 Grothendieck 空间。

## 115.5 习题

<div data-mb-exercise="ch115-ex01">

证明任意弱星零列 $(\varphi_n)\subset X^*$ 所定义的 $T:X\to c_0$ 的算子范数等于 $\sup_n\|\varphi_n\|$，并核对 $T^{**}$ 的逐坐标公式。

</div>

<div data-mb-exercise="ch115-ex02">

证明 $\ell^1$ 不是 Grothendieck 空间：可直接在 $\ell^\infty$ 中构造弱星零而非弱零的尾部指示序列，不使用可分反身刻画。

</div>

<div data-mb-exercise="ch115-ex03">

设 $Q:X\to Y$ 有界满射。用开映射定理证明 $Q^*$ 有统一下界，并说明 $Q^*$ 的像为闭子空间。

</div>

<div data-mb-exercise="ch115-ex04">

若 $X$ 是 Grothendieck 空间，证明任意 $T:X\to\ell^1$ 都紧，而不只是弱紧。

</div>

<div data-mb-exercise="ch115-ex05">

设 Grothendieck 空间 $X$ 具有 Gelfand–Phillips 性质。证明任意 $X$ 中的 DP 集相对范数紧；若进一步有 Dunford–Pettis 性质，证明所有弱 Cauchy 序列均范数收敛。

</div>

[本章习题解答](SOLUTIONS.md#第一百一十五章)
