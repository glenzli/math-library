# 第一百一十五章 Grothendieck 空间的弱紧算子刻画与可分商

弱星收敛由对原空间各向量的逐点评价刻画，弱收敛则由对双对偶中各泛函的逐点评价刻画。虽然两种拓扑一般不同，但在某些 Banach 空间的对偶中，两类收敛序列完全一致。本章研究这一 Grothendieck 性质及其关于可分目标空间的算子刻画，并讨论自反性、可分商及互补子空间的限制。第116章将利用 Phillips 引理和正则测度的弱紧判据给出一个重要的非自反实例。

## 115.1 Grothendieck 性质的定义及 c₀ 算子刻画

Banach 空间 $X$ 称为 Grothendieck 空间，若每个 $X^*$ 中的弱星零序列同时为弱零序列：

$$
\varphi_n(x)\to0\quad\forall x\in X
\quad\Longrightarrow\quad
x^{**}(\varphi_n)\to0\quad\forall x^{**}\in X^{**}.
$$

将收敛序列减去其极限，即知此定义等价于每个弱星收敛的序列均弱收敛于同一极限。弱星收敛序列由一致有界原理必为范数有界。这里定义的是序列条件，不能据此断言对偶空间上的弱星拓扑与弱拓扑相同。

**定理。** 设 $X$ 为实或复 Banach 空间。$X$ 为 Grothendieck 空间当且仅当每个有界线性算子 $T:X\to c_0$ 都弱紧（标量域相同）。

先设 $X$ 具有该性质。记 $\varphi_n=T^*e_n$，其中 $e_n$ 是 $c_0^*=\ell^1$ 的标准基。由于 $Tx\in c_0$，有 $\varphi_n(x)=(Tx)_n\to0$，故 $(\varphi_n)$ 弱星零，由假设它也弱收敛于零。对任意 $x^{**}\in X^{**}$，

$$
(T^{**}x^{**})_n=x^{**}(T^*e_n)=x^{**}(\varphi_n)\to0.
$$

于是 $T^{**}$ 的像包含于 $c_0$ 的规范副本（其双对偶为 $\ell^\infty$），应用第46章的 Gantmacher 判据，$T$ 弱紧。

反之，给定弱星零列 $(\varphi_n)$，定义 $Tx=(\varphi_n(x))_n$。由弱星零性，$Tx\in c_0$；由一致有界原理，$T$ 有界线性。由假设，算子弱紧，故 $T^{**}x^{**}\in c_0$。同一坐标等式给出 $x^{**}(\varphi_n)\to0$，故该序列弱收敛于零。

## 115.2 到可分空间的弱紧算子

设 $X,Y$ 为同一标量域上的 Banach 空间，$X$ 具有 Grothendieck 性质且 $Y$ 可分。则任意有界线性算子 $T:X\to Y$ 弱紧。证明。由113.3节，$B_{Y^*}$ 弱星序列紧。任取 $T^*(B_{Y^*})$ 中的序列，逐项选取原像 $\psi_n\in B_{Y^*}$，抽取弱星收敛子列 $\psi_{n_j}\overset{*}{\rightharpoonup}\psi\in B_{Y^*}$。伴随算子弱星连续，因为 $(T^*\psi)(x)=\psi(Tx)$，故 $T^*\psi_{n_j}\overset{*}{\rightharpoonup}T^*\psi$。由 Grothendieck 性质，此子列弱收敛，且其极限仍在像集内。因此 $T^*(B_{Y^*})$ 弱序列紧，由 Eberlein–Šmulian 定理知其弱紧。故 $T^*$ 弱紧，再由第46章的伴随不变性得 $T$ 弱紧。

反身空间满足 Grothendieck 性质，因为此时 $X^*$ 上的全部弱测试 $X^{**}$ 都是由原空间 $X$ 的规范嵌入给出的弱星测试。若 $X$ 本身可分且 Grothendieck，令 $T=I_X$ 代入上述结论，则单位球相对弱紧且弱闭，故弱紧，$X$ 反身。从而在可分 Banach 空间类中，Grothendieck 性质与反身性等价；只有在可能不可分的空间中，两者才有分离的机会。

## 115.3 商空间与补空间

设 $Q:X\to Y$ 为有界线性满射。若 $X$ 是 Grothendieck 空间，则 $Y$ 也是。给定 $Y^*$ 中的弱星零列 $(\psi_n)$，$Q^*\psi_n$ 在 $X^*$ 中弱星零，故弱零。另一方面由开映射定理存在常数 $c>0$ 使 $\|Q^*\psi\|\ge c\|\psi\|$，故 $Q^*:Y^*\to Q^*(Y^*)$ 是到闭子空间的同构。任意 $y^{**}\in Y^{**}$，可以先定义在这个子空间上的连续线性泛函

$$
Q^*\psi\longmapsto y^{**}(\psi),
$$

再由 Hahn–Banach 定理延拓至整个 $X^*$，得 $x^{**}\in X^{**}$ 使 $y^{**}(\psi_n)=x^{**}(Q^*\psi_n)\to0$。因此商空间也为 Grothendieck 空间。特别地，Grothendieck 空间的任意可分 Banach 商都反身；有界投影到其像的映射同样是有界线性满射，故互补子空间继承该性质。

Grothendieck 性质未必由一般闭子空间继承。例如 $c_0$ 不是 Grothendieck：其对偶中的标准基 $e_n\in\ell^1$ 弱星零，但以 $\ell^\infty=(\ell^1)^*$ 中的常一序列评价，其值恒为一。下一章将证明空间 $\ell^\infty$ 为 Grothendieck，从而 $c_0$ 是一个反例。由此亦知 $c_0$ 不可能在 $\ell^\infty$ 中互补，与上一章 Phillips 引理的推论一致。

## 115.4 Grothendieck 性质、有限制集合与 Schur 性质

第113章称有界集 $A\subset X$ 为有限制集（limited set），若每个弱星零列 $\varphi_n$ 都满足 $\sup_{x\in A}|\varphi_n(x)|\to0$；若仅要求对弱零列成立，则称为 DP 集合。在 Grothendieck 空间中两类集合一致，因为两类零序列一致。若这样的空间同时有 Dunford–Pettis 性质和 Gelfand–Phillips 性质，则每个相对弱紧集均为 DP 集，从而是有限制集合，并且相对范数紧。特别地，若序列 $x_n\rightharpoonup0$，则 $\{x_n:n\ge1\}\cup\{0\}$ 弱紧，故相对范数紧。若 $\|x_n\|$ 不趋零，可选范数具有正下界的子列，再抽取范数收敛子列。其弱极限为零，故其范数极限必为零，矛盾。从而 $X$ 具有 Schur 性质。

## 115.5 习题

<div data-mb-exercise="ch115-ex01">

证明任意弱星零列 $(\varphi_n)\subset X^*$ 所定义的 $T:X\to c_0$ 的算子范数等于 $\sup_n\|\varphi_n\|$，并证明 $T^{**}$ 的逐坐标公式。

</div>

<div data-mb-exercise="ch115-ex02">

证明 $\ell^1$ 不是 Grothendieck 空间：要求直接在 $\ell^\infty$ 中构造弱星零而非弱零的尾部指示序列，不使用可分空间的自反性刻画。

</div>

<div data-mb-exercise="ch115-ex03">

设 $Q:X\to Y$ 有界线性满射。用开映射定理证明 $Q^*$ 有统一下界，并说明 $Q^*$ 的像为闭子空间。

</div>

<div data-mb-exercise="ch115-ex04">

若 $X$ 是 Grothendieck 空间，证明任意有界线性算子 $T:X\to\ell^1$ 均为紧算子。

</div>

<div data-mb-exercise="ch115-ex05">

设 Grothendieck 空间 $X$ 具有 Gelfand–Phillips 性质。证明 $X$ 中任意 DP 集相对范数紧；若进一步有 Dunford–Pettis 性质，证明任意弱 Cauchy 序列均在范数下收敛。

</div>

[本章习题解答](SOLUTIONS.md#第一百一十五章)
