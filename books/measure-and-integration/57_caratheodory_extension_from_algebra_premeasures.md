# 第五十七章　集合代数上的前测度与扩张唯一性

第二章从外测度建立了 Carathéodory 可测性及其相应的测度。本章从集合代数上的前测度出发，借助可数代数覆盖构造外测度，并证明其在生成的 σ 代数上扩张原前测度。可数可加性是存在性证明的关键；σ 有限性则保证扩张的唯一性。

## 57.1 前测度与外测度构造

设 $\mathcal A$ 是集合 $X$ 上的集合代数，即包含 $X$ 且对有限并和补集封闭。设 $\mu_0:\mathcal A\to[0,\infty]$，满足 $\mu_0(\varnothing)=0$、非负，且只要 $A_j\in\mathcal A$ 两两不交、$A=\bigcup_jA_j\in\mathcal A$，就有 $\mu_0(A)=\sum_j\mu_0(A_j)$。称这样的 $\mu_0$ 为前测度。该条件蕴含有限可加性和单调性，且严格强于有限可加性。

对任意 $E\subset X$，定义

$$
\mu^*(E)=\inf\left\{\sum_{j\ge1}\mu_0(A_j): E\subset\bigcup_{j\ge1} A_j,\ A_j\in\mathcal A\right\}.
$$

空集的外测度为零，单调性由可用覆盖族的包含关系直接得到。证明可数次可加性时，若右端外测度之和为无穷，则结论显然成立；否则对每个 $E_i$ 选择测度总和与下确界之差至多为 $\varepsilon2^{-i}$ 的覆盖，合并所有这些可数覆盖，再让 $\varepsilon\downarrow0$。因此 $\mu^*$ 确是外测度。

对于 $A\in\mathcal A$，以自身为覆盖可得 $\mu^*(A)\le\mu_0(A)$。对任何覆盖 $A\subset\bigcup_j B_j$，令

$$
D_j=A\cap\left(B_j\setminus\bigcup_{k<j}B_k\right).
$$

这些集合属于 $\mathcal A$，两两不交，并集恰为 $A$。由前测度的可数可加性得 $\mu_0(A)=\sum_j\mu_0(D_j)\le\sum_j\mu_0(B_j)$；对覆盖取下确界得反向不等式，故所得外测度在原代数上与前测度一致。

## 57.2 Carathéodory 可测性与扩张的存在性

固定 $A\in\mathcal A$，对任意覆盖 $T\subset\bigcup_jB_j$，使用 $A$ 将每个 $B_j$ 分成两部分，两者均属于原代数。由有限可加性及外测度的覆盖定义得

$$
\sum_j\mu_0(B_j)\ge\mu^*(T\cap A)+\mu^*(T\setminus A).
$$

对覆盖取下确界，再与外测度的次可加性合并，得到 Carathéodory 可测等式。于是 $\mathcal A$ 包含于该外测度的 Carathéodory 可测集族；由 [第二章的 Carathéodory 定理](02_outer_measure_and_measurable_sets.md)，生成的 $\sigma$ 代数 $\sigma(\mathcal A)$ 也包含于该可测集族，将外测度限制于该生成 σ 代数上，得到测度 $\mu$，而且 $\mu|_{\mathcal A}=\mu_0$。扩张的存在性不要求测度空间具有有限总质量。

若在全部 Carathéodory 可测集族上取限制，则该测度完备，即任何零测集合的子集可测且测度为零；只在 $\sigma(\mathcal A)$ 上取限制时，所得测度未必完备，可另作完备化。

## 57.3 有限前测度扩张的唯一性

设两个有限测度 $\mu,\nu$ 定义在 $\sigma(\mathcal A)$ 上，且在 $\mathcal A$ 上相同。令 $\rho=\mu+\nu$，它也是有限测度。下面证明每个 $E\in\sigma(\mathcal A)$ 均可由 $A\in\mathcal A$ 在 $\rho$ 的对称差测度下任意逼近。

将 $\sigma(\mathcal A)$ 中满足上述可逼近性的集合记为 $\mathcal C$。它包含原代数，且由对称差在取补与有限并下的三角估计而对这些运算封闭。对可数并 $E=\bigcup_i E_i$，若各个 $E_i\in\mathcal C$，由于 $\rho$ 有限，$\rho(E\setminus\bigcup_{i\le m}E_i)\to0$。先选取项数充分大的有限并，再以其代数近似集合逼近 $E$，故 $\mathcal C$ 也是 $\sigma$ 代数。于是对任何 $E$、任意 $\varepsilon>0$，可取 $A\in\mathcal A$ 使 $\rho(E\triangle A)<\varepsilon$。因此

$$
|\mu(E)-\nu(E)|
\le|\mu(E)-\mu(A)|+|\nu(A)-\nu(E)|
\le \rho(E\triangle A)<\varepsilon.
$$

令 $\varepsilon\downarrow0$，得到有限测度扩张唯一。

## 57.4 $\sigma$ 有限前测度扩张的唯一性

若存在 $A_j\in\mathcal A$ 覆盖 $X$ 且 $\mu_0(A_j)<\infty$，取 $B_m=\bigcup_{j\le m}A_j$。这些集合属于原代数、单调递增并覆盖 $X$，且前测度有限。对两个扩张 $\mu,\nu$，考虑有限测度

$$
\mu_m(E)=\mu(E\cap B_m),\qquad
\nu_m(E)=\nu(E\cap B_m).
$$

它们在 $\mathcal A$ 上一致（$A\cap B_m\in\mathcal A$），故在 $\sigma(\mathcal A)$ 上一致。令 $m\to\infty$，由从下连续性得 $\mu(E)=\nu(E)$。这证明 $\sigma$ 有限的前测度扩张唯一。

若缺少这一条件，扩张未必唯一。取 $X=[0,1)$，$\mathcal A$ 由二分网格半开小区间的有限并组成，每个非空集合都赋值无穷，空集赋零。这是前测度，但不能由非空有限测度代数集合可数覆盖。一种扩张定义所有非空 Borel 集无穷；另一种定义所有可数 Borel 集零、不可数者无穷。两者都可数可加，在代数上相同；然而单点是由二分网格生成的 Borel 集，两个扩张在单点上的测度值分别为无穷与零。故存在性与唯一性的充分条件须加以区分。

## 57.5 习题

<div data-mb-exercise="ch57-ex01">

设 $X$ 是有限集，$\mathcal A=\mathcal P(X)$，且每点给定有限非负权重 $w_x$。令 $\mu_0(A)=\sum_{x\in A}w_x$，证明它是前测度，并证明所得外测度在所有集合上保持原赋值。

</div>

<div data-mb-exercise="ch57-ex02">

在有限测度 $\rho$ 的空间中，证明由代数集合按 $\rho$ 对称差距离可逼近的集合类对有限并与可数并封闭。写出有限并近似的误差估计。

</div>

<div data-mb-exercise="ch57-ex03">

在 $X=\mathbb N$ 的有限集与余有限集构成的集合代数上，给有限集合赋零、余有限集合赋一。证明它有限可加，却不是前测度。利用全部单点集构成的覆盖，计算 $\mu^*(X)$，说明哪一步失效。

</div>

<div data-mb-exercise="ch57-ex04">

对 57.4 的二分网格例子，详细检查“可数集为零、不可数集为无穷”的可数可加性，并说明为什么单点一定在生成的 $\sigma$ 代数中。

</div>

<div data-mb-exercise="ch57-ex05">

证明 57.1 的外测度构造得到的全部 Carathéodory 可测集族上的测度是完备的。另说明预先选定的较小 Borel 定义域为什么不必自动包含所有零测集的子集。

</div>

[本章习题解答](SOLUTIONS.md#第五十七章)
