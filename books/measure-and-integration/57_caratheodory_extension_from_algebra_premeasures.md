# 第五十七章　集合代数上的前测度与扩张唯一性

第二章已经说明：只要有外测度，就能通过可测分割找出一个真正的测度定义域。现在将问题反过来。设我们最初只会给比较简单的集合赋值，例如半开区间的有限并，或有限个坐标条件决定的事件。什么时候这些有限描述的数值能够一致扩展到可数集合运算生成的整个空间？这里需要检查的是原赋值是否会在可数细分时丢失质量，而不是只看有限相加有没有问题。

## 57.1 从简单集合的可数覆盖造外测度

设 $\mathcal A$ 是集合 $X$ 上的集合代数，即包含 $X$ 并对有限并和补封闭。给 $\mu_0:\mathcal A\to[0,\infty]$，满足 $\mu_0(\varnothing)=0$、非负，且只要 $A_j\in\mathcal A$ 两两不交、$A=\bigcup_jA_j\in\mathcal A$，就有 $\mu_0(A)=\sum_j\mu_0(A_j)$。这样的 $\mu_0$ 称为前测度。这个条件特别包含有限可加性和单调性，但它比单有有限可加性强。

对任意 $E\subset X$，定义

$$
\mu^*(E)=\inf\left\{\sum_{j\ge1}\mu_0(A_j): E\subset\bigcup_{j\ge1} A_j,\ A_j\in\mathcal A\right\}.
$$

空集由空集覆盖得零，单调性直接来自覆盖选择的包含关系。证明可数次可加性时，若所求右侧的外测度之和为无穷，结论自动；否则对每个 $E_i$ 取代价离下确界至多 $\varepsilon2^{-i}$ 的覆盖，将全部覆盖并起来，再让 $\varepsilon\downarrow0$。因此 $\mu^*$ 确是外测度。

对于 $A\in\mathcal A$，用它自身覆盖给 $\mu^*(A)\le\mu_0(A)$。对任何覆盖 $A\subset\bigcup_j B_j$，令

$$
D_j=A\cap\left(B_j\setminus\bigcup_{k<j}B_k\right).
$$

这些集合属于 $\mathcal A$，两两不交，并集恰为 $A$。前测度条件给 $\mu_0(A)=\sum_j\mu_0(D_j)\le\sum_j\mu_0(B_j)$；取下确界得反向不等式。可见整个外测度构造并未改动原来的简单集合赋值。

## 57.2 原有集合都会通过 Carathéodory 检验

给 $A\in\mathcal A$，对任意覆盖 $T\subset\bigcup_jB_j$，用 $A$ 将每个 $B_j$ 切成两片，都仍在原代数内。有限可加性和覆盖定义给

$$
\sum_j\mu_0(B_j)\ge\mu^*(T\cap A)+\mu^*(T\setminus A).
$$

对覆盖取下确界，再与外测度的次可加性合并，得到 Carathéodory 可测等式。于是 $\mathcal A$ 落在外测度的可测集族内；由 [第二章的 Carathéodory 定理](02_outer_measure_and_measurable_sets.md)，生成的 $\sigma$ 代数 $\sigma(\mathcal A)$ 也在里面，限制外测度得到一个测度 $\mu$，而且 $\mu|_{\mathcal A}=\mu_0$。存在性不需要整空间的质量有限。

若在完整的 Carathéodory 可测集族上取限制，则该测度完备，即任何零测集合的子集可测且测度为零；只在 $\sigma(\mathcal A)$ 上取限制时，完备性可能还需另行补足。

## 57.3 有限质量时，代数中的集合近似已经足够

设两个有限测度 $\mu,\nu$ 定义在 $\sigma(\mathcal A)$ 上，且在 $\mathcal A$ 上相同。令 $\rho=\mu+\nu$，它也是有限测度。证明每个 $E\in\sigma(\mathcal A)$ 都能用 $A\in\mathcal A$ 在 $\rho$ 的对称差距离下任意逼近。

记所有可以这样逼近的集合组成 $\mathcal C$。它显然包含代数，且由对称差在取补与有限并下的三角估计而对这些运算封闭。对可数并 $E=\bigcup_i E_i$，若各个 $E_i\in\mathcal C$，由于 $\rho$ 有限，$\rho(E\setminus\bigcup_{i\le m}E_i)\to0$。先选足够大的有限并，再用它的代数近似逼近 $E$，故 $\mathcal C$ 也是 $\sigma$ 代数。于是对任何 $E$、任意 $\varepsilon>0$，找到 $A\in\mathcal A$ 使 $\rho(E\triangle A)<\varepsilon$。因此

$$
|\mu(E)-\nu(E)|
\le|\mu(E)-\mu(A)|+|\nu(A)-\nu(E)|
\le \rho(E\triangle A)<\varepsilon.
$$

令 $\varepsilon\downarrow0$，得到有限测度扩张唯一。

## 57.4 $\sigma$ 有限怎样将唯一性推广到整个空间

若存在 $A_j\in\mathcal A$ 覆盖 $X$ 且 $\mu_0(A_j)<\infty$，取 $B_m=\bigcup_{j\le m}A_j$。这些代数集合递增覆盖 $X$，且前测度有限。对两个扩张 $\mu,\nu$，考虑有限测度

$$
\mu_m(E)=\mu(E\cap B_m),\qquad
\nu_m(E)=\nu(E\cap B_m).
$$

它们在 $\mathcal A$ 上一致（$A\cap B_m\in\mathcal A$），故在 $\sigma(\mathcal A)$ 上一致。让 $m\to\infty$，由从下连续性得 $\mu(E)=\nu(E)$。这证明 $\sigma$ 有限的前测度扩张唯一。

没有这个条件时，唯一性并非必然成立。取 $X=[0,1)$，$\mathcal A$ 由二分网格半开小区间的有限并组成，每个非空集合都赋值无穷，空集赋零。这是前测度，但没有有限测度的非空覆盖。一种扩张给所有非空 Borel 集无穷；另一种给所有可数 Borel 集零、不可数者无穷。两者都可数可加，在代数上相同；然而单点是由二分网格生成的 Borel 集，一种给它无穷，一种给它零。存在性与唯一性的条件不能混写。

## 57.5 习题

<div data-mb-exercise="ch57-ex01">

设 $X$ 是有限集，$\mathcal A=\mathcal P(X)$，且每点给定有限非负重量 $w_x$。令 $\mu_0(A)=\sum_{x\in A}w_x$，证明它是前测度，并核对外测度构造不改变任何集合的重量。

</div>

<div data-mb-exercise="ch57-ex02">

在有限测度 $\rho$ 的空间中，证明由代数集合按 $\rho$ 对称差距离可逼近的集合类对有限并与可数并封闭。写出有限并近似的误差分配。

</div>

<div data-mb-exercise="ch57-ex03">

在 $X=\mathbb N$ 的有限/余有限集合代数上，给有限集合赋零、余有限集合赋一。证明它有限可加，却不是前测度。用所有单点的覆盖算出 $\mu^*(X)$，说明哪一步失效。

</div>

<div data-mb-exercise="ch57-ex04">

对 57.4 的二分网格例子，详细检查“可数集为零、不可数集为无穷”的可数可加性，并说明为什么单点一定在生成的 $\sigma$ 代数中。

</div>

<div data-mb-exercise="ch57-ex05">

证明 57.1 的外测度构造得到的整个 Carathéodory 可测集族上的测度是完备的。另说明预先选定的较小 Borel 定义域为什么不必自动包含所有零测集的子集。

</div>

[本章习题解答](SOLUTIONS.md#第五十七章)
