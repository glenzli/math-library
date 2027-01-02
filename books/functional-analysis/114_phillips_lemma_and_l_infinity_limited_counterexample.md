# 第一百一十四章　Phillips 引理与 ℓ∞ 中非相对紧的有限制集合

上一章证明可分空间及自反空间具有 GP 性质，本章研究一般 Banach 空间是否具有该性质。本章利用 Phillips 引理构造如下反例：在 $l^\infty$ 中，标准坐标向量构成有限制但非相对紧的集合。它还说明一个集合在母空间中有限制，并不保证在无补闭子空间中也有限制。证明仅利用有限可加集合函数及有限变差，不要求可数可加性。

## 114.1 ℓ∞ 对偶的有限可加集合函数

在自然数集合 $\mathbb N$ 上，任给 $\varphi\in(\ell^\infty)^*$，定义

$$
\mu_\varphi(A)=\varphi(\mathbf1_A),\qquad A\subset\mathbb N.
$$

因为有限个两两不交集合的指标函数之和等于并集的指标函数，$\mu_\varphi$ 为实或复值的有限可加集合函数，且 $\mu_\varphi(\varnothing)=0$。定义其在 $E\subset\mathbb N$ 上的变差（空集的变差约定为零）为

$$
|\mu_\varphi|(E)=\sup_{\{E_1,\ldots,E_m\}}\sum_{j=1}^m|\mu_\varphi(E_j)|,
$$

上确界在 $E$ 的有限分割上取。它随 $E$ 非减（把较小集合的有限分割补上差集，即为较大集合的分割），并且不超过 $\|\varphi\|$：对某有限分割，选符号或复相位 $\alpha_j$ 使 $\alpha_j\mu_\varphi(E_j)=|\mu_\varphi(E_j)|$，则 $\|\sum_j\alpha_j\mathbf1_{E_j}\|_\infty\le1$，对其作用 $\varphi$ 即给上界。$|\mu_\varphi(E)|\le|\mu_\varphi|(E)$。

若 $(E_i)_{i\ge1}$ 两两不交，则任意有限子族的变差和满足

$$
\sum_{i=1}^k|\mu_\varphi|(E_i)\le\|\varphi\|.
$$

确实，固定互不相交的有限族 $E_1,\ldots,E_k$，任给 $\eta>0$，从各 $E_i$ 选有限分割使其集合函数值的绝对值和大于 $|\mu_\varphi|(E_i)-\eta/k$。把这些分割合并，得到其并集的有限分割，其绝对值和不超过 $\|\varphi\|$，故 $\sum_{i=1}^k|\mu_\varphi|(E_i)\le\|\varphi\|+\eta$。令 $\eta\downarrow0$ 即得不等式。由于 $k$ 任意，对任何给定正阈值 $\tau$，变差不小于 $\tau$ 的不交集合个数至多 $\|\varphi\|/\tau$（向下取整）。

该论证不要求 $\mu_\varphi$ 可数可加；仅使用了有限可加性和有限变差。也不需要预先建立 $\ell^\infty$ 对偶的完整表示理论。

## 114.2 Phillips 引理：初步选取有限块

**定理 114.1（Phillips 引理）。** 设 $(\mu_n)$ 为 $\mathbb N$ 的所有子集上定义的有限可加实或复集合函数，具有统一有限总变差，并假设对每个 $A\subset\mathbb N$，$\mu_n(A)\to0$。则

$$
\sum_{j\ge1}|\mu_n(\{j\})|\longrightarrow0.
$$

左端单点集合函数值的绝对和收敛，因为对任意有限指标集 $F$，以各单点及其补集构造 $\mathbb N$ 的有限分割，得 $\sum_{j\in F}|\mu_n(\{j\})|\le|\mu_n|(\mathbb N)<\infty$，再取有限部分和的上确界。定义一般有限可加集合函数的变差时也采用114.1的有限分割公式；它由补充差集可知关于集合包含单调。对不交有限集合族，将各集合上的近似变差有限分割合并并补足余集，得其变差的和不超过全体的总变差。整个证明无需假定这些集合函数来自连续线性泛函。

**证明（有限块构造）。** 先作反证并构造有限块，第114.3节再选取适当子族完成反证。对定理的一般有限可加集合函数，互不相交有限组上的变差之和也不超过其总变差：为各组取近似实现变差的有限分割并合并即可，不依赖其来自对偶泛函。设存在 $\epsilon>0$ 和无限多个指标 $n$，使其单点集合值的绝对和超过 $\epsilon$。可递归选递增索引 $n_j$ 和互不相交的有限坐标区间 $F_j=(M_{j-1},M_j]$，其中 $M_0=0$，满足

$$
\sum_{k\in F_j}|\mu_{n_j}(\{k\})|>\epsilon/2.
$$

证明：前一终点 $M_{j-1}$ 固定时，每个单点的集合值随 $n$ 趋零，故取足够大的满足反设的指标 $n_j$，使该有限前缀的单点集合值的绝对和小于 $\epsilon/4$；对应尾部绝对和便超过 $3\epsilon/4$。取足够大的 $M_j$，使有限块中的绝对和超过 $\epsilon/2$，即完成归纳步骤。

从每个有限块 $F_j$ 中选子集 $A_j$ 使 $|\mu_{n_j}(A_j)|>\epsilon/8$。记 $z_k=\mu_{n_j}(\{k\})$（$k\in F_j$），对复标量，$|z_k|\le|\operatorname{Re}z_k|+|\operatorname{Im}z_k|$。于是四个非负数 $\sum_k(\operatorname{Re}z_k)_+$、$\sum_k(-\operatorname{Re}z_k)_+$、$\sum_k(\operatorname{Im}z_k)_+$、$\sum_k(-\operatorname{Im}z_k)_+$ 的和大于 $\epsilon/2$，其中一个大于 $\epsilon/8$。取相应方向投影为正的指标构成 $A_j$，由有限可加性，$\mu_{n_j}(A_j)=\sum_{k\in A_j}z_k$；其在对应方向的投影绝对值大于 $\epsilon/8$，故模亦大于 $\epsilon/8$。实情形只需正负两组，亦满足同一下界。

由此得到一列两两不交的有限集 $A_j$，在相应不同 $\mu_{n_j}$ 下具有统一正模下界。但不能直接将所有 $A_j$ 作无限并，未来部分的有限可加质量可能恰好抵消此前所选集合的值，因为有限可加性不蕴涵可数可加性。

## 114.3 Phillips 引理：无限子族的选择与变差控制

记 $\delta=\epsilon/8$，故 $|\mu_{n_j}(A_j)|>\delta$。下面构造严格递增指标 $j_1,j_2,\ldots$ 及递减的无限集合 $R_0\supset R_1\supset\cdots$，要求 $j_k\in R_{k-1}$，并保证 $R_k$ 中每个元素均大于 $j_k$。令 $R_0=\mathbb N$、$j_0=0$。若已选 $j_1<\cdots<j_{k-1}$ 并指定无限 $R_{k-1}$，置 $B_{k-1}=\bigcup_{i<k}A_{j_i}$（$B_0=\varnothing$）。

因为 $\mu_n(B_{k-1})\to0$，且 $n_j\to\infty$，可从无限集合 $R_{k-1}$ 中选足够大的 $j_k>j_{k-1}$，使

$$
|\mu_{n_{j_k}}(B_{k-1})|<\delta/4.
$$

从 $R_{k-1}$ 删除不大于 $j_k$ 的指标，剩余集合仍为可数无限集。将其枚举，并按 $\mathbb N$ 的一个可数无限集合分割分成可数个两两不交的无限组 $R^{(i)}$（例如将正整数按其因子2的精确幂次数分组）。令 $U_i=\bigcup_{j\in R^{(i)}}A_j$，由于 $A_j$ 两两不交，$U_i$ 两两不交。对固定 $\mu=\mu_{n_{j_k}}$，任意有限子族的变差和不超过 $|\mu|(\mathbb N)<\infty$（114.2对一般有限可加集合函数的证明）。因此变差不小于 $\delta/4$ 的 $U_i$ 只有有限个，故可选某无限组 $R_k=R^{(i)}$ 满足

$$
|\mu_{n_{j_k}}|\left(\bigcup_{j\in R_k}A_j\right)<\delta/4.
$$

由构造 $R_k\subset R_{k-1}$ 且 $R_k$ 无限，每个元素大于 $j_k$，所以归纳可无限继续。对任意 $\ell>k$，$j_\ell\in R_{\ell-1}\subset R_k$。因此 $C_k=\bigcup_{\ell>k}A_{j_\ell}$ 包含于 $\bigcup_{j\in R_k}A_j$，由变差对集合包含的单调性及上式，有 $|\mu_{n_{j_k}}(C_k)|\le|\mu_{n_{j_k}}|(C_k)<\delta/4$。该估计不涉及可数可加性。

最后取 $A=\bigcup_{k\ge1}A_{j_k}$。对每个 $k$，将其分为三个不交集合：此前选取的 $B_{k-1}$，当前选取的 $A_{j_k}$，后续集合的并集 $C_k=\bigcup_{\ell>k}A_{j_\ell}$。由有限可加性和反三角不等式，

$$
|\mu_{n_{j_k}}(A)|
\ge |\mu_{n_{j_k}}(A_{j_k})|
-|\mu_{n_{j_k}}(B_{k-1})|
-|\mu_{n_{j_k}}(C_k)|
>\delta-\delta/4-\delta/4=\delta/2.
$$

这与对每个固定集合 $A$ 均要求集合函数值趋零矛盾，Phillips 引理得证。这里每一步都只使用有限分割性质；最终集合函数值由三个不交集合的有限可加性计算，并未将它展开成无限和。

## 114.4 ℓ∞ 的有限制集合及 c₀ 的无补性

任取 $\varphi_n\rightharpoonup^*0$ 于 $(\ell^\infty)^*$。令 $\mu_n(A)=\varphi_n(\mathbf1_A)$。对于每个 $A$，$\mu_n(A)\to0$，由一致有界原理 $\sup_n\|\varphi_n\|<\infty$，故总变差一致有界。应用 Phillips 引理，因为 $e_j=\mathbf1_{\{j\}}$，

$$
\sum_j|\varphi_n(e_j)|\longrightarrow0.
$$

特别 $\sup_j|\varphi_n(e_j)|\to0$。说明标准基向量集合 $E=\{e_j:j\ge1\}$ 在 $\ell^\infty$ 中是有限制集合；而任意互异的 $e_i,e_j$ 之间范数距离一，所以 $E$ 不相对紧。因此 $\ell^\infty$ 不具有 Gelfand–Phillips 性质。

在闭子空间 $c_0\subset\ell^\infty$ 中，同一集合 $E$ 却不是有限制集合，因其对偶的标准坐标泛函 $e_n^*$ 弱星零、$\sup_j|e_n^*(e_j)|=1$。由此还可证明 $c_0$ 在 $\ell^\infty$ 中无补：若存在有界投影 $P:\ell^\infty\to c_0$，则 $P^*e_n^*$ 弱星零，且 $(P^*e_n^*)(e_n)=1$，与 $E$ 在 $\ell^\infty$ 中有限制矛盾。

上述反证说明有界投影的伴随会将子空间对偶中的弱星零序列映入母空间对偶，但 Phillips 引理排除了相应单点集合函数值恒为一的可能性。这亦说明有限制性与环境空间的关系：集合有限制性从子空间向母空间传递，但反向不一定成立。

## 114.5 习题

<div data-mb-exercise="ch114-ex01">

从 $(\ell^\infty)^*$ 的泛函定义有限可加集合函数，证明有限分割变差的上界、非减性以及不交集合上有限变差和的统一上界。

</div>

<div data-mb-exercise="ch114-ex02">

假设 Phillips 引理的结论失败，构造一列两两不交的有限集合 $A_j$ 与相应递增指标 $n_j$，使 $|\mu_{n_j}(A_j)|$ 具有一致正下界，分别验证实数和复数情形。

</div>

<div data-mb-exercise="ch114-ex03">

证明通过分割无限储备集可使固定集合函数在后续所选集合的并集上的变差任意小，并完成 Phillips 引理的递归反证。说明证明中仅需有限可加性而非可数可加性的理由。

</div>

<div data-mb-exercise="ch114-ex04">

应用 Phillips 引理，证明 $\ell^\infty$ 的标准坐标向量集合有限制而非相对紧；说明这如何否定其 GP 性质。

</div>

<div data-mb-exercise="ch114-ex05">

证明相同标准向量集合在 $c_0$ 中并不有限制，并利用母空间中的有限制性证明 $c_0$ 在 $\ell^\infty$ 中无有界投影。

</div>

[本章习题解答](SOLUTIONS.md#第一百一十四章)
