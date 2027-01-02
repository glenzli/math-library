# 第二十二章　Hilbert 值 Radon–Nikodym 导数与 L¹ 反例

向量测度经连续线性泛函作用可得到标量测度，但各标量密度未必能表示为同一 Bochner 密度的泛函值。本章利用 Hilbert 空间的正交分解及总变差估计证明 Hilbert 值 Radon–Nikodym 定理，不预设值域可分；随后构造取值于无原子区间上 $L^1$ 的绝对连续向量测度，说明有限总变差不足以保证一般 Banach 空间值密度的存在。

## 22.1 Hilbert 值 Radon–Nikodym 定理

沿用[上一章的 Bochner 积分与总变差](21_pettis_measurability_bochner_integral_and_variation.md)。设 $(\Omega,\Sigma,\mu)$ 是完备有限测度空间，$H$ 为实 Hilbert 空间，允许不可分。向量测度 $m:\Sigma\to H$ 对 $\mu$ 绝对连续，指 $\mu(E)=0$ 即 $m(E)=0$。假定还有 $|m|(\Omega)<\infty$。则 $|m|\ll\mu$：若 $\mu(E)=0$，每个分割项都在 $\mu$ 零集内，相应的向量测度值均为零。由标量的 Radon–Nikodym 定理得到 $\rho=d|m|/d\mu\in L^1(\mu)$，且 $\rho\ge0$。

**定理 22.1（Hilbert 值密度）。** 在这些条件下有唯一（几乎处处意义下）的 Bochner 可积 $h:\Omega\to H$ 满足
$$
m(E)=\int_E h\,d\mu\quad(E\in\Sigma),\qquad \|h\|=\rho\quad\text{几乎处处}.
$$

**证明。** 取 $H$ 的正交规范基 $(e_i)_{i\in I}$，不预先限制指标集 $I$ 的大小。定义 $m_i(E)=\langle m(E),e_i\rangle$。坐标泛函连续且取有限实值，所以 $m_i$ 继承了 $m$ 的可数可加性，是有限有符号测度。对每个 $\mu$ 零集 $E$，由 $m(E)=0$ 得 $m_i(E)=0$。由[第十章推论 10.12](10_radon_nikodym_and_lebesgue_decomposition.md)，$m_i$ 有可积标量密度 $h_i=\mathrm dm_i/\mathrm d\mu$。对任何有限 $J\subset I$ 与系数 $(a_i)_{i\in J}$，Cauchy–Schwarz 给
$$
\left|\int_E\sum_{i\in J} a_i h_i\,d\mu\right|
\le\left(\sum_{i\in J}|a_i|^2\right)^{1/2}|m|(E)
=\left(\sum_{i\in J}|a_i|^2\right)^{1/2}\int_E\rho\,d\mu.
$$
若一个标量函数的每个集合积分的绝对值不超过相同集合上非负函数的积分，则该函数的绝对值几乎处处不超过该非负函数；否则可取该函数高于界或低于负界的一侧集合反证。因此，先对固定 $J$ 的有理系数同时去掉一个零测集，再由系数的连续性推广到实系数，可得
$$
\Big(\sum_{i\in J}|h_i|^2\Big)^{1/2}\le\rho\quad\text{几乎处处}.
$$
这里的零测集可以依赖有限集 $J$，不能直接取不可数个零测集的并。

先验证非零坐标只有可数个。对有限 $J$，把各坐标绝对值之和用平方和控制并积分，得
$$
\sum_{i\in J}\|h_i\|_{L^1(\mu)}\le\sqrt{|J|}\,\|\rho\|_{L^1(\mu)}.
$$
对于每个 $\eta>0$，满足 $\|h_i\|_1\ge\eta$ 的指标只能有限：若其数量任意大，从中取 $|J|$ 个即有 $|J|\eta\le\sqrt{|J|}\|\rho\|_1$。令 $\eta=1/n$ 取可数个有限集之并，得到所有真正非零的坐标组成可数集 $I_0$。有限或空的情形同样允许。对 $i\notin I_0$，$m_i$ 对所有集合均为零；所以每个 $m(E)$ 都已落在 $(e_i)_{i\in I_0}$ 的闭线性张成中。这里没有对不可数个零集取并，而是先识别了哪些标量测度恒为零。

将 $I_0$ 枚举。沿初始有限段使用平方和上界，可以在一个共同的满测集上令 $h=\sum_{i\in I_0} h_i e_i$ 于 $H$ 内收敛，并有 $\|h\|\le\rho$。在该共同满测集之外令 $h=0$，有限段是强可测的，取几乎处处的极限后仍强可测，且由于上界 $\rho$ 可积，$h$ Bochner 可积。用连续线性泛函换积分在每个正交坐标上验证 $m(E)=\int_E h$。上一章的变差公式随即给 $\int_E\|h\|=|m|(E)=\int_E\rho$ 对所有 $E$，所以范数密度相等。若另一个密度 $h'$ 也给出 $m$，则 $h-h'$ 对应的是零向量测度；再用变差公式得到 $\int_\Omega\|h-h'\|=0$，即唯一性。$\square$

特别地，对有限维欧氏空间，可数性那一步没有实质困难，只需对有限坐标取平方和。对于不可分 Hilbert 空间，上述论证表明向量测度的值域包含于某个可分闭线性子空间，这和「任意弱可测向量函数都本质可分值」完全不同。

## 22.2 L¹ 值示性函数测度的反例与 Radon–Nikodym 性质

**定理 22.2（一个没有 Bochner 密度的绝对连续测度）。** 在 $[0,1]$ 上令 $\lambda$ 为 Lebesgue 测度，定义 $m(E)=\mathbf1_E$，将右边视为 $X=L^1([0,1],\lambda)$ 的向量。则 $m$ 在范数中可数可加，$|m|=\lambda$，但不存在 Bochner 可积的 $f:[0,1]\to X$ 使 $m(E)=\int_E f(s)\,d\lambda(s)$ 对所有可测 $E$ 成立。

**证明。** 两两不交的 $E_j$ 的指标函数之和，在 $L^1$ 中趋向并集指标：所余尾集对应示性函数的 $L^1$ 范数就是其测度，趋于零。且任意有限分割中都有 $\sum_j\|\mathbf1_{E_j}\|_{L^1}=\sum_j\lambda(E_j)=\lambda(E)$，故总变差正是 $\lambda$。现在假设 Bochner 密度 $f$ 存在。对每个有理 $r\in[0,1]$，取有界线性泛函
$$
\ell_r(z)=\int_{[0,r]}z(t)\,d\lambda(t).
$$
将它作用到每个集合的积分等式，得到
$$
\int_E \ell_r(f(s))\,d\lambda(s)
=\lambda(E\cap[0,r])
=\int_E \mathbf1_{[0,r]}(s)\,d\lambda(s).
$$
由标量密度的唯一性，$\ell_r(f(s))=\mathbf1_{[0,r]}(s)$ 对几乎每个 $s$ 成立。因为 $r$ 仅取有理数，可以去掉一个共同的零集使所有等式同时成立。固定一个剩下的 $s\in(0,1)$。当 $r$ 从零变到一时，左侧作为 $r$ 的函数，在整个区间上是连续的，因为它是一个 $L^1$ 函数的不定积分；右侧在 $s$ 下方的有理点为零，在 $s$ 上方的有理点为一，从两侧沿有理数列趋于 $s$ 得到不同极限。这矛盾排除了 Bochner 密度。$\square$

此例中标量 Radon–Nikodym 表示仍成立。每个固定 $\ell_r$ 的标量密度都已准确算出；失败的是把这些数据拼成几乎每个 $s$ 处都取在同一个 $L^1$ 空间里的一个向量。若一个 Banach 空间对所有有限测度空间都具有定理 22.1 的密度性质，就称它具有 **Radon–Nikodym 性质**。验证这一性质时只需考虑完备有限测度空间。对一般有限测度空间，完备化中的每个集合都与某个原可测集只差零集，以原代表的 $m$ 值延拓；绝对连续性保证良定义，不交并可选成模零等同的不交原代表，故保留可数可加性及有限总变差。若延拓有 Bochner 密度，将其简单逼近中的可测集逐个换成原代表，再取几乎处处的范数极限（在不收敛集上置零），就得到原空间上的同一积分表示。由此 Hilbert 空间有此性质，而 $L^1([0,1])$ 没有；这不构成对一般 Banach 空间的分类。进一步的背景见 [Diestel 与 Uhl, *Vector Measures*](https://books.google.com/books?id=fEKZAwAAQBAJ)。

## 习题

<div data-mb-exercise="ch22-ex01">

**练习 22.1。** 在单位区间的 Lebesgue 测度空间上，定义 $m(E)\in\ell^2$ 的第 $j$ 个坐标为 $2^{-j}\int_E s\,ds$，其中 $j\ge1$。写出其 Bochner 密度、总变差密度以及 $m([0,1])$ 的范数。

</div>

<div data-mb-exercise="ch22-ex02">

**练习 22.2。** 在 $\mathbb N=\{1,2,\ldots\}$ 上取 $\mu(\{j\})=2^{-j}$，设 $m(E)$ 的第 $j$ 坐标为 $\mathbf1_E(j)/j$。证明它是绝对连续的 $\ell^2$ 值向量测度，但具有无穷总变差，且不存在 Bochner 可积密度。

</div>

<div data-mb-exercise="ch22-ex03">

**练习 22.3。** 设有限测度空间（模零集）由两两不交、正测度的原子 $A_j$ 组成。对任意 Banach 值、有限总变差且绝对连续的向量测度 $m$，直接构造 Bochner 密度，并证明在每个可测集上的积分表示成立。

</div>

<div data-mb-exercise="ch22-ex04">

**练习 22.4。** 在定理 22.2 的例子中，令 $P_N$ 把 $L^1$ 函数在 $N$ 个等长区间上换成区间平均。取 $N=2^k$，求 $P_N m$ 的 Bochner 密度 $f_N(s)$。对非分点的 $s$，求 $\|f_{2N}(s)-f_N(s)\|_{L^1}$ 并证明所得密度列不在 Bochner 范数下收敛。

</div>

<div data-mb-exercise="ch22-ex05">

**练习 22.5。** 设 $m$ 有 Banach 值 Bochner 密度 $f$，$T:X\to Y$ 为有界线性算子。证明 $T\circ m$ 的变差不超过 $\|T\|\,|m|$，并给出一个 $T$ 非零但所得不等式严格的具体例子。

</div>

[查看本章习题解答](SOLUTIONS.md#第二十二章)
