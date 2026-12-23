# 第十五章　探几次矩阵方向，能知道它装了多少能量吗

一张由仿真给出的矩阵可能大到不值得逐项读取，只能给它一支向量，让它返回乘后的向量。如果目标是看矩阵在不同方向上的总能量，或者估计它的迹，可以用许多含正负号的探针，每次便宜地量一个二次型。这里有两个容易混淆的问题：矩阵能量分散在多少个方向，决定一次探测的集中程度；迹作为许多项的代数和，若正负几乎抵消，再小的绝对噪声也可能变成巨大的相对误差。这一章把两套尺度与实际估计量对上。

## 15.1　同样的总能量，可能分散，也可能聚在一处

设 $B$ 是非零确定实矩阵，$X$ 的分量独立、中心化、方差为一、共同次高斯尺度为 $K$。令 $A=B^\mathsf TB$，则 $\|BX\|_2^2=X^\mathsf TAX$，其期望为 $\operatorname{tr}(A)=\|B\|_F^2$。若 $B$ 的正奇异值为 $\sigma_\ell$，用归一化权重
$$
w_\ell=\frac{\sigma_\ell^2}{\sum_j\sigma_j^2}
$$
记录每个方向的能量份额。定义
$$
r_{\rm st}=\frac1{\max_\ell w_\ell}=\frac{\|B\|_F^2}{\|B\|_{\rm op}^2},
\qquad
r_2=\frac1{\sum_\ell w_\ell^2}
=\frac{\|B\|_F^4}{\|B^\mathsf T B\|_F^2}.
$$
$r_{\rm st}$ 是稳定秩，$r_2$ 用全部方向的平方份额衡量扩散。由 $\sum w_\ell=1$，有 $\sum w_\ell^2\le\max_\ell w_\ell$；由 Cauchy–Schwarz，$\sum w_\ell^2\ge1/\operatorname{rank}B$。故
$$
1\le r_{\rm st}\le r_2\le\operatorname{rank}B.
$$
拥有一百个非零奇异值，并不代表前两个有效秩都接近一百；若能量几乎集中在一个方向，两个数都会接近一。

**命题 15.1（一次能量读数的相对集中）。** 在上述假设下，对 $\varepsilon>0$，
$$
P\bigl(|\|BX\|_2^2-\|B\|_F^2|\ge\varepsilon\|B\|_F^2\bigr)
\le2\exp\!\left[-\min\left\{
\frac{\varepsilon^2 r_2}{640K^4},\frac{\varepsilon r_{\rm st}}{32K^2}
\right\}\right].
\tag{15.1}
$$

**证明。** 对 $A=B^\mathsf TB$ 用[第十四章](14_hanson_wright_for_independent_coordinates.md)的 (14.2)，取 $t=\varepsilon\|B\|_F^2$。利用 $\|A\|_{\rm op}=\|B\|_{\rm op}^2$，两个指数项分别与 $r_2$、$r_{\rm st}$ 对应，即得。若是秩为 $r$ 的正交投影，非零奇异值均相同，两种有效秩都等于 $r$；若矩阵只有一个很强的方向，名义秩大也不能把单次读数的波动压小。

## 15.2　用公平符号读一次迹

现在令 $A$ 为任意确定实对称矩阵。探针 $\xi$ 的分量独立，取 $+1,-1$ 各半。一次读数 $Z=\xi^\mathsf TA\xi$ 可以先算 $A\xi$，再和 $\xi$ 取内积；不必显式获得整个矩阵，更不必逐列相乘。

**命题 15.2（迹读数的精确均值和方差）。**
$$
\mathbb EZ=\operatorname{tr}(A),\qquad
\operatorname{Var}(Z)=4\sum_{i<j}a_{ij}^2
=2\sum_{i\ne j}a_{ij}^2.
\tag{15.2}
$$
对 $m$ 支独立探针取平均 $\widehat\tau_m=m^{-1}\sum_{\ell=1}^m\xi_\ell^\mathsf TA\xi_\ell$，方差是 (15.2) 的 $1/m$。

**证明。** 因 $\xi_i^2=1$，对角线对每个样本的贡献都是 $\operatorname{tr}(A)$；交叉部分为 $2\sum_{i<j}a_{ij}\xi_i\xi_j$，期望为零。两个不同无序对相乘，必有至少一个独立对称符号只出现一次，故协方差为零；每个符号对自身方差为一。把平方系数相加得 (15.2)，再用重复探针之间的独立性即可。

公平符号并不是唯一无偏探针，但对角线在这里完全没有抽样波动，Gaussian 探针的平方却会波动。若 $A$ 在当前坐标下是对角矩阵，一支公平符号探针就能精确读迹；把同一个矩阵转到其他坐标，迹不变，方差却可能改变。这个估计量的原始用途见 [Hutchinson（1989）](https://doi.org/10.1080/03610918908812806)。

## 15.3　绝对误差与相对误差：分母何时可靠

**定理 15.3（独立符号的迹误差界）。** 对非零对称 $A$ 和 $t>0$，
$$
P\bigl(|\widehat\tau_m-\operatorname{tr}A|\ge t\bigr)
\le 2\exp\!\left[-m\min\left\{
\frac{t^2}{640\|A\|_F^2},\frac{t}{32\|A\|_{\rm op}}
\right\}\right].
\tag{15.3}
$$
若 $A$ 半正定且非零，则对 $0<\varepsilon\le1$、$0<\delta<1$，取
$m\ge640\varepsilon^{-2}\log(2/\delta)$，即可至少以概率 $1-\delta$ 使误差不超过 $\varepsilon\operatorname{tr}(A)$。

**证明。** 将全部 $m$ 支符号拼成一个向量；所有分量仍独立，且次高斯尺度为一。取块对角矩阵 $\mathcal A=\operatorname{diag}(A/m,\ldots,A/m)$，其二次型就是 $\widehat\tau_m$。该矩阵算子范数为 $\|A\|_{\rm op}/m$，Frobenius 范数平方为 $\|A\|_F^2/m$，所以 (14.2) 给 (15.3)。若 $A$ 半正定，各特征值非负，故 $\|A\|_{\rm op}\le\operatorname{tr}(A)$、$\|A\|_F\le\operatorname{tr}(A)$。在 (15.3) 代入 $t=\varepsilon\operatorname{tr}(A)$，两项的最小值至少是 $\varepsilon^2/640$，得结论。

若已知 $A$ 的对角线大体占主导，还可直接对误差二次型应用 (15.3)，把 $A$ 换成 $A-\operatorname{diag}(a_{11},\ldots,a_{nn})$；因为公平符号的对角部分已被精确消掉。若换出的矩阵为零，则误差恒零。无论用哪一组范数，对于不定矩阵都不能靠 (15.3) 给只依赖 $\varepsilon,\delta$ 而与 $\operatorname{tr}(A)$ 的抵消程度无关的相对保证：迹可很小甚至为零，非对角波动仍保留。此时应报告绝对误差或另选有意义的尺度。

## 习题

[查看本章题解](SOLUTIONS.md#第十五章)

<div data-mb-exercise="ch15-ex01">

**练习 15.1。** 比较两个矩阵 $B$ 的正奇异值列表 $(1,1,1,1)$ 和 $(2,1,1)$。分别求其稳定秩与平方份额有效秩。后者的总能量更大，是否意味着一次探针的相对能量误差更容易集中？

</div>

<div data-mb-exercise="ch15-ex02">

**练习 15.2。** 对非零对角对称矩阵 $A$，比较一支公平符号的迹读数和一支标准高斯的迹读数。写出二者的均值与方差；矩阵的迹为零时，这个比较仍然成立吗？

</div>

<div data-mb-exercise="ch15-ex03">

**练习 15.3。** 设 $A=\left(\begin{smallmatrix}5&1\\1&3\end{smallmatrix}\right)$。列出一次公平符号迹估计的全部可能取值及概率；若平均 $16$ 次，求方差与标准差。

</div>

<div data-mb-exercise="ch15-ex04">

**练习 15.4。** 若只知道 $A$ 半正定且非零，按 (15.3) 的通用常数，要求相对误差不超过 $0.1$ 且失败概率不超过 $0.05$，给出一个充分的探针数。这个数字是否表明每个矩阵至少需要这么多次？

</div>

<div data-mb-exercise="ch15-ex05">

**练习 15.5。** 取 $A=\left(\begin{smallmatrix}\eta&1\\1&\eta\end{smallmatrix}\right)$，$0<\eta<1$。求迹和 $m$ 次公平符号读数的标准差，再求标准差与迹的比。令 $\eta\downarrow0$ 时，绝对与相对两类误差为何给不同印象？

</div>
