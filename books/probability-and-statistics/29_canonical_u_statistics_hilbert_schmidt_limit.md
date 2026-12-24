# 第二十九章　有限秩以外，退化 U 统计量怎样得到谱极限

上一章已经看见：当每个单独观测的一阶影响都消失时，成对平均的极限可以是中心化的正态平方，而不是正态本身。但一个真实核未必恰好由几个有限的乘积组成。若有无限多个方向，逐方向取极限不能自动给出整个和的极限。本章用配对项的精确二阶矩控制那些被截掉的方向。这样需要的是各方向的平方能量可加，不是要求它们的权重绝对可加。

## 29.1　平方可积的核怎样变成一列谱权重

设 $X_1,\ldots,X_n$ 独立同分布于 $P$，观测空间为标准 Borel 空间。令 $h\in L^2(P\otimes P)$ 为实、对称核，满足
$$
\int h(x,y)\,P(dy)=0 \quad\text{对 }P\text{ 几乎所有 }x.
\tag{29.1}
$$
这样的核称为二阶典范核。它不只是总体均值为零：在固定其中任一观测后，另一个观测的平均贡献也为零。记 $U_n(h)=\binom n2^{-1}\sum_{i<j}h(X_i,X_j)$。由 [第二十八章](28_hoeffding_decomposition_and_degenerate_u_statistics.md)的正交性，或直接对不同两对中的独有指标积分，得到
$$
\mathbb E|nU_n(h)|^2=\frac{2n}{n-1}\|h\|_{L^2(P\otimes P)}^2,\qquad n\ge2.
\tag{29.2}
$$

**引理 29.1（核的谱分解）。** 存在实数 $\lambda_\ell\ne0$（按重数列出，列表可有限、可空）与 $L^2(P)$ 中的中心化标准正交系 $g_\ell$，使得
$$
h=\sum_\ell\lambda_\ell\, g_\ell\otimes g_\ell\quad\text{在 }L^2(P\otimes P)\text{ 中},\qquad
\sum_\ell\lambda_\ell^2=\|h\|_{L^2(P\otimes P)}^2.
\tag{29.3}
$$

**证明。** 核定义算子 $(A_h f)(x)=\int h(x,y)f(y)\,P(dy)$。Cauchy–Schwarz 给 $\|A_h f\|_2\le\|h\|_2\|f\|_2$，对称性和 Fubini 给自伴。矩形指示函数的线性组合在乘积空间的 $L^2$ 中稠密，每个这种组合给有限秩算子，因此 $A_h$ 是有限秩算子的算子范数极限，故紧。由紧自伴谱定理，非零本征空间有标准正交基，并可与零空间的标准正交基补成全空间的基。$A_h1=0$，故非零特征方向均与常数正交。用这个基 $(e_i)$ 的张量基展开 $h$，系数为 $\langle e_i,A_h e_j\rangle$，只有对应非零特征值的对角系数保留。张量基完备是因为基展开可逼近所有单纯张量，再利用矩形函数稠密；Parseval 给出等式 (29.3)。这里没有使用任何点态收敛，尤其没有把核展开代到 $x=y$ 的对角线上。

## 29.2　截断前后的统计量在同一个尺度上接近

**定理 29.2（一般二阶典范极限）。** 若 $Z_\ell$ 独立同分布为标准正态，则
$$
nU_n(h)\ \Rightarrow\ L=\sum_\ell \lambda_\ell(Z_\ell^2-1),
\qquad \mathbb E L=0,\quad \operatorname{Var}(L)=2\sum_\ell\lambda_\ell^2.
\tag{29.4}
$$
右侧级数在均方意义下存在。

**证明。** 对前 $J$ 项的核 $h_J$，预先选定 $g_\ell$ 的有限值代表，有限秩恒等式写成
$$
nU_n(h_J)=\frac n{n-1}\sum_{\ell=1}^J\lambda_\ell
\left[
\left(\frac1{\sqrt n}\sum_{i=1}^n g_\ell(X_i)\right)^2
-\frac1n\sum_{i=1}^n g_\ell(X_i)^2
\right].
$$
中心化向量的协方差为单位阵，普通多元中心极限定理和平方项的弱大数律给此量依分布收敛至 $L_J=\sum_{\ell\le J}\lambda_\ell(Z_\ell^2-1)$。这些极限可选用同一列独立高斯，因而相互正交的增量有平方和 $\mathbb E|L_{J'}-L_J|^2=2\sum_{J<\ell\le J'}\lambda_\ell^2$；均方完备性给 $L$ 和所述方差。

另一方面 $h-h_J$ 仍为典范核。对任意 Lipschitz 常数至多一且有界的测试函数 $f$，由 (29.2) 得
$$
|\mathbb Ef(nU_n(h))-\mathbb Ef(nU_n(h_J))|
\le \big(\mathbb E|nU_n(h-h_J)|^2\big)^{1/2}
\le 2\left(\sum_{\ell>J}\lambda_\ell^2\right)^{1/2}.
$$
极限端的截断误差也至多是 $\sqrt2(\sum_{\ell>J}\lambda_\ell^2)^{1/2}$。固定 $J$ 先让 $n\to\infty$，再让 $J\to\infty$，即给出对每个此类测试函数的期望收敛，等价于依分布收敛。

这里的核心是同一个尾平方和同时控制有限样本和极限。即使 $\sum_\ell|\lambda_\ell|=\infty$，中心化后的随机级数仍可使用；不能先分别写下两个发散的和再相减。非原子模型中，改变核在几何对角线上的值也不会改变任意固定样本量的 $U_n(h)$，因为不同下标的观测几乎必然不同。若转而计算包含自配对的经验平均，则这些值会在 $n$ 倍尺度上留下痕迹。[下一章](30_gaussian_multiplier_calibration_of_canonical_u_statistics.md)用零对角的随机二次型直接校准这份谱极限。

## 习题

<div data-mb-exercise="ch29-ex01">

$P$ 在三个点上等概率，$h(x,y)=3\mathbf1\{x=y\}-1$。求非零特征值、$nU_n(h)$ 的极限和有限样本方差。

</div>

<div data-mb-exercise="ch29-ex02">

$P$ 为 $[0,1]$ 上的均匀律，$g_\ell(x)=\sqrt2\cos(2\pi\ell x)$、$\lambda_\ell=1/\ell$。说明谱级数定义了一个典范核，并对 $J$ 项截断的有限样本均方误差和极限均方误差分别给出上界。

</div>

<div data-mb-exercise="ch29-ex03">

若只有两个非零特征值 $2,-1$，求极限方差，并说明极限是否有有限左端点或右端点。

</div>

<div data-mb-exercise="ch29-ex04">

设 $P$ 无原子，令 $\widetilde h(x,y)=h(x,y)+c\mathbf1\{x=y\}$。比较两个 U 统计量与包含自配对的 $V_n(k)=n^{-2}\sum_{i,j}k(X_i,X_j)$ 在 $n$ 倍尺度的差别。若 $P$ 改为两个点各占一半，U 统计量仍必然不变吗？

</div>

<div data-mb-exercise="ch29-ex05">

设 $q$ 在 $P$ 下均值为零、方差为一，$h(x,y)=q(x)+q(y)+a q(x)q(y)$。分别求 $\sqrt nU_n(h)$ 与 $n[U_n(h)-2n^{-1}\sum_i q(X_i)]$ 的极限，说明为什么不能直接套用典范核定理到整个 $h$。

</div>
