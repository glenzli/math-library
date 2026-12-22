# 第七章　平滑矩阵和不重算的留一预测

曲线离训练点很近，不等于它也能预测一个没参与拟合的点。把某个读数先遮住、用其余读数拟合、再预测遮住的位置，才得到这一点的留一误差。对每个点都做一遍，似乎要解很多套新的线性方程。三次平滑样条有一个更直接的问题可以先问：如果只把第 $i$ 个读数增加一点，拟合曲线在这个点会跟着增加多少？

## 7.1 哪些方向会缩小，哪两个方向不变

**定义 7.1（平滑矩阵与点杠杆）。** 在[第六章](06_cubic_smoothing_spline_variational.md)的模型中，固定 $n\ge2$、节点、全部严格正的权重和 $\lambda>0$。令
$$
S_\lambda=(W+\lambda K)^{-1}W,\qquad
\widehat z=S_\lambda y,\qquad
\ell_i=(S_\lambda)_{ii}.
$$
称 $S_\lambda$ 为平滑矩阵，称 $\ell_i$ 为第 $i$ 个点的杠杆值：当只把 $y_i$ 增加一个单位时，$\widehat z_i$ 恰增加 $\ell_i$。记 $\|v\|_W=(v^{\mathsf T}Wv)^{1/2}$，并把
$$
\mathrm{df}(\lambda)=\operatorname{tr}S_\lambda
$$
称为有效自由度。它是各数据点自我影响的总和，不要求为整数。

**定理 7.2（平滑谱与两个极限）。** 定义
$$
L=W^{-1/2}KW^{-1/2},\qquad
A_\lambda=W^{1/2}S_\lambda W^{-1/2}.
$$
则 $A_\lambda=(I+\lambda L)^{-1}$。取 $L$ 的一组标准正交特征向量，记对应特征值为 $\kappa_1,\ldots,\kappa_n$；它们非负，恰有两个为零。沿第 $j$ 个特征向量，$A_\lambda$ 对变换后的数据 $W^{1/2}y$ 乘以 $(1+\lambda\kappa_j)^{-1}$。因此：

- 平滑不改变任何仿射节点值，且 $\|S_\lambda v\|_W\le\|v\|_W$；
- $\lambda\downarrow0$ 时 $\widehat z\to y$；$\lambda\uparrow\infty$ 时 $\widehat z$ 趋向于把 $y$ 投影到仿射节点值空间所得的加权最小二乘直线；
- $\mathrm{df}(\lambda)=\sum_j(1+\lambda\kappa_j)^{-1}$。若 $n\ge3$，它随 $\lambda$ 严格递减，从 $n$ 趋向 $2$，且对每个有限的 $\lambda>0$ 都有 $0<\ell_i<1$。若 $n=2$，则 $S_\lambda=I$、$\ell_i=1$。

**证明。** 分解 $W+\lambda K=W^{1/2}(I+\lambda L)W^{1/2}$，直接得到 $A_\lambda$ 的表达式。$L$ 由半正定矩阵 $K$ 作可逆合同变换得到，因而半正定；由第六章定理 6.2，
$$
\ker L=W^{1/2}\mathcal A,\qquad
\mathcal A=\{(c+d x_i)_{i=1}^n:c,d\in\mathbb R\},
$$
故此核恰为二维。用实对称矩阵的正交对角化，$A_\lambda$ 在每个方向的乘数就是 $(1+\lambda\kappa_j)^{-1}\in(0,1]$。零特征值对应的方向不动，乘数不超过 $1$ 则给出加权范数收缩。令 $\lambda\downarrow0$，所有乘数趋于 $1$；令 $\lambda\uparrow\infty$，只有零特征值方向保留，故 $A_\lambda$ 趋向到 $W^{1/2}\mathcal A$ 的欧氏正交投影。撤销 $W^{1/2}$ 后，哪条直线最近正是由距离 $\|y-z\|_W$ 决定的。

相似变换保持迹，故有效自由度是这些乘数之和。$n\ge3$ 时至少一个 $\kappa_j>0$，这给出严格递减。因为相似矩阵 $W^{1/2}$ 是对角的，$A_\lambda$ 的对角元与 $S_\lambda$ 相同。任一单位坐标向量 $e_i$ 有 $e_i^{\mathsf T}A_\lambda e_i>0$；要等于 $1$，它必须完全落在 $\ker L$ 中。若有 $e_i\in W^{1/2}\mathcal A$，则一条仿射函数在所有其他至少两个不同的节点同时为零，却在 $x_i$ 非零，不可能。故 $\ell_i<1$。$n=2$ 时每个节点向量都来自一条直线，$K=0$，所以平滑矩阵为恒等矩阵。

这里的两个不衰减方向不是由节点个数估出来的，而是由惩罚 $\int|f''|^2$ 的零空间决定的。把参数推得再大，样条也不会把一条已有的直线压成常数。

## 7.2 留出一点，不必重新拟合一次

**定理 7.3（留一误差恒等式）。** 采用定义 7.1，并设 $n\ge3$。记 $s^{(-i)}$ 为第六章的平滑问题把第 $i$ 个权重置零后的唯一最小者。计算时保持原来的区间、其他节点和权重、以及 $\lambda$ 不变。则观测处的留一误差为
$$
y_i-s^{(-i)}(x_i)=\frac{y_i-\widehat z_i}{1-\ell_i}.
$$

**证明。** 仍在完整节点集合上写 $s^{(-i)}$ 的节点值 $\widehat z^{(-i)}$。由于至少两个权重仍正，第六章定理 6.2 保证这个问题有唯一解，包括被隐藏的节点处的值。写 $M=W+\lambda K$。完整系统和去掉第 $i$ 个读数后的系统分别是
$$
M\widehat z=Wy,\qquad
(M-w_i e_i e_i^{\mathsf T})\widehat z^{(-i)}
=Wy-w_i y_i e_i .
$$
将第二式重排后从第一式减去，得到
$$
M(\widehat z-\widehat z^{(-i)})
=w_i e_i(y_i-\widehat z^{(-i)}_i).
$$
左乘 $e_i^{\mathsf T}M^{-1}$。由于 $M^{-1}W=S_\lambda$，有 $w_i e_i^{\mathsf T}M^{-1}e_i=\ell_i$，所以
$$
\widehat z_i-\widehat z^{(-i)}_i=\ell_i(y_i-\widehat z^{(-i)}_i).
$$
整理后用 $1-\ell_i>0$ 即得到所述公式。

若某点的杠杆值接近 $1$，它的训练残差可能很小，实际留一误差却会明显大一些。分母的修正正是在扣除这个点让预测向自身挪动的那一份。若每次去掉一点都重新选择 $\lambda$，就不再是本定理比较的两个线性系统；上式只能用于逐个固定参数的评分。

## 7.3 用每点自己的杠杆，还是用平均杠杆

**定义 7.4（留一评分与广义交叉验证评分）。** 在定理 7.3 的条件下，以原权重衡量每个留出点的预测误差，定义
$$
\mathrm{CV}(\lambda)=\frac1n\sum_{i=1}^n w_i\left(\frac{y_i-\widehat z_i}{1-\ell_i}\right)^2.
$$
有时希望只用残差向量和迹，就以平均杠杆 $\bar\ell=\mathrm{df}(\lambda)/n$ 代替每个 $\ell_i$，得到广义交叉验证评分
$$
\mathrm{GCV}(\lambda)=\frac{\|y-\widehat z\|_W^2/n}{(1-\bar\ell)^2}.
$$
若杠杆完全相同，这两个评分相同；否则不能把后一个当作前一个的恒等式。两者都是针对同一套数据的参数评分，不保证在任一数据模型下都给出同一个最优参数。

**例题 7.5（三点模型里，两个评分差多少）。** 回到第六章例题 6.6，记 $q=(1+9\lambda)^{-1}\in(0,1)$、$d=(1,-2,1)^{\mathsf T}$。因为 $K=\tfrac32dd^{\mathsf T}$，所以
$$
S_\lambda=I-(1-q)\frac{dd^{\mathsf T}}6,\qquad
y-\widehat z=-\frac{1-q}{3}d .
$$
杠杆的补数是 $(1-q)(1,4,1)/6$。由留一公式，三个留一残差是 $-2,1,-2$，因此 $\mathrm{CV}(\lambda)=3$。直接删点也得到相同结论：剩下两个点以后，唯一最优者总是穿过它们的直线。

另一方面，残差平均平方为 $2(1-q)^2/9$，且 $\mathrm{df}(\lambda)=2+q$，故
$$
\mathrm{GCV}(\lambda)=\frac{2(1-q)^2/9}{(1-(2+q)/3)^2}=2.
$$
两者对所有正 $\lambda$ 都是常数，却不相等。端点的高杠杆贡献了更大的留一修正；用一个平均值会掩盖这一差别。

## 习题

[查看本章题解](SOLUTIONS.md#第七章)

<div data-mb-exercise="ch07-ex01">

**练习 7.1（指定有效自由度）。** 对节点 $0,1,2$、单位权重，求使 $\mathrm{df}(\lambda)=5/2$ 的 $\lambda$。在这个参数下，求各点杠杆值及平滑矩阵的三个特征值。

</div>

<div data-mb-exercise="ch07-ex02">

**练习 7.2（不等权的留一仍可以直接核对）。** 取节点 $(0,1,3)$、权重 $(1,2,1)$ 和读数 $(1,-1,0)$，沿用练习 6.1。直接删去每个读数后，用剩余两点求预测，计算 $\mathrm{CV}(\lambda)$。再在 $\lambda=1$ 时用定理 7.3 核对三个留一残差。

</div>

<div data-mb-exercise="ch07-ex03">

**练习 7.3（到底趋向哪条直线）。** 取节点 $(0,1,2)$、权重 $(1,2,1)$、读数 $(0,2,1)$。求 $\lambda\to\infty$ 时的拟合节点值。先写出加权最小二乘直线的两个正规条件，并用残差对常数及坐标的加权正交性核对结果。

</div>

<div data-mb-exercise="ch07-ex04">

**练习 7.4（训练误差为何偏乐观）。** 固定节点、权重和 $\lambda>0$，设 $y=\mu+\varepsilon$，其中 $\mu$ 确定、$\mathbb E\varepsilon=0$、$\operatorname{Cov}(\varepsilon)=\sigma^2W^{-1}$。另有相同节点上的独立新读数 $y'=\mu+\varepsilon'$，噪声有同样的均值与协方差。以原拟合 $\widehat z=S_\lambda y$ 预测新读数，证明
$$
\mathbb E\|y'-\widehat z\|_W^2-\mathbb E\|y-\widehat z\|_W^2
=2\sigma^2\mathrm{df}(\lambda).
$$
不要求误差服从正态。提示：用 $W^{1/2}$ 变换数据。

</div>

<div data-mb-exercise="ch07-ex05">

**练习 7.5（四个等距点有两种弯曲代价）。** 对节点 $0,1,2,3$ 与单位权重，使用第六章的 $D,R$ 计算 $K$ 的两个非零特征值。提示：对 $R^{-1/2}D$，$D^{\mathsf T}R^{-1}D$ 和 $R^{-1/2}DD^{\mathsf T}R^{-1/2}$ 有相同的非零特征值；两个 $2\times2$ 矩阵 $DD^{\mathsf T},R$ 可在 $(1,1)^{\mathsf T},(1,-1)^{\mathsf T}$ 上同时对角化。求 $\mathrm{df}(\lambda)=3$ 的正参数 $\lambda$。

</div>
