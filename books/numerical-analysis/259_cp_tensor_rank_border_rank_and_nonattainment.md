# 第二百五十九章 CP 张量秩、边界秩与最佳低秩逼近的不取到现象

Tucker 与张量列车借助矩阵展开控制近似精度。另一种多维低秩表示是直接把张量写成若干个完全可分离的秩一项之和，称为 CP 分解。它的储存形式十分紧凑，但其数学性质与矩阵秩有根本差异：对三阶及更高阶张量，秩不超过固定值的集合可能不是闭集，导致原本自然的最佳低秩逼近问题根本没有最小值。

## 259.1 CP 秩与矩阵展开秩的区别

设实 $d$ 阶张量 $\mathcal A$。一个完全可分离的张量具有形式

$$
u^{(1)}\otimes\cdots\otimes u^{(d)},
$$

其对应元素为各向量相应分量的乘积。若所有因子非零，就称其为一个秩一张量。CP 表示写为

$$
\mathcal A=\sum_{\ell=1}^r
u_\ell^{(1)}\otimes\cdots\otimes u_\ell^{(d)} .
$$

定义 CP 秩为使此表示成立的最小项数，零张量的秩定义为0。对于矩阵（$d=2$），这正是通常的矩阵秩：秩一项之和的矩阵秩至多项数，而矩阵秩分解或 SVD 又能构造恰好等于秩的项数。高阶张量可以通过完全展开标准基坐标表示为秩一项之和，所以 CP 秩总是有限的。

对任意模 $i$，一个非零可分离张量的该模展开为一个列向量与一个行向量的乘积。故 CP 秩不超过 $r$ 的张量在所有模展开上的矩阵秩均不超过 $r$。特别有

$$
\max_i\operatorname{rank}A_{(i)}
\le\operatorname{rank}_{\rm CP}(\mathcal A).
$$

对 CP 张量的前缀展开也有类似的上界（每个可分离项在任何前缀切口上均为秩一）。然而这些展开秩只给出 CP 秩的下界，不能直接用于认证相同项数的 CP 表示是否存在。

把非零因子分别归一化，可将表示写为 $\sum_\ell \lambda_\ell v_\ell^{(1)}\otimes\cdots\otimes v_\ell^{(d)}$，其中 $\|v_\ell^{(i)}\|_2=1$，权重 $\lambda_\ell$ 可带符号。这样储存量约为 $r+\sum_i n_i r$，即使各模同时很大，表示仍可保持较紧凑。但项数较少与数值稳定并不是同一个条件。

## 259.2 一个二阶尺寸的三阶张量为什么需要三项

考虑 $\mathbb R^{2\times2\times2}$ 中的张量

$$
\mathcal T=
e_2\otimes e_1\otimes e_1+
e_1\otimes e_2\otimes e_1+
e_1\otimes e_1\otimes e_2 .
$$

显然 CP 秩至多3。每个模展开有两个非零且独立的行，因此其多线性秩为 $(2,2,2)$。下面证明 CP 秩严格大于2。

沿第三模将张量分成两个 $2\times2$ 矩阵切片，分别为

$$
T_1=\begin{pmatrix}0&1\\1&0\end{pmatrix},\qquad
T_2=\begin{pmatrix}1&0\\0&0\end{pmatrix}.
$$

若存在两项 CP 表示，可以令 $U=[u_1,u_2]$、$V=[v_1,v_2]$、$w_1,w_2\in\mathbb R^2$ 是三模因子（允许权重吸收到任一模），则

$$
T_j=U D_j V^T,\qquad
D_j=\operatorname{diag}((w_1)_j,(w_2)_j),\quad j=1,2.
$$

由于 $T_1$ 可逆，$U,V,D_1$ 都必须可逆。于是

$$
T_2T_1^{-1}=U D_2D_1^{-1}U^{-1}
$$

应当可对角化。但是原始切片直接计算得到

$$
T_2T_1^{-1}=\begin{pmatrix}0&1\\0&0\end{pmatrix}.
$$

它非零且平方为零，是非平凡幂零 Jordan 块，因此不可对角化（若可对角化，其全部特征值均为0便会强制矩阵为零）。矛盾。这严格证明 $\operatorname{rank}_{\rm CP}(\mathcal T)=3$，虽然所有模展开的秩都只有2。因而矩阵展开秩不是高阶张量 CP 秩的完整判据。

## 259.3 两项张量能够逼近三项张量

对上一个例子定义 $\varepsilon\ne0$ 时的两项表示

$$
\mathcal T_\varepsilon=
\frac{(e_1+\varepsilon e_2)^{\otimes3}-e_1^{\otimes3}}{\varepsilon}.
$$

显然其 CP 秩至多2。展开三个因子的乘积得

$$
\begin{aligned}
\mathcal T_\varepsilon
&=\mathcal T+\varepsilon\mathcal B+\varepsilon^2 e_2^{\otimes3},\\
\mathcal B&=e_2\otimes e_2\otimes e_1+
e_2\otimes e_1\otimes e_2+
e_1\otimes e_2\otimes e_2 .
\end{aligned}
$$

其中 $\mathcal B$ 的三个标准基张量彼此正交，又与 $e_2^{\otimes3}$ 正交，所以

$$
\|\mathcal T_\varepsilon-\mathcal T\|_F
=\sqrt{3\varepsilon^2+\varepsilon^4}\longrightarrow0 .
$$

当 $\varepsilon\ne0$ 时，第一模展开至少有两个独立方向，故 $\mathcal T_\varepsilon$ 的 CP 秩恰为2（也可由两切片的线性无关性验证）。极限 $\mathcal T$ 却需要三个 CP 秩一项。这说明 CP 秩不超过2的集合不是闭集。定义**边界秩**为使张量落入秩不超过 $r$ 集合的闭包的最小 $r$；在该例中边界秩为2，因为刚给出的逼近使其至多为2，而第一模展开秩为2，矩阵秩不超过1的集合由所有二阶子式为零刻画且闭，排除了边界秩1。

因此最佳秩不超过2的 CP 逼近问题

$$
\inf_{\operatorname{rank}_{\rm CP}(\mathcal X)\le2}
\|\mathcal T-\mathcal X\|_F
$$

具有下确界0，却没有极小点。不是算法搜索能力不足，而是在数学上不存在误差为零的两项 CP 表示。这是与最佳矩阵低秩截断的根本不同：矩阵固定秩上界集合是闭集，并且 SVD 可获得最佳低秩近似。

## 259.4 权重发散与消去的数值风险

在上述逼近中，将因子归一化为单位向量后，两项权重分别是

$$
\lambda_1=\frac{(1+\varepsilon^2)^{3/2}}{\varepsilon},
\qquad
\lambda_2=-\frac1\varepsilon .
$$

当 $\varepsilon$ 趋于0时，两项各自的 Frobenius 范数变得任意大，而它们的和却保持有界并趋于有限张量。这里是真正的消去病态，而不是单纯把同一秩一项的因子尺度从一个模移动到另一个模。

一般地，若秩不超过 $r$ 的 CP 张量序列趋于一个 CP 秩大于 $r$ 的张量，则不可能在所有项的因子均已归一化为单位向量之后，同时使权重序列有界。证明是：若权重有界，则所有因子位于有限维单位球面、所有权重位于有界闭区间。它们的有限乘积为紧集，因此可抽出一列子序列，使所有权重和因子同时收敛。秩一外积和有限求和是连续映射，所以极限仍是至多 $r$ 项 CP 表示，与假设矛盾。

由此可以理解实际低秩拟合中一种值得检查的现象：张量重构残余持续变小，而归一化权重不断增大，甚至若干项几乎互相抵消。不能仅从有限的几次权重增长就认定发生了不可近似性，但这应成为检查分解的病态尺度、目标秩选择和正则化策略的重要信号。

## 259.5 如何让低秩拟合重新具有存在性

例如将所有因子约束为单位向量，同时给权重设置界 $|\lambda_\ell|\le M$，在固定 $r$ 时参数域是有限维紧集，重构误差作为参数的连续函数必定取得最小值。或者对归一化 CP 模型最小化

$$
\frac12\left\|\mathcal A-\sum_{\ell=1}^r
\lambda_\ell v_\ell^{(1)}\otimes\cdots\otimes v_\ell^{(d)}
\right\|_F^2+\frac{\mu}{2}\sum_{\ell=1}^r\lambda_\ell^2,\qquad \mu>0.
$$

此时任何有界目标值的次水平集都给出权重范数上界，单位因子又属于紧集。因此选取一个有限目标值的可行点，再在相应紧次水平集上最小化，即得到全局极小点的存在性。注意正则化改变了原目标：它可能允许重构误差略大，以换取受控制的权重尺度。存在极小点并不意味着当前算法能够全局找到它，因为多因子的联合目标仍可能高度非凸。

## 习题

<div data-mb-exercise="ch259-ex01">

证明任意 CP 秩不超过 $r$ 的张量，每个单模展开和每个前缀展开的秩都不超过 $r$。为什么这个结论只能提供 CP 秩的下界而非一般相等关系？

</div>

<div data-mb-exercise="ch259-ex02">

对本章的 $2\times2\times2$ 张量 $\mathcal T$，计算它的两个第三模切片、$T_2T_1^{-1}$，证明它不能由两项 CP 表示得到。

</div>

<div data-mb-exercise="ch259-ex03">

对于 $\mathcal T_\varepsilon=((e_1+\varepsilon e_2)^{\otimes3}-e_1^{\otimes3})/\varepsilon$，计算 $\varepsilon=0.1$ 时到 $\mathcal T$ 的误差范数，并求两个归一化秩一项的权重。说明误差下降与权重是否同步下降。

</div>

<div data-mb-exercise="ch259-ex04">

证明 $\mathcal T$ 的边界秩不是1。提示：考虑任一模展开及矩阵秩不超过1的集合为什么闭。

</div>

<div data-mb-exercise="ch259-ex05">

设对所有因子施加单位范数约束，权重使用正则化系数 $\mu=0.2$。某个可行表示的目标值不超过5。求该次水平集上权重向量二范数的上界，并证明在这一集合中一定存在目标最小点。

</div>

[本章习题解答](SOLUTIONS.md#第二百五十九章)
