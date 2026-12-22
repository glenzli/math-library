# 第八章　两组高斯变量，哪组更容易冒出大值

两组温度读数单看都服从标准高斯分布。一组的四次读数共用同一份噪声，另一组各自独立。两组的最大值就有不同的分布。如果所有读数一起上下浮动，挑最大的机会就少一些；如果各有各的波动，挑最大的机会就多一些。要让这个直觉可以计算，不能只比较单个读数的方差，还要比较两次读数之差的方差。

以下的高斯向量均为有限维联合高斯向量，允许协方差退化。中心化指每个坐标都均值为零。对 $X=(X_1,\ldots,X_n)$ 写
$$
K_X(i,j)=\mathbb E(X_iX_j),\qquad
d_X(i,j)^2=\mathbb E(X_i-X_j)^2=K_X(i,i)+K_X(j,j)-2K_X(i,j).
$$
$d_X$ 是随机变量在 $L^2$ 中的距离，所以满足三角不等式，却允许不同指标的距离为零。

## 8.1 把两组协方差平稳地换过去

**引理 8.1（高斯插值微分）。** 设 $X,Y$ 是独立的中心化高斯向量，坐标数同为 $n$。对 $0\le t\le1$，令
$$
U_t=\sqrt t\,X+\sqrt{1-t}\,Y.
$$
若 $F:\mathbb R^n\to\mathbb R$ 为 $C^2$，一、二阶偏导均有界，则 $t\mapsto\mathbb E F(U_t)$ 在闭区间连续，并在 $0<t<1$ 满足
$$
\frac{d}{dt}\mathbb E F(U_t)
=\frac12\sum_{i,j=1}^n \big(K_X(i,j)-K_Y(i,j)\big)
   \mathbb E\big[\partial_{ij}F(U_t)\big]. \tag{8.1}
$$

**证明。** 有界一阶偏导使 $F$ Lipschitz，故由 $U_t$ 的 $L^1$ 连续性得到端点在内的期望连续性。先把 $t$ 限制在 $(0,1)$ 的紧子区间上，在期望内使用链式法则；导数由常数乘 $\|X\|+\|Y\|$ 支配，所以可交换。把 $X$ 写成 $A G$（$G$ 是标准高斯向量，$A A^{\mathsf T}=K_X$），其中 $G$ 与 $Y$ 独立。即使 $A$ 不可逆，仍能对 $G$ 的每个独立坐标做第七章所用的一维高斯分部积分，得到
$$
\mathbb E\big[X_i\partial_i F(U_t)\big]
=\sqrt t\sum_{j=1}^n K_X(i,j)\,\mathbb E\big[\partial_{ij}F(U_t)\big].
$$
一、二阶导数有界使分部积分的边界项为零、积分绝对收敛。对 $Y$ 同理，只需把 $\sqrt t$ 换成 $\sqrt{1-t}$。把两个结果代回链式法则，根号因子约去，得到（8.1）。

比较两个向量的分布时，可以把它们取成独立的副本。引理不要求原来放在同一张数据表的 $X,Y$ 必须独立；比较的是两个各自的分布。

## 8.2 比较最大值的期望

**定理 8.2（Sudakov–Fernique 比较的有限形式）。** 若 $X,Y$ 是中心化高斯向量，且 $d_X(i,j)^2\le d_Y(i,j)^2$ 对所有 $i,j$ 成立，则
$$
\mathbb E\max_i X_i\le\mathbb E\max_i Y_i. \tag{8.2}
$$
不要求边际方差相同。

**证明。** 最大值有折角，先用平滑函数
$$
F_\beta(z)=\frac{1}{\beta}\log\sum_{i=1}^n e^{\beta z_i},\qquad \beta>0.
$$
把最大值提出后立即有 $\max_i z_i\le F_\beta(z)\le\max_i z_i+\log n/\beta$。记 $p_i=e^{\beta z_i}/\sum_j e^{\beta z_j}$，则
$$
\partial_iF_\beta=p_i,\qquad
\partial_{ij}F_\beta=\beta(\delta_{ij}p_i-p_i p_j).
$$
因为 $0\le p_i\le1$，可用引理 8.1。若记 $K=K_X-K_Y$，利用 $\sum_i p_i=1$，可把括号里的矩阵收缩改写成
$$
\sum_i K(i,i)p_i-\sum_{i,j}K(i,j)p_i p_j
=\frac12\sum_{i,j}p_i p_j\big(d_X(i,j)^2-d_Y(i,j)^2\big).
$$
所以插值导数等于
$
\frac{\beta}{4}\,\mathbb E\sum_{i,j}
p_i(U_t)p_j(U_t)\big(d_X(i,j)^2-d_Y(i,j)^2\big)\le0.
$
由端点连续性，$\mathbb E F_\beta(X)\le\mathbb E F_\beta(Y)$。令 $\beta\to\infty$，误差至多 $\log n/\beta$，即有（8.2）。

这个比较只用了增量的大小。比如给每个坐标都加同一个中心化噪声，单个坐标的方差可能变大，但任意差值不变，最大值期望也不动。概率分布本身却可能变化，这一点不能从式（8.2）读出来。

## 8.3 比较所有读数都没超过阈值的概率

**定理 8.3（Slepian 的有限正交象限比较）。** 设 $X,Y$ 为中心化高斯向量。若每个坐标的方差相同 $K_X(i,i)=K_Y(i,i)$，且对所有 $i\ne j$ 有 $K_X(i,j)\ge K_Y(i,j)$，那么任取实数 $a_1,\ldots,a_n$，
$$
\mathbb P(X_i\le a_i\ \text{对所有 }i)\ge
\mathbb P(Y_i\le a_i\ \text{对所有 }i). \tag{8.3}
$$
在方差相同的前提下，协方差条件等价于定理 8.2 的 $d_X\le d_Y$。取所有 $a_i=u$，得到对最大值分布函数的比较。

**证明。** 取一列 $C^2$ 非增函数 $h_\epsilon$，满足 $0\le h_\epsilon\le1$，在 $(-\infty,0]$ 上为 $1$，在 $[\epsilon,\infty)$ 上为 $0$，其中 $\epsilon>0$。例如在中间用 $1-10s^3+15s^4-6s^5$，$s=z/\epsilon$，它的一、二阶导数可与两端常值段接起来。令
$$
F_\epsilon(z)=\prod_{i=1}^n h_\epsilon(z_i-a_i).
$$
对不同 $i,j$，$\partial_{ij}F_\epsilon\ge0$，因为它包含两个非正的一阶导数和其余非负因子；各导数有界。引理 8.1 的对角项因方差相同而消失，非对角项都非负，所以 $\mathbb E F_\epsilon(X)\ge\mathbb E F_\epsilon(Y)$。该逼近在 $z_i=a_i$ 处始终取 $1$，故即使有确定坐标恰等于阈值，仍逐点收敛到包含边界的指标函数。用支配收敛得到（8.3）。

**例题 8.4（单个读数没变，挑最大的机会变了）。** 对 $0\le\rho\le1$，令 $X_i=\sqrt{\rho}\,H+\sqrt{1-\rho}\,G_i$，其中 $H,G_1,\ldots,G_n$ 为独立标准高斯。解释 $\rho$ 增大时最大值的变化。

**解。** 每个 $X_i$ 方差仍为 $1$，而不同坐标之间的协方差是 $\rho$。因此 $\rho$ 增大时，每个固定阈值 $u$ 下，$\mathbb P(\max_i X_i\le u)$ 由定理 8.3 单调不降。将共同项提出，$\mathbb E\max_i X_i=\sqrt{1-\rho}\,\mathbb E\max_i G_i$。对 $n\ge2$，最后一个期望为正，比如前两个坐标的最大值期望为 $\mathbb E|G_1-G_2|/2>0$。所以最大值期望严格下降。独立性是在 $H,G_i$ 这些基本高斯变量之间，不是在 $X_i$ 之间。

## 延伸阅读

关于用协方差比较越界概率，参见 D. Slepian 的原文 [The One-Sided Barrier Problem for Gaussian Noise](https://doi.org/10.1002/j.1538-7305.1962.tb02419.x)（1962）。本章证明的是有限维版本，不需要对无限指标过程预设样本路径连续性。

## 习题

[查看本章题解](SOLUTIONS.md#第八章)

<div data-mb-exercise="ch08-ex01">

**8.1** 对任意两个中心化联合高斯变量 $U,V$，用 $d=\sqrt{\mathbb E(U-V)^2}$ 算出 $\mathbb E\max(U,V)$。再比较两个单位方差坐标在相关系数 $0$ 与 $-1/2$ 时的值。

</div>

<div data-mb-exercise="ch08-ex02">

**8.2** 设 $G,H$ 独立标准高斯，$X=(G,-G)$、$Y=(G+H,-G+H)$。比较增量方差、最大值期望和最大值在阈值 $0$ 处的分布函数。

</div>

<div data-mb-exercise="ch08-ex03">

**8.3** 设 $X=(G_1,G_1,G_2,G_2)$，$G_1,G_2$ 独立标准高斯，$Y$ 的四个坐标全是独立标准高斯。分别写出两组最大值的分布函数，核对定理 8.3 在两个坐标完全重合时的假设及结论。

</div>

<div data-mb-exercise="ch08-ex04">

**8.4** 令 $X=(2G,2G)$、$Y=(H,H)$，其中 $G,H$ 为标准高斯。证明二者的增量方差完全相同，却不能比较为同一个方向的最大值随机序；说明这不违反定理 8.2。

</div>

<div data-mb-exercise="ch08-ex05">

**8.5** 对非空有限点集 $T\subseteq\mathbb R^d$ 与线性映射 $A:\mathbb R^d\to\mathbb R^m$，设 $G,H$ 分别是相应维数的标准高斯。用定理 8.2 证明
$$
\mathbb E\max_{t\in T}\langle H,At\rangle
\le\|A\|\,\mathbb E\max_{t\in T}\langle G,t\rangle.
$$
说明把 $T$ 平移不会改变任一端的期望。再在 $T=\{-1,1\}^2,\ A(t)=t_1$ 时比较两端的实际大小。

</div>
