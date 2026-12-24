# 第二十三章　分块能量的 Dirichlet 分布与向量涨落

若把单位总能量分给许多平方坐标，即使每个坐标的均值看似一致，能量比例之间也存在明确约束。上一章从一个投影的总半径看到宏观子块的波动与独立高斯不同。现在将全部坐标划分成多个互不重叠的块：先得到能量比例的完整联合分布，再分析对块进行合并、拆分与共同观测时的独立结构。这样可以直接看出总能量固定这个约束怎样从微小的两两相关进入宏观尺度。

## 23.1 多块能量的精确联合密度

设 $V=(V_1,\ldots,V_N)$ 服从半径 $\sqrt N$ 的均匀球面测度。将坐标集划分为 $p\ge2$ 个非空不相交块 $C_1,\ldots,C_p$，维数为 $d_1,\ldots,d_p$，$\sum_jd_j=N$。记块能量和比例为

$$
E_j=\sum_{i\in C_j}V_i^2,\qquad P_j=\frac{E_j}{N}.
$$

各比例正、总和为一（几乎处处）。定义形状参数 $\alpha_j=d_j/2$、$\alpha_0=\sum_j\alpha_j=N/2$。从第十九章的高斯表示构造独立的随机量 $U_j=\sum_{i\in C_j}G_i^2$，其中 $\{G_i\}$ 为独立标准正态，则

$$
(P_1,\ldots,P_p)=\frac{(U_1,\ldots,U_p)}{\sum_jU_j}.
$$

每个 $U_j$ 服从形状 $\alpha_j$、尺度二的 Gamma 分布，所以 $Y_j=U_j/2$ 相互独立且尺度为一。

**定理 23.1（分块能量的 Dirichlet 分布）。** 在开单纯形

$$
\Delta_{p-1}=\{(x_1,\ldots,x_{p-1}):x_j>0,\ \sum_{j<p}x_j<1\}
$$

上，以 $x_p=1-\sum_{j<p}x_j$ 补足最后一个坐标，能量比例的联合密度相对于 $dx_1\cdots dx_{p-1}$ 为

$$
f(x_1,\ldots,x_{p-1})
=\frac{\Gamma(\alpha_0)}{\prod_{j=1}^p\Gamma(\alpha_j)}
\prod_{j=1}^p x_j^{\alpha_j-1}.
$$

比例向量与高斯表示中的总平方和 $\sum U_j$ 相互独立。

**证明。** 令 $S=\sum_jY_j$，做变量替换 $y_j=Sx_j$，其中 $x_p=1-\sum_{j<p}x_j$。Jacobian 的绝对值为 $S^{p-1}$：先从前 $p-1$ 列提出 $S$，再把所有行相加到最后一行，该行前 $p-1$ 项归零、最后一项为 $\sum_jx_j=1$，剩下的行列式绝对值为一。因此独立 Gamma 密度的乘积化为

$$
\frac{S^{\alpha_0-1}e^{-S}}{\Gamma(\alpha_0)}
\cdot
\frac{\Gamma(\alpha_0)}{\prod_j\Gamma(\alpha_j)}
\prod_jx_j^{\alpha_j-1}.
$$

前一个因子是归一化 Gamma 密度，总联合密度积分为一，所以后一个因子也是归一化密度。这种乘积分解同时证明了独立性。总平方和是 $2S$，故结论也适用于它。$\square$

这里分布的支撑集是一张单纯形，而非 $p$ 维长方体；各比例不可能是相互独立的非退化随机量。若 $p=2$，该密度恰退化为上一章使用的 Beta 密度。

## 23.2 矩与精确协方差

**定理 23.2（Dirichlet 混合矩）。** 对非负整数 $r_1,\ldots,r_p$，令 $r=\sum_jr_j$，则

$$
\mathbb E\prod_jP_j^{r_j}
=\frac{\Gamma(\alpha_0)}{\Gamma(\alpha_0+r)}
\prod_j\frac{\Gamma(\alpha_j+r_j)}{\Gamma(\alpha_j)}.
$$

令 $\beta_j=d_j/N$，得到

$$
\mathbb EP_j=\beta_j,\qquad
\operatorname{Cov}(P_i,P_j)
=\frac{\beta_i\delta_{ij}-\beta_i\beta_j}{\alpha_0+1},
$$

其中 $\delta_{ij}$ 在 $i=j$ 时为一，否则为零。

**证明。** 将 $\prod_j x_j^{r_j}$ 乘原密度，得到形状参数均增加 $r_j$ 的新 Dirichlet 密度乘以一个归一系数比。对整个单纯形积分得到混合矩公式。利用 $\Gamma(z+1)=z\Gamma(z)$ 分别令总次数为一、二，可得

$$
\mathbb EP_j^2=\frac{\alpha_j(\alpha_j+1)}{\alpha_0(\alpha_0+1)},\qquad
\mathbb EP_iP_j=\frac{\alpha_i\alpha_j}{\alpha_0(\alpha_0+1)}\quad(i\ne j).
$$

减去均值乘积，整理即得协方差表达式。$\square$

于是对于原块能量，

$$
\mathbb E E_j=d_j,\qquad
\operatorname{Cov}(E_i,E_j)=
\frac{2N^2}{N+2}(\beta_i\delta_{ij}-\beta_i\beta_j).
$$

虽然任意两个不同块的协方差为负，但总能量没有波动，因为协方差矩阵每行之和为零，这可以从 $\sum\beta_j=1$ 直接核对。任何实权向量 $c=(c_1,\ldots,c_p)$ 给出的加权读数 $A=\sum c_jE_j$ 满足

$$
\operatorname{Var}(A)=\frac{2N^2}{N+2}\left[
\sum_j\beta_j c_j^2-\left(\sum_j\beta_j c_j\right)^2
\right].
$$

括号是按比例 $\beta_j$ 对权值 $c_j$ 求方差；因为所有比例严格为正，它恰在所有 $c_j$ 相同时为零。总能量对应的就是这条唯一的零波动方向。

## 23.3 合并与拆分：哪些比例仍相互独立

再把这些块指标划分成 $q\ge2$ 组不相交的非空集合 $J_1,\ldots,J_q$。记组总比例与组内比例为

$$
W_h=\sum_{j\in J_h}P_j,\qquad
Z_j^{(h)}=\frac{P_j}{W_h}\quad(j\in J_h).
$$

**命题 23.3（分级独立拆分）。** 组比例 $(W_1,\ldots,W_q)$ 的 Dirichlet 参数为 $\widetilde\alpha_h=\sum_{j\in J_h}\alpha_j$。每一组的组内比例向量 $Z^{(h)}$ 各自服从参数 $(\alpha_j)_{j\in J_h}$ 的 Dirichlet 分布（单元素组为恒定的一）。所有这些组内随机向量彼此独立，并共同独立于组总比例向量。

**证明。** 对每一组 $J_h$，在该组对应的 Gamma 变量上应用定理23.1 的相同变量替换。组内归一化比例 $Z^{(h)}$ 与组 Gamma 总量 $S_h=\sum_{j\in J_h}Y_j$ 相互独立，后者为形状 $\widetilde\alpha_h$、尺度一的 Gamma 分布。不同组原 Gamma 变量相互独立，所以全部组内比例向量彼此独立且独立于 $(S_1,\ldots,S_q)$。最后 $W_h=S_h/\sum_lS_l$，再次应用该定理得到组比例分布。组比例是总量向量的函数，故继承独立性。$\square$

注意这里的独立量是组内的相对分配比例，不是各块的原能量。例如分成两组后，第一组占比增大必使第二组占比缩小，但第一组内部在已获能量中如何分配，并不需要随第一组的总占比变化。

## 23.4 宏观分块能量的联合中心极限

让块数 $p$ 固定，维数 $d_j=d_j(N)$ 随 $N$ 增长，比例 $\beta_j(N)=d_j(N)/N$ 收敛到 $\beta_j^*>0$，且 $\sum_j\beta_j^*=1$。

**定理 23.4（向量涨落极限）。** 归一化的比例波动向量

$$
\sqrt N\,(P-\beta(N))
$$

依分布趋于均值为零的 $p$ 维（退化）正态，协方差矩阵

$$
\Sigma=2\big(\operatorname{diag}(\beta^*)-\beta^*(\beta^*)^\mathsf T\big).
$$

其支撑在线性超平面 $\sum_j z_j=0$ 上，且秩恰为 $p-1$。

**证明。** 仍用独立平方和 $U_j=\sum_{i\in C_j}G_i^2$，定义

$$
H_j=\frac{U_j-d_j(N)}{\sqrt N}.
$$

每个块的正态平方具有均值一、方差二，且块之间独立。由于各块维数都趋于无穷，应用一维中心极限定理并乘 $\sqrt{d_j(N)/N}$，得到 $H=(H_j)_j$ 依分布趋于独立中心正态向量 $H^*$，各分量方差为 $2\beta_j^*$。联合收敛可由独立性将其特征函数写成边际特征函数的乘积得到。

又

$$
P_j=\frac{d_j(N)+\sqrt N H_j}{N+\sqrt N\sum_l H_l},
$$

所以精确地

$$
\sqrt N(P_j-\beta_j(N))
=\frac{H_j-\beta_j(N)\sum_l H_l}{1+N^{-1/2}\sum_l H_l}.
$$

分母依概率趋于一；由 Slutsky 定理，极限是 $H_j^*-\beta_j^*\sum_lH_l^*$。其各分量之和恒为零，直接展开协方差便得所述 $\Sigma$。也可将任意实向量 $c$ 代入二次型：

$$
c^\mathsf T\Sigma c
=2\left[\sum_j\beta_j^*c_j^2-\left(\sum_j\beta_j^*c_j\right)^2\right].
$$

由严格正的 $\beta_j^*$，该式为零当且仅当所有 $c_j$ 相等，故零空间恰为全一向量张成的直线，秩为 $p-1$。$\square$

这里中心必须采用实际的有限维比例 $\beta(N)$。只有另外假设 $\sqrt N(\beta(N)-\beta^*)\to0$，才可无条件在同一极限中改用固定的 $\beta^*$ 为中心；若这一差趋向非零向量，极限相应发生平移，若无界甚至可能不再紧。

当块数为二、第一块比例趋于 $\alpha$ 时，第一分量的极限方差为 $2\alpha(1-\alpha)$，比忽略总能量约束的独立高斯平方和标准化波动方差 $2\alpha$ 少了因子 $1-\alpha$。这与上一章的一维正态方差差异吻合。

## 习题

<div data-mb-exercise="ch23-ex01">

令 $N=12$，三个块的维数为 $(2,4,6)$。写出 $P_1,P_2$ 的联合密度（用 $P_3=1-P_1-P_2$），并验证密度归一。

</div>

<div data-mb-exercise="ch23-ex02">

沿用第一题，求原能量向量 $E$ 的均值、完整协方差矩阵，核对行和为零。求 $E_1-E_2$ 的方差。

</div>

<div data-mb-exercise="ch23-ex03">

若四个块的维数为 $(2,4,2,8)$，将前两块合并为一组、后两块合并为另一组。求第一组总占比和两组各自第一块的组内占比的分布，说明三者是否独立，并求第一块原能量比例的均值。

</div>

<div data-mb-exercise="ch23-ex04">

令 $p=3$，各块维数比例趋向 $(1/4,1/4,1/2)$。计算定理23.4 中的极限协方差矩阵，求其三个本征值及零空间，说明前两块比例差的标准化波动方差。

</div>

<div data-mb-exercise="ch23-ex05">

两块维数取 $d_1=\lfloor N/2+N^{3/4}\rfloor$，$d_2=N-d_1$，对充分大 $N$ 定义第一块的比例 $P_1$。证明以实际比例 $\beta_1(N)$ 为中心的标准化波动有中心正态极限，而以 $1/2$ 为中心的同尺度波动却趋向正无穷（依概率）。

</div>
