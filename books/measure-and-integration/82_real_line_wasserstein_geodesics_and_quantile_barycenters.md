# 第八十二章　实线 Wasserstein 空间的测地线与重心

实线概率测度的 Wasserstein-p 距离等于相应分位数函数的 $L^p$ 距离，因此分位数映射将概率测度空间等距嵌入函数空间。本章刻画其闭凸像，据此证明常速测地线存在性及严格凸情形下的唯一性，并建立不同阶 Wasserstein 重心的分位数表示。

## 82.1 分位数映射的闭凸等距像

固定 $1\le p<\infty$。定义 $\mathcal C_p\subset L^p(0,1)$ 为所有具有实值非减代表函数的等价类。由上章，映射

$$
\mathcal P_p(\mathbb R)\longrightarrow\mathcal C_p,\quad \mu\longmapsto Q_\mu
$$

保持距离并为单射，因为若 $Q_\mu=Q_\nu$ 几乎处处，它们关于均匀概率测度的推前分布相同。为证明满射，设 $q$ 是 $\mathcal C_p$ 中任意非减代表，令 $\mu=q_\#du$。此概率有有限 $p$ 阶矩。对任意 $t$，集合 $\{u:q(u)\le t\}$ 是 $(0,1)$ 中的以零为左端点的区间，可能包括或不包括其右端点，长度为 $F_\mu(t)$。所以它与 $\{Q_\mu(u)\le t\}$ 除端点外相等。对全部有理数 $t$ 取这些例外零测集的可数并，便得在同一满测度集合上，$q(u),Q_\mu(u)$ 对每个有理阈值的大小比较结果相同，故两函数值相等。故 $\mathcal C_p$ 恰为该等距像。

显然 $\mathcal C_p$ 凸，因为非减函数的凸组合仍非减。它也是闭集：若 $q_n\in\mathcal C_p$ 在 $L^p$ 中收敛至 $q$，则取非减代表并选几乎处处收敛的子列。在一个满测度集合 $E\subset(0,1)$ 上，收敛成立且极限有限。对 $u<v$ 且 $u,v\in E$，各子列代表均满足 $q_n(u)\le q_n(v)$，故 $q(u)\le q(v)$。在补集中的点 $u\notin E$，定义值为 $\sup\{q(v):v\in E,\ v<u\}$，由于 $E$ 满测度，$u$ 两侧均有点，且该上确界被右侧每个值控制，所以有限。如此构造的代表函数仍非减、与原 $q$ 几乎处处相等。由此 $\mathcal C_p$ 闭。

这给实线 $\mathcal P_p$ 完备性的另一种证明，因为 $L^p$ 完备、$\mathcal C_p$ 闭；但第80章的完备性证明适用于任意 Polish 空间。

## 82.2 常速测地线及唯一性

设 $\mu_0,\mu_1\in\mathcal P_p(\mathbb R)$、$0\le t\le1$，取分位数的线性插值

$$
Q_t=(1-t)Q_{\mu_0}+tQ_{\mu_1},\qquad
\mu_t=(Q_t)_\#du.
$$

由闭凸像结构，$Q_t$ 恰为 $\mu_t$ 的分位数函数（几乎处处）。因此对任意 $s,t\in[0,1]$，

$$
W_p(\mu_s,\mu_t)=\|Q_s-Q_t\|_p=|s-t|W_p(\mu_0,\mu_1).
$$

故该曲线为常速测地线。该测地线由共同分位数处的坐标线性插值得到，不同于两端概率测度的凸组合。

当 $p>1$ 时，常速测地线唯一。事实上若 $\nu_t$ 为另一条常速测地线，则对 $0<t<1$，

$$
\|Q_{\mu_1}-Q_{\mu_0}\|_p
=\|Q_{\nu_t}-Q_{\mu_0}\|_p+\|Q_{\mu_1}-Q_{\nu_t}\|_p.
$$

当端点不同，两项均非零，分别将两个增量归一化为单位向量；由三角等号及 $L^p$ 单位球的严格凸性（若两个不同的单位向量在正测度集上不同，逐点严格凸函数 $s\mapsto |s|^p$ 的积分即给严格不等式），两个归一化增量必须相同（否则其严格凸组合的范数小于一）。因为它们的范数比为 $t:(1-t)$，所以 $Q_{\nu_t}=Q_t$ 几乎处处。端点相同时，常速测地线只能为常值曲线。

当 $p=1$ 范数的严格凸性不成立，常速测地线可能不唯一。取端点 $\delta_0,\delta_1$。分位数线性插值给 $\delta_t$；另外路径 $\nu_t=(1-t)\delta_0+t\delta_1$ 也满足 $W_1(\nu_s,\nu_t)=|s-t|$，因为二者的分位函数仅在长度 $|s-t|$ 的区间内上的取值差的绝对值为一。对 $0<t<1$，$\nu_t\ne\delta_t$，由此得到两条不同的最短路径。

## 82.3 二阶 Wasserstein 重心

设 $r$ 个概率测度 $\mu_1,\ldots,\mu_r\in\mathcal P_2(\mathbb R)$ 和正权重 $\lambda_i>0,\sum_i\lambda_i=1$，求使

$$
\mathcal J(\nu)=\sum_{i=1}^r\lambda_i W_2(\nu,\mu_i)^2
$$

在 $\mathcal P_2(\mathbb R)$ 上达到最小值的概率测度。将 $Q_i=Q_{\mu_i}$，定义 $\overline Q=\sum_i\lambda_i Q_i\in\mathcal C_2$。对任何 $\nu$ 的分位数 $Q$，平方展开给

$$
\begin{aligned}
\mathcal J(\nu)&=\sum_i\lambda_i\|Q-Q_i\|_2^2\\
&=\|Q-\overline Q\|_2^2+\sum_i\lambda_i\|\overline Q-Q_i\|_2^2.
\end{aligned}
$$

因为交叉项中 $\sum_i\lambda_i(\overline Q-Q_i)=0$。第二项与 $\nu$ 无关，第一项非负且在 $Q=\overline Q$ 时为零。由分位数等距单射，唯一的最优概率测度为

$$
\boxed{\overline\mu=(\textstyle\sum_i\lambda_i Q_i)_\#du.}
$$

若两测度权重为 $1-t,t$（内部参数时满足正权重假设，两个端点情形直接成立），该重心就是上一节测地线上的 $\mu_t$。该重心不同于概率测度的通常凸组合：若对 $\delta_0,\delta_2$ 取相等的权重，分位数重心为 $\delta_1$，而普通混合为 $(\delta_0+\delta_2)/2$，在平方运输目标上具有不同的目标函数值。

## 82.4 p 次运输成本的 Wasserstein 重心

进一步固定 $p\in(1,\infty)$，设 $\mu_1,\ldots,\mu_r\in\mathcal P_p(\mathbb R)$，权重仍为正且和为一，考虑在 $\mathcal P_p(\mathbb R)$ 中最小化 $\nu\mapsto\sum_i\lambda_i W_p(\nu,\mu_i)^p$。该矩假设不可直接以之前的二阶矩假设代替：当 $p>2$，仅有二阶矩有限未必足够。对每个 $u\in(0,1)$，令 $a_i=Q_i(u)$，逐点最小化问题是最小化

$$
\Phi_u(q)=\sum_i\lambda_i|q-a_i|^p.
$$

此函数严格凸且随自变量的绝对值趋于无穷而趋于正无穷，存在唯一的最小点 $q(u)$；它位于 $\min_i a_i$ 与 $\max_i a_i$ 之间，并由方程

$$
\sum_i\lambda_i\operatorname{sign}(q(u)-Q_i(u))|q(u)-Q_i(u)|^{p-1}=0
$$

唯一确定。若 $u<v$，每个 $Q_i(u)\le Q_i(v)$，故对每个固定的 $q$，方程左端（对应 $u$）不小于参数 $v$ 时的相应函数值。它们作为 $q$ 的函数严格递增，零点因此满足 $q(u)\le q(v)$。于是 $q$ 是非减函数，且 $|q(u)|^p\le\sum_i|Q_i(u)|^p$，故属于 $\mathcal C_p$。它满足逐点最小性，故对参数积分后得到最优概率测度 $q_\#du$；任何在正测度集上不同于 $q(u)$的候选分位数具有严格较大的积分目标值，故唯一。

对于 $p=1$，设各 $\mu_i\in\mathcal P_1(\mathbb R)$，逐点目标函数为 $\Phi_u(q)=\sum_i\lambda_i|q-Q_i(u)|$，其最小点为加权中位数，即严格小于或大于中位数的节点总权重分别不超过 $1/2$。这可通过次梯度区间 $\sum_{a_i<q}\lambda_i-\sum_{a_i>q}\lambda_i+[-\sum_{a_i=q}\lambda_i,\sum_{a_i=q}\lambda_i]$ 含零的充要条件验证。选择最小的加权中位数

$$
q(u)=\inf\{t:\sum_i\lambda_i\mathbf1_{\{Q_i(u)\le t\}}\ge1/2\}
$$

可得到一个非减代表：当 $u$ 增加时全部节点均不减，固定阈值下的累计权重非增，故最小加权中位数非减。仍有 $|q|\le\max_i|Q_i|$，可积，故其推前分布为一个 $W_1$ 重心，但不一定唯一。例如两点质量 $\delta_0,\delta_2$ 等权，任何支撑在 $[0,2]$ 上的概率 $\nu$ 都给 $\tfrac12 W_1(\nu,\delta_0)+\tfrac12 W_1(\nu,\delta_2)=1$，达到三角不等式的下界。

## 82.5 习题

<div data-mb-exercise="ch82-ex01">

证明分位数映射的等距像恰为 $L^p(0,1)$ 中具有非减代表的闭凸集，明确满射与极限代表的构造。

</div>

<div data-mb-exercise="ch82-ex02">

证明分位数线性插值给常速测地线；基于 $L^p$ 严格凸性证明 $p>1$ 时唯一，并用点质量例子证明 $p=1$ 时可能不唯一。

</div>

<div data-mb-exercise="ch82-ex03">

推导平方 Wasserstein 重心的分位数平均公式及唯一性；计算两点质量 $\delta_0,\delta_2$ 等权的重心及其目标值，与普通混合比较。

</div>

<div data-mb-exercise="ch82-ex04">

对 $1<p<\infty$ 和 $\mu_i\in\mathcal P_p(\mathbb R)$，证明逐点 p 次损失存在唯一最小点、随分位数参数非减，且具有有限 $p$ 阶矩，故其推前分布为 Wasserstein 重心；核对 $p=2$ 的特例。

</div>

<div data-mb-exercise="ch82-ex05">

证明加权中位数是 p=1 时逐点目标函数的全部最小点，说明最小中位数选择的非减性；对 $\delta_0,\delta_2$ 等权证明所有支撑于 $[0,2]$ 的概率都是重心，并证明其他概率不能取到最小值。

</div>

[本章习题解答](SOLUTIONS.md#第八十二章)
