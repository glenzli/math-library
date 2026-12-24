# 第二十七章　全变差给高斯协方差留下多大的污染歧义

两个仪器分别在不同方向上噪声较大。就算有足够多读数，能把污染后的联合分布看得一清二楚，也未必能指出哪一张协方差是干净的。本章把这件事变成一个一维问题：找到两张矩阵分歧最大的方向，精确计算这条投影上的两个高斯律有多容易区分。一个只改变一条方向的构造随后说明，这种降低维数没有损失最坏情形的常数。

## 用相对变化而不是绝对差比较两张矩阵

干净模型是 $P_S=N(0,S)$，$S$ 在 $d\ge1$ 维上严格正定，中心已知为零。矩阵间将用下面的距离：
$$
\rho(S,T)=\inf\{a\ge0:e^{-a}S\preceq T\preceq e^a S\}.
\tag{27.1}
$$
这里 $S\preceq T$ 表示每个方向都有 $u^\top Su\le u^\top Tu$。同时沿任意可逆线性变换改变坐标不会改变这个顺序，所以 $\rho$ 不依赖坐标单位。用 $S^{-1/2}$ 作合同变换，(27.1) 等价于控制 $S^{-1/2}TS^{-1/2}$ 的各特征值 $\lambda$，亦即
$$
\rho(S,T)=\max_\lambda|\log\lambda|
=\max_{u\ne0}\left|\log\frac{u^\top Tu}{u^\top Su}\right|.
$$
交换 $S,T$ 相当于把方向比取倒数，故距离对称；它为零恰当两矩阵相同。再对 $S,T$ 和 $T,U$ 分别施加 (27.1) 的夹逼，指数因子相乘，从而 $\rho(S,U)\le\rho(S,T)+\rho(T,U)$。

## 一条投影上的精确全变差

令 $\Phi,\varphi$ 分别为标准正态分布函数与密度，记 $D(a)$ 为 $N(0,1)$ 与 $N(0,e^a)$ 的全变差，$a\ge0$。对 $a>0$，设方差比 $r=e^a>1$。两条密度在 $-z,z$ 相交，解 $\varphi(z)=r^{-1/2}\varphi(z/\sqrt r)$ 得
$$
z=z(r)=\sqrt{\frac{r\log r}{r-1}},\qquad
D(a)=2[\Phi(z)-\Phi(z/\sqrt r)].
\tag{27.2}
$$
单位方差的密度在中央区间较高，积分正差即是全变差；最优的集合不必通过试算许多候选来找。$D(0)=0$，由 (27.2) 有 $z\to1$ 当 $a\downarrow0$。对 $a>0$ 求导时，两项内因 $z$ 随 $a$ 变化而产生的导数抵消，剩下
$$
D'(a)=\varphi(ze^{-a/2})\,ze^{-a/2}>0.
$$
因此 $D(a)\sim \varphi(1)a$ 当 $a\downarrow0$。另外 $a\to\infty$ 时，$z\to\infty$ 而 $z/\sqrt r\to0$，故 $D(a)\uparrow1$。于是从 $[0,\infty)$ 到 $[0,1)$ 存在一个严格增的反函数 $D^{-1}$。

**引理 27.1（最分歧方向给下界）。** 对任意两张正定矩阵，
$$
\operatorname{TV}(P_S,P_T)\ge D(\rho(S,T)).
\tag{27.3}
$$
在每个距离值 $a$ 都有一对矩阵使等号成立。

**证明。** 取一个达到 (27.1) 极端方向比的 $u$。投影事件的原像是全空间的事件，所以投影不会增大全变差。投影的两个高斯律经过同一个缩放、必要时交换两者，就变成 $N(0,1)$ 与 $N(0,e^{\rho(S,T)})$。等号例取 $S=I_d$、$T=\operatorname{diag}(e^a,1,\ldots,1)$；剩余坐标独立且同律，积分两密度的绝对差时它们的共同因子积分为一。

## 同一份观察律能容下多远的两张协方差

固定 $0<\epsilon<1/2$，观察律属于 $\mathcal H_\epsilon(P_S)=\{(1-\epsilon)P_S+\epsilon Q\}$，其中 $Q$ 为任意概率律。[第十三章](13_contamination_neighborhoods_and_sharp_mean_modulus.md)的相交判据是：$P_S,P_T$ 能产生同一个观察律，当且仅当它们的全变差不超过 $\epsilon/(1-\epsilon)$。记
$$
a_\epsilon=D^{-1}\!\left(\frac{\epsilon}{1-\epsilon}\right).
$$

**定理 27.2（高斯协方差的精确总体歧义直径）。** 任一观察律所相容的干净协方差集合在 $\rho$ 中直径至多 $a_\epsilon$；对某个观察律达到该直径。以 $\rho$ 衡量的任意样本量估计，其最坏期望误差至少为 $a_\epsilon/2$。

**证明。** 若同一观察律与 $P_S,P_T$ 相容，相交判据和 (27.3) 联合给 $D(\rho(S,T))\le\epsilon/(1-\epsilon)$，所以 $\rho(S,T)\le a_\epsilon$。反向取引理中的等号矩阵对，距离正为 $a_\epsilon$，并用判据构造它们的共同观察律。对从这份律独立抽出的数据，两模型的样本分布相同。任意正定估计输出 $\widehat S$ 基于同一数据律（亦可带独立随机化），逐点满足 $\rho(S,\widehat S)+\rho(\widehat S,T)\ge a_\epsilon$。取共同期望便得到至少一个模型中的期望误差不小于半距。

当 $\epsilon$ 很小时，$a_\epsilon/\epsilon\to1/\varphi(1)$；换言之，即使已看见整个分布，协方差仍有随污染比例线性增加的相对歧义。这是直径的精确结论，不是对多维集合的最小包围半径作了等号断言。也不能把混合比例和固定样本里被替换的条数当成同一个随机模型。[下一章](28_robust_gaussian_covariance_from_directional_medians.md)直接针对后者作有限样本分析。

## 习题

<div data-mb-exercise="ch27-ex01">

在实线上比较 $N(0,1)$ 与 $N(0,4)$，写出最优中央区间、全变差和使两者拥有共同观察律所需的最小 $\epsilon$。

</div>

<div data-mb-exercise="ch27-ex02">

取 $S=\operatorname{diag}(1,4)$、$T=\operatorname{diag}(9,2)$，计算 $\rho(S,T)$，找出达到最大差异的方向，并给全变差的严格正下界。

</div>

<div data-mb-exercise="ch27-ex03">

令 $S=I_2$、$T=\operatorname{diag}(r,1/r)$，其中 $r>1$。两者行列式相同。给定 $\epsilon<1/2$，单靠一个方向就能排除共同观察律的充分条件是什么？说明为何不能用行列式相同推断联合律相近。

</div>

<div data-mb-exercise="ch27-ex04">

设等号例中两正态密度为 $p_0,p_1$，且 $\operatorname{TV}(P_0,P_1)=\epsilon/(1-\epsilon)$。写出一个共同观察密度和两个对应的污染密度。

</div>

<div data-mb-exercise="ch27-ex05">

把同一个可逆矩阵 $A$ 施加在等号例的所有观测上，即把协方差换成 $ASA^\top,ATA^\top$。证明相对距离及全变差仍相同，并写出小 $\epsilon$ 时定理期望误差下界的一阶系数。

</div>
