# 第三十五章　把一根闭曲线包进圆管，体积和重心为什么都不数弯曲次数

对于欧氏空间中的闭嵌入曲线，可以通过法圆盘束构造小半径管状邻域。本章推导由曲率向量决定的法向坐标 Jacobian，并利用圆盘的对称性及闭曲线周期性证明管体积、边界面积与重心的精确公式。

## 35.1 法向基可以扭，但体积只看曲率向量

令 $\gamma:\mathbb R/\ell\mathbb Z\to\mathbb R^n$（$n\ge2$）为光滑嵌入的闭曲线，按弧长 $s$ 参数化，总长 $\ell>0$。记切向 $T=\gamma'$、曲率向量 $\kappa=T'$，法空间维数 $k=n-1$。在局部取正交法基 $N_1,\ldots,N_k$，写
$$
E(s,z)=\gamma(s)+\sum_{i=1}^k z_iN_i(s),\qquad |z|<\varepsilon.
$$
同[超曲面法向映射](34_parallel_hypersurfaces_and_symmetric_tube_volume.md)的紧性论证，将法圆盘束写为 $\{(s,\xi):\xi\perp T(s),\ |\xi|<\varepsilon\}$，局部用上述光滑正交法基作为纤维坐标。零截面的微分 $(a,\zeta)\mapsto aT+\zeta$ 可逆；由零截面紧性及局部连续性，一致小半径内微分可逆。若任意缩小半径都非单射，则可选两列不同的法束点，纤维长度趋于零且像相同；由紧性选共同子列，两底点趋于同一点（$\gamma$ 嵌入），在该零截面点附近违反逆函数定理的局部单射性。故一致小半径内总映射为到其像的微分同胚。对任一近点，距离平方在紧曲线上达到最小，导数为零给法向位移；若一个法向表示点的最近点不是其底点，则最近点也给该半径内的第二个法向表示，矛盾。因此像正是距曲线小于该半径的点，且最近点唯一。不需假定所取的局部法基能一次延续到整条闭曲线。

记 $\kappa_i=\kappa\cdot N_i$。对 $N_i\cdot T=0$ 求导，得 $N_i'$ 的切向分量为 $-\kappa_i T$，其余分量位于法空间。$E$ 关于 $z_i$ 的偏导列正是各 $N_i$。计算体积密度时，从 $\partial_s E$ 列中消去其法向分量，故只保留 $T$ 的系数，得到
$$
J(s,z)=1-\sum_i\kappa_i z_i.
\tag{35.1}
$$
不必要求法圆盘束具有全局乘积表示；局部法基交叠处的正交变换保持法圆盘 Lebesgue 测度，内积 $\sum\kappa_i z_i$ 亦不变。由 $\kappa$ 连续且曲线紧，可选择半径使 $|\kappa|\varepsilon<1$ 在全曲线上成立，于是 (35.1) 为正，等于微分行列式的绝对值。通过沿底曲线的局部有限光滑单位分解作换元积分，即可将局部公式粘合为全局纤维积分。

## 35.2 体积靠每个圆盘对消，重心靠闭曲线对消

记 $\omega_k$ 为 $k$ 维单位球体积。由于法圆盘关于中心对称，(35.1) 中的 $\kappa_i z_i$ 逐纤维积分为零。所以精确得到
$$
\operatorname{Vol}(\operatorname{Tube}_\varepsilon\gamma)
=\omega_k\varepsilon^k\ell .
\tag{35.2}
$$
当 $n=3$ 时，管边界取参数 $z=\varepsilon(\cos\theta,\sin\theta)$。令 $C_{ji}=N_j\cdot\partial_sN_i$。对 $N_i\cdot N_j=\delta_{ij}$ 求导得 $C_{ij}+C_{ji}=0$，故 $z^TCz=0$，从而 $\partial_s N_i$ 的法向部分之和 $\sum_{ji}z_i C_{ji}N_j$ 切于相应法圆周，故可从 $\partial_s E$ 中消去其沿 $\partial_\theta E$ 的分量。由此得边界面积因子 $\varepsilon(1-\sum_i\kappa_i z_i)$，积分给出面积 $2\pi\varepsilon\ell$。在管的法向单射半径内，该公式不依赖曲线的纽结类型；但最大允许半径可能受到不同弧段间距的限制。

**命题 35.1（圆管的重心）。** 在同一个法向单射半径内，
$$
\frac{\int_{\operatorname{Tube}_\varepsilon\gamma}x\,dx}
{\operatorname{Vol}(\operatorname{Tube}_\varepsilon\gamma)}
=\frac{1}{\ell}\int_0^\ell\gamma(s)\,ds .
\tag{35.3}
$$

**证明。** 用 (35.1) 对 $E(s,z)$ 加权积分。只含一个 $z_i$ 的项由对称性消失。二次项的混合积分在 $i\ne j$ 时为零，而各对角积分相同，其和为 $\int_{|z|<\varepsilon}|z|^2dz=k\omega_k\int_0^\varepsilon r^{k+1}dr$，其中单位球面面积 $k\omega_k$ 由半径球体积对半径求导得到（$k=1$ 时单位球面为两个点，计数为2）。故极坐标给出
$$
\int_{|z|<\varepsilon}z_i^2\,dz
=\frac{\omega_k\varepsilon^{k+2}}{k+2}.
$$
故每个 $s$ 的积分向量为
$$
\omega_k\varepsilon^k\gamma(s)
-\frac{\omega_k\varepsilon^{k+2}}{k+2}\kappa(s).
$$
第二项对于单个横截面通常非零。沿闭曲线积分，利用 $\int_0^\ell\kappa(s)\,ds=T(\ell)-T(0)=0$，再除以 (35.2)，即得所述重心等式。$\square$

圆盘上奇函数积分为零仅依赖圆盘的中心对称性；闭曲线的周期性用于最后的曲率向量积分。对于有端点的弧段及其端帽，不能直接应用 (35.3)。

## 习题

<div data-mb-exercise="ch35-ex01">

**练习 35.1。** 让 $\gamma$ 为 $\mathbb R^3$ 中半径 $R$ 的圆，并取 $\varepsilon<R$。沿圆心方向取第一法基，求 $J$、管体积与侧面积。

</div>

<div data-mb-exercise="ch35-ex02">

**练习 35.2。** 在三维中把两根法基随 $s$ 额外转动角 $\varphi(s)$。指出 $\partial_s E$ 多出的项属于哪个子空间，并说明 $J$ 如何保持不变。

</div>

<div data-mb-exercise="ch35-ex03">

**练习 35.3。** 利用命题 35.1 的逐纤维积分，求关于体积权重 $J(s,z)\,dz$ 的横截面平均位置与 $\gamma(s)$ 的差。对于圆曲线，判断偏移的方向。

</div>

<div data-mb-exercise="ch35-ex04">

**练习 35.4。** 考虑 $\mathbb R^n$ 中长 $\ell$ 的直线段。分开处理中段与两个端点的最近点，给出整个 $\varepsilon$ 邻域的体积。为什么它与闭曲线在 (35.2) 的系数不同？

</div>

<div data-mb-exercise="ch35-ex05">

**练习 35.5。** 用法空间的极坐标 $z=\varepsilon\eta$（$|\eta|=1$）推广三维侧面积公式，说明对 $n\ge3$，闭曲线半径 $\varepsilon$ 的管边界总面积为 $k\omega_k\ell\varepsilon^{k-1}$。

</div>

[查看本章题解](SOLUTIONS.md#第三十五章)
