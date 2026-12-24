# 第三十五章　把一根闭曲线包进圆管，体积和重心为什么都不数弯曲次数

一根曲线弯过去，弯内侧的法向薄条会被挤短，弯外侧会变长。只要圆管没有自交，整个圆形横截面仍能把两侧的体积变化对消；更意外的是，虽然单个横截面的质量中心会朝外侧偏，沿整圈积分以后，圆管的重心仍落在原曲线的弧长重心上。这两种抵消用的是不同理由。

## 35.1 法向基可以扭，但体积只看曲率向量

令 $\gamma$ 是 $\mathbb R^n$（$n\ge2$）中光滑嵌入的闭曲线，按弧长 $s$ 参数化，总长 $\ell$。记切向 $T=\gamma'$、曲率向量 $\kappa=T'$，法空间维数 $k=n-1$。在局部取正交法基 $N_1,\ldots,N_k$，写
$$
E(s,z)=\gamma(s)+\sum_{i=1}^k z_iN_i(s),\qquad |z|<\varepsilon.
$$
同[超曲面法向映射](34_parallel_hypersurfaces_and_symmetric_tube_volume.md)的紧性论证，零截面处的弧长方向和完整法空间构成直和，法圆盘束的总映射在一致小半径下为单射，且像正好是距曲线小于该半径的点：每个近点的最近点位移是法向的，而两份最近点会违反单射。不需假定所取的局部法基能一次延续到整条闭曲线。

令 $\kappa_i=\kappa\cdot N_i$。对 $N_i\cdot T=0$ 求导，得到 $N_i'$ 的切分量为 $-\kappa_i T$。它的其他分量都在法空间内，而 $E$ 的 $z_i$ 列恰是全部 $N_i$。计算行列式时，$\partial_s E$ 的法向部分可以从那些列中减掉，仅留下 $T$ 的系数，因此
$$
J(s,z)=1-\sum_i\kappa_i z_i.
\tag{35.1}
$$
全局积表示并非所需；在局部基的交叠处，正交换基保持法圆盘的 Lebesgue 测度，内积 $\sum\kappa_i z_i$ 也不变。选择足够小半径使 (35.1) 为正，就可直接沿一段段弧长作一致的纤维积分。

## 35.2 体积靠每个圆盘对消，重心靠闭曲线对消

记 $\omega_k$ 为 $k$ 维单位球体积。由于法圆盘关于中心对称，(35.1) 中的 $\kappa_i z_i$ 逐纤维积分为零。所以精确得到
$$
\operatorname{Vol}(\operatorname{Tube}_\varepsilon\gamma)
=\omega_k\varepsilon^k\ell .
\tag{35.2}
$$
若 $n=3$，管的侧面参数取 $z=\varepsilon(\cos\theta,\sin\theta)$。因为 $\partial_s N_i$ 的法向部分只给法基的无穷小正交转动，它作用在 $z$ 上时切于同一个法圆周，可从 $\partial_s E$ 减去一个 $\partial_\theta E$ 分量。故侧面面积因子为 $\varepsilon(1-\sum_i\kappa_i z_i)$，积分后面积为 $2\pi\varepsilon\ell$。管不自交时无需知道曲线打结的方式就能计算这些量；但可允许的最大半径会受曲线不同段彼此接近的程度限制。

**命题 35.1（圆管的重心）。** 在同一个法向单射半径内，
$$
\frac{\int_{\operatorname{Tube}_\varepsilon\gamma}x\,dx}
{\operatorname{Vol}(\operatorname{Tube}_\varepsilon\gamma)}
=\frac{1}{\ell}\int_0^\ell\gamma(s)\,ds .
\tag{35.3}
$$

**证明。** 用 (35.1) 对 $E(s,z)$ 加权积分。只含一个 $z_i$ 的项由对称性消失。二次项的混合积分在 $i\ne j$ 时为零，而各对角积分相同，极坐标给出
$$
\int_{|z|<\varepsilon}z_i^2\,dz
=\frac{\omega_k\varepsilon^{k+2}}{k+2}.
$$
故每个 $s$ 的积分向量为
$$
\omega_k\varepsilon^k\gamma(s)
-\frac{\omega_k\varepsilon^{k+2}}{k+2}\kappa(s).
$$
第二项在某个单独横截面上通常不为零。沿闭曲线积分，$\int_0^\ell\kappa(s)\,ds=T(\ell)-T(0)=0$，再除以 (35.2) 即得重心等式。$\square$

闭合在这里并非用于证明圆盘奇函数的对称零积分；它用在最后一笔曲率向量的积分上。因此弧段加上端帽时，不能把 (35.3) 原样套到非对称的弯管上。

## 习题

<div data-mb-exercise="ch35-ex01">

**练习 35.1。** 让 $\gamma$ 为 $\mathbb R^3$ 中半径 $R$ 的圆，并取 $\varepsilon<R$。沿圆心方向取第一法基，求 $J$、管体积与侧面积。

</div>

<div data-mb-exercise="ch35-ex02">

**练习 35.2。** 在三维中把两根法基随 $s$ 额外转动角 $\varphi(s)$。指出 $\partial_s E$ 多出的项属于哪个子空间，并说明 $J$ 如何保持不变。

</div>

<div data-mb-exercise="ch35-ex03">

**练习 35.3。** 从命题 35.1 的逐纤维积分，求以体积权重 $J(s,z)\,dz$ 读出的横截面平均位置与 $\gamma(s)$ 之差。在一条圆上，其方向指向圆心还是外侧？

</div>

<div data-mb-exercise="ch35-ex04">

**练习 35.4。** 考虑 $\mathbb R^n$ 中长 $\ell$ 的直线段。分开处理中段与两个端点的最近点，给出整个 $\varepsilon$ 邻域的体积。为什么它与闭曲线在 (35.2) 的系数不同？

</div>

<div data-mb-exercise="ch35-ex05">

**练习 35.5。** 用法空间的极坐标 $z=\varepsilon\eta$（$|\eta|=1$）推广三维侧面积公式，说明对 $n\ge3$，闭曲线半径 $\varepsilon$ 的管边界总面积为 $k\omega_k\ell\varepsilon^{k-1}$。

</div>

[查看本章题解](SOLUTIONS.md#第三十五章)
