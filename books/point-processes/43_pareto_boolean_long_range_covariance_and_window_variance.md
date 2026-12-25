# 第四十三章　大粒子很少，为什么却支配覆盖率的方差

绝大多数粒子并不大，但如果粒径的尾部按幂律下降，同一个罕见粒子就能同时碰到相隔很远的两处。单点覆盖率仍由平均体积决定，观察窗口变大后也仍能估准这个比例。不同的是误差消失的速度。本章以精确的 Pareto 半径为例，先从两个球相交的体积算出远距离协方差，再分清慢幂律、临界对数与标准体积方差三种情形。

## 43.1 半径重尾如何变成空间协方差

沿用[第四十二章](42_unbounded_boolean_grains_second_moment_and_clt.md)的 Poisson 球覆盖模型。半径 $R\ge1$，并假设 $\Pr(R>r)=r^{-\alpha}$ 对 $r\ge1$ 成立，其中 $\alpha>d$。令 $v_d=|B_1|$，则平均体积 $m=v_d\alpha/(\alpha-d)<\infty$。取单位向量 $e$，记
$$
J(u)=|B_u\cap(B_u+e)|,\qquad
c_{\alpha,d}=\alpha\int_{1/2}^\infty J(u)u^{-\alpha-1}\,du.
$$
两个等半径球的中心距离为一，所以 $J(u)=0$ 对 $u\le1/2$ 成立，并且 $0<J(u)\le v_d u^d$ 对 $u>1/2$ 成立。由 $\alpha>d$ 知道这个常数严格正且有限。

**命题 43.1（远处重叠的精确幂）。** 若 $\rho=\|h\|\ge2$，则 $q(h)=c_{\alpha,d}\rho^{d-\alpha}$。设 $\beta=\alpha-d>0$，$k=\lambda e^{-2\lambda m} c_{\alpha,d}$，协方差满足
$$
C(h)\sim k\|h\|^{-\beta}\qquad(\|h\|\to\infty).
$$

**证明。** 利用旋转不变性，将两球中心之差设为 $\rho e$。给定半径 $r$，同时按 $\rho$ 缩小空间得到重叠体积 $\rho^d J(r/\rho)$。半径密度为 $\alpha r^{-\alpha-1}$，且 $r<\rho/2$ 时重叠为零。取 $u=r/\rho$；当 $\rho\ge2$ 时，积分从 $u=1/2$ 开始，与原本半径不小于一的限制一致。于是得到 $q(h)$ 的精确公式。在 $C(h)=e^{-2\lambda m}(e^{\lambda q(h)}-1)$ 中，$q(h)\to0$，指数一阶展开即得。$\square$

**例 43.2（一维的重叠常数）。** 半径为 $R$ 的区间长 $2R$，两个平移区间相交的长度为 $(2R-\rho)_+$。当 $\rho\ge2$ 时，
$$
q(\rho)=2\int_{\rho/2}^\infty\Pr(R>u)\,du
=\frac{2^\alpha}{\alpha-1}\rho^{1-\alpha}.
$$
相较于单个半径的尾概率，相关的幂次少了一，因为长粒子既有较大覆盖体积，又能同时覆盖更远的两个位置。

## 43.2 未到可积阈值：长距离对贡献主要误差

令 $W=[0,1]^d$、$W_L=L W$，$\widehat p_L$ 是覆盖比例。若 $d<\alpha<2d$，则 $0<\beta<d$，有
$$
\lim_{L\to\infty}L^\beta\operatorname{Var}(\widehat p_L)
=k\int_W\!\int_W \|x-y\|^{-\beta}\,dx\,dy.
$$
由窗口方差公式，把坐标缩小 $L$ 倍，得到 $\operatorname{Var}(\widehat p_L)=\int_W\!\int_W C(L(x-y))\,dx\,dy$。对 $x\ne y$，$L^\beta C(L(x-y))$ 逐点趋于 $k\|x-y\|^{-\beta}$。由于协方差在近处有界、在远处由命题 43.1 给幂律上界，缩放后可统一由一个常数倍 $\|x-y\|^{-\beta}$ 支配。其可积性恰来自 $\beta<d$：对角附近按距离积分得到 $\int_0^1 r^{d-1-\beta}\,dr<\infty$。所以支配收敛给结论。右边依赖窗口几何；在一维单位区间，其积分为
$$
2\int_0^1 (1-r)r^{-\beta}\,dr=\frac{2}{(1-\beta)(2-\beta)}.
$$

## 43.3 临界距离：每个数量级都留下同样的方差

当 $\alpha=2d$ 时，$\beta=d$，上面的对角积分不再可积。记 $s_{d-1}$ 为 $\mathbb R^d$ 单位球面的表面积（$d=1$ 时取两点的计数 $2$）。这时有
$$
\operatorname{Var}(\widehat p_L)\sim k\,s_{d-1}\,L^{-d}\log L.
$$
证明仍用窗口重叠公式，但保持物理距离，不先缩小。对 $L$ 充分大，$\int_{\|h\|\le L}C(h)\,dh$ 与 $k s_{d-1}\log L$ 渐近相等：切掉一段固定小半径，外部用 $\rho^{d-1}C(\rho e)\sim k/\rho$ 比较径向积分。窗口权重 $\prod_i(1-|h_i|/L)_+$ 以一为上界且支撑包含于半径 $\sqrt d\,L$ 的球。对任意固定 $0<\eta<1$，它在半径 $\eta L$ 的球内至少为 $(1-\eta)^d$。这两个球的积分除以 $\log L$ 都趋于同一常数；最后令 $\eta\downarrow0$，得到临界公式。$\log L$ 的含义正是把近邻与整个窗口之间的每一段对数尺度都加进来了。

若 $\alpha>2d$，$\mathbb E V^2<\infty$，上一章给 $\operatorname{Var}(\widehat p_L)\sim\Gamma L^{-d}$，并确实有平方根体积的高斯极限。反过来，在慢幂律和临界两种情况下，本章给出的是精确方差尺度，不自动确定哪个归一化下会有非退化弱极限。极大的罕见球可能对方差贡献显著，却在许多典型窗口里没有出现；控制这种分离需要比两点协方差更多的信息。

延伸阅读：[重尾随机粒子场的非线性函数的尺度极限](https://arxiv.org/abs/2212.12203)研究长程依赖下弱极限的进一步问题。方差比较和极限分布定理应当分别使用，不宜互相代替。

## 43.4 习题

<div data-mb-exercise="ch43-ex01">

**练习 43.1。** 一维半径 Pareto 指数为 $\alpha=3/2$，中心强度为 $\lambda$。求单点覆盖率、远距协方差主项，并写出 $\operatorname{Var}(\widehat p_L)$ 的主项。

</div>

<div data-mb-exercise="ch43-ex02">

**练习 43.2。** 在一维临界情形 $\alpha=2$，求窗口方差中 $L^{-1}\log L$ 的系数。与把每个单位长度当独立试验的朴素估算相比，漏掉了什么？

</div>

<div data-mb-exercise="ch43-ex03">

**练习 43.3。** 在二维，分别取 $\alpha=3,4,5$。比较三个覆盖率方差的数量级，并指出哪一种可直接使用上一章的中心极限定理。

</div>

<div data-mb-exercise="ch43-ex04">

**练习 43.4。** 一维固定半径 $R=3$ 的模型与指数 $\alpha=3/2$ 的标准 Pareto 模型取相同的 $\lambda$。比较单点覆盖率和覆盖率方差的渐近数量级。能仅用单点覆盖率区分这两个模型吗？

</div>

<div data-mb-exercise="ch43-ex05">

**练习 43.5。** 将第 43.1 节的粒径乘以 $a>0$，中心强度改为 $\lambda/a^d$。证明单点覆盖率不变，协方差变为原来的 $C(h/a)$。若 $\beta=\alpha-d$，远距离协方差系数因此怎样变化？

</div>

[查看本章题解](SOLUTIONS.md#第四十三章)
