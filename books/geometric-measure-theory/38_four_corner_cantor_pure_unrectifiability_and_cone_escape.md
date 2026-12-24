# 第三十八章　四角 Cantor 集有一维长度，为什么哪里都没有切线

把一个正方形只保留四角各四分之一长的子方格，再在每个留下的方格里继续做同样的事。每轮恰好把段长尺度除以四、把份数乘四，因此长度覆叠的总量没有趋向零。但这些小方格没有逐渐排成一条线。这个例子说明，具有正的一维测度和局部一维质量增长，并不意味着能用可数条曲线铺开，也不意味着从某点放大后会产生近似切线。

## 38.1 每个角落分到与边长成正比的质量

令
$$
C=\left\{\sum_{j\ge1}3\varepsilon_j4^{-j}:\varepsilon_j\in\{0,1\}\right\},
\qquad K=C\times C.
$$
第 $n$ 层用 $4^n$ 个边长 $\ell=4^{-n}$ 的四角方格覆盖 $K$。每次在四角等概率选择子格，得到 $K$ 上的概率测度 $\mu$，每个第 $n$ 层方格中的质量为 $4^{-n}$。因所有这些方格的直径都是 $\sqrt2\ell$，直接得到 $\mathcal H^1(K)\le\sqrt2$。

对任意半径 $0<r<1$ 的球，选 $\ell\le r<4\ell$。它在每个坐标上的投影区间长度不到 $8\ell$，最多碰到十个边长 $\ell$ 的网格区间，因此该球碰到至多一百个第 $n$ 层方格。故 $\mu(B(z,r))\le100\ell\le100r$。若 $z\in K$，选包含 $z$ 的一格，边长 $\ell\le r/2$ 且 $\ell>r/8$，该格内的全部质量都在 $B(z,r)$ 里，给出下界 $\mu(B(z,r))\ge r/8$。所以 $\mu$ 在每处确实按尺度一次方增长。由[质量分布法](02_mass_distribution_on_the_cantor_set.md)中的覆盖估计，$0<\mathcal H^1(K)<\infty$；同一个上界还给任何 $E\subset K$ 的 $\mu(E)\le100\mathcal H^1(E)$，对一般子集以相应外测度理解。

## 38.2 两个坐标投影已足以排除整流片

称集合是**纯一维不可整流**的，若它与每个一维 Lipschitz 曲线像的交集都有零 $\mathcal H^1$。这一条件也排除了它和任意可数一维整流集有正长度交集。

**定理 38.1。** $K=C\times C$ 是纯一维不可整流集。

**证明。** $C$ 的第 $n$ 层覆盖总长度为 $2^n4^{-n}=2^{-n}$，所以 Lebesgue 长度为零。任取 Lipschitz 曲线 $\gamma:I\to\mathbb R^2$，令 $E=\{t\in I:\gamma(t)\in K\}$。先对标量坐标函数 $\gamma_1$ 使用[带重数的长度公式](10_lipschitz_curve_area_and_multiplicity.md)：$\int_E |\gamma_1'|\,dt$ 等于一维像上的原像计数积分。像包含于 $C$，所以等式右侧为零，即使个别像点的原像有无穷多。对 $\gamma_2$ 同理，故 $\gamma'=0$ 在 $E$ 上几乎处处。再用向量值曲线的长度公式，得到 $\mathcal H^1(\gamma(E))=0$。只在直线子集上定义的 Lipschitz 参数也可逐坐标作 Lipschitz 延拓，并按有界区间计数，因此结论适用于通常的整流集定义。

关键不是某一个投影很小：例如竖直线的横向投影也是一个点。这里两个独立的投影同时消失，迫使任何被截到的曲线片在两个坐标上的速度都消失。

## 38.3 任意点、任意候选方向都有同尺度的锥外质量

固定 $z\in K$ 与任一过 $z$ 的直线 $L$。取一个包含 $z$ 的第 $n$ 层正方形 $Q$，边长 $\ell$。沿 $L$ 的法方向，$Q$ 的宽度至少为 $\ell$。所以四个角中有一个离 $L$ 至少 $\ell/2$。在那个角上连续选择同一角两次，得到边长 $\ell/16$ 的合法后代方格 $Q'$。对其中任一点 $x$，有
$$
\operatorname{dist}(x,L)\ge \frac\ell2-\frac{\sqrt2\ell}{16}>\frac\ell4,
\qquad |x-z|<2\ell .
$$
因此整格都位于固定张角的双锥 $\{x:\operatorname{dist}(x,L)<|x-z|/8\}$ 之外。方格 $Q'$ 的 $\mu$ 质量为 $\ell/16$，故由前述覆盖估计，在 $r_n=2\ell$ 的尺度上，
$$
\frac{\mathcal H^1\bigl((K\cap B(z,r_n))\setminus
\{x:\operatorname{dist}(x,L)<|x-z|/8\}\bigr)}{r_n}\ge\frac1{3200}.
\tag{38.1}
$$
$n$ 可以任意大，这否定了任何点处的[近似切线条件](11_rectifiable_sets_and_approximate_tangents.md)。下一章再把同一组方格沿斜方向投影：有些方向虽不能给出切线，却会把投影填成实实在在的区间。

## 习题

[查看本章题解](SOLUTIONS.md#第三十八章)

<div data-mb-exercise="ch38-ex01">

**练习 38.1。** 沿第 $n$ 层方格证明 $1/100\le\mathcal H^1(K)\le\sqrt2$。说明为什么用单点作为零直径覆叠不会破坏下界。

</div>

<div data-mb-exercise="ch38-ex02">

**练习 38.2。** 不用积集的一般维数定理，单独计算 $C$ 的 Hausdorff 维数。请给出 $1/2$ 维测度为正的覆盖估计。

</div>

<div data-mb-exercise="ch38-ex03">

**练习 38.3。** 若 $A,B\subset\mathbb R$ 都是 Lebesgue 零测集，用长度公式说明 $A\times B$ 与每一条 Lipschitz 曲线的交集都具有零长度。这个结论需要 $A,B$ 自相似吗？

</div>

<div data-mb-exercise="ch38-ex04">

**练习 38.4。** 对 $z\in K$ 和任一直线 $L$ 复核 (38.1) 的常数。为什么取两层后代已经足够？

</div>

<div data-mb-exercise="ch38-ex05">

**练习 38.5。** 证明 $K$ 中任意连续路径都恒定。再解释为什么仅仅“没有非恒定路径”不能推出纯一维不可整流性。

</div>
