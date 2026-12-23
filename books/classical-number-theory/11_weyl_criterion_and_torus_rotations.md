# 第十一章　小数部分是不是真的把区间走匀了

把 $n\sqrt2$ 的整数部分擦掉，留下的点会反复穿过单位区间。前一百项看起来分散，不等于在任意短区间里都按长度给出正确频率；要断言真正均匀，需要同一条论证能处理所有区间。Weyl 判据把这些计数改写为旋转指针的平均：每个非零整数频率的指针都抵消，序列才均匀。这个办法还能检验几个坐标放在一起是否均匀，单看每个坐标都过关并不够。

## 11.1　要检验的是所有小盒子的频率

写 $\mathbb T^d=(\mathbb R/\mathbb Z)^d$，用 $[0,1)^d$ 取代表，体积测度归一化为一。称 $x_n\in\mathbb T^d$ 均匀分布，若对任意半开盒 $B=\prod_{j=1}^d[a_j,b_j)$，
$$
\frac1N\#\{1\le n\le N:x_n\in B\}\longrightarrow |B|.
$$
定义 $e(t)=\exp(2\pi\mathrm i t)$，对频率 $k\in\mathbb Z^d$，$e(k\cdot x)$ 不依赖代表的选择。

**定理 11.1（Weyl 判据）。** $x_n$ 均匀分布，当且仅当对每个非零 $k\in\mathbb Z^d$，
$$
\frac1N\sum_{n=1}^N e(k\cdot x_n)\longrightarrow0.
$$

**证明。** 若所有盒频率收敛，先用足够细的有限盒网格对任意连续函数取近似常值；由一致连续性，函数平均与积分都可同时逼近。因此样本平均趋于空间积分，特别地，非零频率的指数积分为零。

反过来，若所有非零频率平均趋零，则对三角多项式，样本平均趋于其常数项，也就是其积分。三角多项式在连续函数中一致稠密：它们含常数、对复共轭封闭且分离环面各点，应用 Stone–Weierstrass 定理即可。由于样本平均与积分对一致范数都不放大，连续函数的平均也收敛。最后，对每个盒子，用连续函数从上下夹住其指示函数，在距盒边界很小的带内允许过渡。左、右两函数的积分差可任意小，因为盒边界是有限个坐标面，体积为零。于是盒频率趋于其体积。$\square$

上面使用连续函数夹逼时，即使序列某些项恰落在边界，也不需要忽略它们；取带状过渡上下界本身就兼容半开区间的约定。

## 11.2　线性绕行只需排除整数关系

**定理 11.2。** 对 $\alpha,\beta\in\mathbb R^d$，序列 $x_n=n\alpha+\beta\bmod\mathbb Z^d$ 均匀分布，当且仅当
$$
k\cdot\alpha\notin\mathbb Z\qquad\text{对所有 }0\ne k\in\mathbb Z^d.
$$
等价地，$1,\alpha_1,\ldots,\alpha_d$ 在 $\mathbb Q$ 上线性无关。

**证明。** 固定一个 $k$。若 $k\cdot\alpha\notin\mathbb Z$，记 $z=e(k\cdot\alpha)\ne1$，几何级数给
$$
\left|\frac1N\sum_{n=1}^N e(k\cdot x_n)\right|
=\frac{|z(1-z^N)|}{N|1-z|}
\le \frac{2}{N|1-z|}.
$$
因此趋零。若 $k\cdot\alpha\in\mathbb Z$，所有项恰等于同一个模为一的数 $e(k\cdot\beta)$，判据失败。整数关系与有理线性相关性可通过清除分母互相转换。$\square$

一维结论就是：步长无理时绕行均匀，有理时只访问有限多个点。多维需要的是**没有整数关系**，而不是每个坐标单独无理。例如 $(n\sqrt2,2n\sqrt2)\bmod1$ 的每个坐标都均匀，但频率 $(2,-1)$ 的指数全为一，整对只沿一个关系子集移动。

对固定的 $k$，几何级数的界是 $O_k(N^{-1})$；若 $k\cdot\alpha$ 非常接近整数，常数会很大。因此不能仅凭这个式子，宣称任意无理转动在任意有限样本长度都已经足够均匀。

## 11.3　习题

<div data-mb-exercise="ch11-ex01">

**1.** 取 $x_n=2n/7+1/14\bmod1$。计算在 $[0,1/2)$ 中的极限频率，并找一个非零 Fourier 频率使 Weyl 平均不趋于零。

</div>

<div data-mb-exercise="ch11-ex02">

**2.** 证明 $(n\sqrt2,n\sqrt3)\bmod1$ 在二维环面上均匀分布。不要只用每个坐标无理来代替所需的整数独立性。

</div>

<div data-mb-exercise="ch11-ex03">

**3.** 若 $\alpha$ 无理，判断 $(n\alpha,n(2\alpha+1/3))\bmod1$ 的两个边缘分布和联合分布。为什么频率 $(2,-1)$ 对这个例子没有立即显示失败，而它的三倍可以？

</div>

<div data-mb-exercise="ch11-ex04">

**4.** 设 $\alpha=p/q+\epsilon$ 无理，$q\ge1$。若 $Nq|\epsilon|\le1/12$，证明 $x_n=n\alpha\bmod1$ 在频率 $q$ 的前 $N$ 项平均实部至少为 $\sqrt3/2$，并解释这和长期均匀性不矛盾。

</div>

<div data-mb-exercise="ch11-ex05">

**5.** 若 $\alpha$ 无理、$m$ 是固定正整数、$r$ 是整数，证明按时间 $n=mj+r$ 取出的子序列 $(mj+r)\alpha\bmod1$ 仍均匀。给出前 $N$ 项的非零 Fourier 平均上界。

</div>

[查看本章题解](SOLUTIONS.md#第十一章)
