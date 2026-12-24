# 第四十八章　Ferrers 图的极限形状：从独立重数画出一条确定曲线

最大部件只告诉我们 Ferrers 图最远的一行伸到哪里。若想看整张图的轮廓，更合适的问题是：在指定的横坐标处，还有多少行够得到这里？这个数是许多大小的重数之和。在未条件化的几何占位模型中，它有简单的平均曲线，却不能只用一个粗糙的方差估计就传到均匀分拆：固定总和的事件本身概率很小。需要先证明偏离平均曲线的概率比它小得多，再用面积恒等式证明坐标轴附近没有遗漏一块可观的质量。这样既得到远离轴处的局部轮廓，也得到整个图的面积意义下的收敛。

## 48.1 轮廓、面积与点态平均

记 $A=\pi^2/6$、$t=\sqrt{A/n}$。在[几何占位](40_integer_partition_boltzmann_geometric_occupancies.md)模型中，令 $X_j$ 为大小 $j$ 的重数。对任意 $x>0$，定义

$$
 N_t(x)=\sum_{jt\ge x}X_j,\qquad F_t(x)=tN_t(x).
$$

这就是把 Ferrers 图横、纵都乘 $t$ 后得到的高度函数，忽略坐标端点上的取值约定。它单调不增，且总面积为

$$
 \int_0^\infty F_t(x)\,dx=t^2\sum_j jX_j=t^2S.
$$

在给定 $S=n$ 的模型中面积因此确定为 $A$。未条件化时，固定 $x>0$，用几何均值和 Riemann 和可得

$$
 t\,\mathbb E_t N_t(x)
 =t\sum_{jt\ge x}\frac{1}{\mathrm e^{jt}-1}
 \longrightarrow f(x):=\int_x^\infty\frac{dy}{\mathrm e^y-1}
 =-\log(1-\mathrm e^{-x}).
$$

积分下端离零有正距离，不需要处理原模型在零处的奇性。事实上，单调的积分夹逼还能给更细的 $\mathbb E_t N_t(x)=f(x)/t+O_x(1)$：整数边界与 $x$ 只差不到 $t$，上下和的差也最多一个端点项。

## 48.2 用指数尾穿过固定总和的条件

对固定的 $x>0$，取实数 $b$ 且 $|b|\le x/2$。从几何变量的对数母函数展开得到

$$
 \log\mathbb E_t\exp\bigl(b(N_t(x)-\mathbb E_tN_t(x))\bigr)
 =\sum_{\substack{jt\ge x\\k\ge1}}
       \frac{\mathrm e^{-jtk}}k(\mathrm e^{bk}-1-bk)
 \le C_x b^2/t.
$$

最后的界由 $|\mathrm e^{bk}-1-bk|\le \tfrac12 b^2k^2\mathrm e^{|b|k}$ 给出；对 $j\ge\lceil x/t\rceil$ 先求和，$\sum_j\mathrm e^{-jtk}\le \mathrm e^{-xk}/(1-\mathrm e^{-t})$，剩下的 $\sum_k k\mathrm e^{-xk/2}$ 可求和。于是对固定 $\varepsilon>0$，选足够小而固定的正 $b$，对正负误差分别用指数 Markov 不等式，得到

$$
 \Pr_t\bigl(t|N_t(x)-\mathbb E_tN_t(x)|>\varepsilon\bigr)
 \le 2\exp(-c_{x,\varepsilon}/t).
$$

这比直接由方差得到的多项式衰减更强。因为[格点局部极限](43_partition_local_limit_and_hardy_ramanujan_asymptotic.md)给 $\Pr_t(S=n)\asymp t^{3/2}$，除以这个条件概率仍趋于零。所以对均匀 $n$ 分拆，在每个固定 $x>0$ 都有 $F_t(x)\to f(x)$（依概率）。

## 48.3 从有限点到整张形状

**定理（Ferrers 极限形状）。** 对均匀 $n$ 分拆，$F_t$ 在 $(0,\infty)$ 的每个紧区间上一致依概率趋于 $f$，且

$$
 \int_0^\infty |F_t(x)-f(x)|\,dx\longrightarrow0
 \quad\text{依概率}.
$$

**证明。** 在一个固定区间 $[a,b]\subset(0,\infty)$ 上，利用 $f$ 的连续性取有限网格，使相邻的 $f$ 值只差任意指定的小量。有限网格上的值同时接近其极限的概率趋一。利用 $F_t,f$ 的单调性，可将任一点夹在相邻网格值之间，得到一致收敛。

又由[分拆积分](40_integer_partition_boltzmann_geometric_occupancies.md)，$\int_0^\infty f=A$，与条件下的图面积相同。先取 $a$ 足够小、$b$ 足够大，使 $\int_{(0,a)\cup(b,\infty)}f$ 任意小；紧区间上的积分误差依概率趋零，而区间外的 $F_t$ 面积是其总面积减去区间内面积。因此区间外的两种面积之和依概率也任意小。这给出全局 $L^1$ 结论，而没有错误要求在零点附近一致逼近一个发散函数。

写 $y=f(x)$，等价于 $\mathrm e^{-x}+\mathrm e^{-y}=1$。它在交换坐标时保持不变，这与 Ferrers 图转置的分布对称一致。曲线也给出 Durfee 正方形的边长首阶：在两坐标相等的地方有 $x=y=\log 2$，对应原图边长约 $(\log 2)/t$。

## 习题

<div data-mb-exercise="ch48-ex01">

对分拆 $(4,2,1)$ 写出乘以 $t$ 后的高度函数，逐段积分验证总面积为 $7t^2$。

</div>

<div data-mb-exercise="ch48-ex02">

直接由 $f(x)=-\log(1-\mathrm e^{-x})$ 证明 $f(f(x))=x$。这给极限曲线哪种对称性？

</div>

<div data-mb-exercise="ch48-ex03">

对固定 $x>0$，用独立重数证明 $\operatorname{Var}_tN_t(x)=O_x(t^{-1})$，并说明单用 Chebyshev 上界为何不足以除以 $\Pr_t(S=n)\asymp t^{3/2}$ 后仍趋零。

</div>

<div data-mb-exercise="ch48-ex04">

设 $D_n$ 是 Ferrers 图的 Durfee 正方形边长。利用固定点附近的轮廓估计，证明 $tD_n\to\log2$（依概率），并注明将实数横坐标换成整数部件阈值的误差。

</div>

<div data-mb-exercise="ch48-ex05">

对 $[a,b]$ 之外的区域 $J$，证明

$$
 \int_J |F_t-f|\le 2\int_J f+\int_a^b|F_t-f|
$$

在给定 $S=n$ 时成立。解释等面积在何处用到。

</div>
