# 第一百零六章　Hardy 解析函数的径向网格与一致离散 L² 界

上一章使用 Hardy 函数的几乎处处径向极限构造了 Julia 集的外边界测度。但是几乎处处径向收敛本身不能保证在一系列确定的旋转均匀网格上也得到正确的平均；网格样本可能落在异常集合中，或者在逼近边界时过度放大高频。为了研究真实的有限前像点，我们需要一条与网格点数无关的离散稳定性估计。本章从 Taylor 系数的剩余类混叠直接证明这种估计。

## 106.1 Hardy 空间和靠近边界的网格

沿用第20章的圆盘 Hardy 空间 $H^2$，其中解析函数

$$
h(z)=\sum_{k=0}^\infty a_k z^k,\qquad
\|h\|_{H^2}^2=\sum_{k\ge0}|a_k|^2<\infty.
$$

其边界值 $h^*\in L^2(m)$（$m$ 为归一角度测度）具有单侧 Fourier 系数 $a_k$，且 $h(re^{i\theta})\to h^*(e^{i\theta})$ 在 $L^2(m)$ 成立。固定 $c>0$，令 $N\ge1$ 为整数，$\vartheta$ 为任意实角，设

$$
r_N=e^{-c/N},\qquad t_j=\frac{\vartheta+2\pi j}{N},\quad j=0,\ldots,N-1.
$$

此时采样圆周随 $N$ 增长而逼近单位圆，且 $r_N^N=e^{-c}$ 为固定值。我们要控制

$$
\mathcal M_N(h)=\frac1N\sum_{j=0}^{N-1}|h(r_N e^{it_j})|^2,
$$

其中对每个固定 $N$，采样点均严格在单位圆盘内部，即使边界处的函数值未定义也没有问题。

## 106.2 剩余类分组及离散 Parseval

在任何固定半径 $r<1$ 上，Taylor 级数一致绝对收敛，因为由 Cauchy–Schwarz，

$$
\sum_{k\ge0}|a_k|r^k\le
\left(\sum_{k\ge0}|a_k|^2\right)^{1/2}(1-r^2)^{-1/2}.
$$

因此在 $N$ 个网格点上，能够将级数按模 $N$ 的剩余类分组为

$$
h(r_Ne^{it_j})
=\sum_{k=0}^{N-1}r_N^k e^{ik t_j}A_k,\qquad
A_k=\sum_{\ell\ge0}a_{k+\ell N}e^{-c\ell}e^{i\ell\vartheta}.
$$

这里 $e^{i(k+\ell N)t_j}=e^{ik t_j}e^{i\ell\vartheta}$，而 $r_N^{k+\ell N}=r_N^k e^{-c\ell}$。对任意剩余类 $k,l\in\{0,\ldots,N-1\}$，均匀网格的正交关系

$$
\frac1N\sum_{j=0}^{N-1}e^{i(k-l)t_j}=\mathbf1_{\{k=l\}}
$$

成立，从而得到精确离散 Parseval 公式

$$
\mathcal M_N(h)=\sum_{k=0}^{N-1}r_N^{2k}|A_k|^2.
$$

与上一章的连续圆周积分不同，离散等式中每个 $A_k$ 含有全部同余频率；不能把它简单替换为第 $k$ 个 Taylor 系数。

## 106.3 一致采样界及最优常数

对每个 $k$ 使用 Cauchy–Schwarz，

$$
|A_k|^2
\le\left(\sum_{\ell\ge0}|a_{k+\ell N}|^2\right)
\left(\sum_{\ell\ge0}e^{-2c\ell}\right)
=\frac{\sum_{\ell\ge0}|a_{k+\ell N}|^2}{1-e^{-2c}}.
$$

再用 $r_N^{2k}\le1$，并对模 $N$ 剩余类求和，得到

$$
\boxed{\frac1N\sum_{j=0}^{N-1}|h(r_Ne^{it_j})|^2
\le\frac{\|h\|_{H^2}^2}{1-e^{-2c}}.}
$$

该常数只依赖径向参数 $c$，与 $N$ 和旋转角 $\vartheta$ 无关。若 $c$ 在某个正数 $c_0$ 以上变化，则同一常数 $(1-e^{-2c_0})^{-1}$ 仍可适用。

实际上这一常数对于给定 $c,N,\vartheta$ 精确可达。取

$$
h_N(z)=\frac{1}{1-e^{-c-i\vartheta}z^N}.
$$

Taylor 系数只在 $k=\ell N$ 处非零，其值为 $e^{-c\ell}e^{-i\ell\vartheta}$，故 $\|h_N\|_{H^2}^2=(1-e^{-2c})^{-1}$。在采样点，由 $(r_Ne^{it_j})^N=e^{-c+i\vartheta}$，所有样本均等于 $(1-e^{-2c})^{-1}$，所以样本均方与 $\|h_N\|_{H^2}^2$ 的比值恰为 $(1-e^{-2c})^{-1}$。这也说明如果允许 $c\downarrow0$，就不可能在整个 $H^2$ 类中维持同样的有限统一采样常数。

## 106.4 多项式尾部的统一误差

令 $p_L(z)=\sum_{k=0}^L a_k z^k$，$R_L=h-p_L$ 为 Hardy 尾。由前节的采样界，

$$
\frac1N\sum_j|h(r_Ne^{it_j})-p_L(r_Ne^{it_j})|^2
\le\frac{\sum_{k>L}|a_k|^2}{1-e^{-2c}}.
$$

同时连续圆周上的边界尾部也满足

$$
\int|h^*-p_L|^2dm=\sum_{k>L}|a_k|^2.
$$

因而先固定一个较大截断次数 $L$，可以让离散采样误差和连续边界误差同时任意小，并且离散误差对所有 $N,\vartheta$ 一致。这与先在每个网格点取边界极限不同，后者不能控制确定性网格上的异常方向。

作为直接结果，当 $N\to\infty$、$c>0$ 固定时，

$$
\frac1N\sum_j|h(r_Ne^{it_j})|^2\longrightarrow\|h\|_{H^2}^2
$$

且对 $\vartheta$ 一致。证明时把离散均方视为向量的归一化 $\ell^2$ 范数的平方。对于 $h,p_L$，离散范数之差由前一尾界的平方根控制。固定 $L$ 且 $N>L$ 时，$p_L$ 的网格中没有自混叠，由离散正交得均方 $\sum_{k=0}^L |a_k|^2r_N^{2k}$，随 $N\to\infty$ 趋于 $\|p_L\|_{H^2}^2$。最后令 $L\to\infty$，同时真实和截断离散范数都被上一节一致有界，故由平方差估计得到所求极限。若 $c$ 在固定正紧区间 $[c_0,c_1]$ 内变化，尾界由 $c_0$ 控制而有限次数因子 $r_N^k\to1$ 对该区间一致，故结论也对该区间统一。

## 106.5 习题

<div data-mb-exercise="ch106-ex01">

证明固定半径内 $H^2$ Taylor 级数绝对一致收敛，再按模 $N$ 的频率分组，导出本章离散 Parseval 公式。

</div>

<div data-mb-exercise="ch106-ex02">

证明网格半径 $r_N=e^{-c/N}$ 下的一致离散均方界，明确 Cauchy–Schwarz 的两项序列以及求和常数。

</div>

<div data-mb-exercise="ch106-ex03">

核对 $h_N(z)=1/(1-e^{-c-i\vartheta}z^N)$ 的 $H^2$ 范数及网格样本值，证明一致采样界中的常数不能普遍减小。

</div>

<div data-mb-exercise="ch106-ex04">

对 Hardy 函数的有限 Taylor 截断，证明离散采样尾误差与连续边界尾误差同时由系数平方和控制，并说明当 $c$ 有固定正下界时为何统一成立。

</div>

<div data-mb-exercise="ch106-ex05">

证明离散样本均方在 $N\to\infty$ 时趋于 Hardy 范数平方，并说明为何极限对旋转角及固定正紧区间内的 $c$ 一致。

</div>

[本章习题解答](SOLUTIONS.md#第一百零六章)
