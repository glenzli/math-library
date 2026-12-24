# 第四十六章　一组几何点为何不能只数一次覆盖球，用每个尺度的增量怎样控制高斯宽度

上一章说明任一个相互远离的有限点集都能给高斯宽度提供下界。反过来，若要控制整个集合的上确界，单一分辨率的覆盖会留下一个难以追踪的小尺度余项。一个更有效的策略是从粗覆盖开始，逐级将每个点替换成更近的代表，再将读数分解成多层增量。每层的增量较短、数量有限，因而可以使用简单的有限高斯最大值界。将这些界累加后，得到覆盖数对数平方根的尺度积分，即 Dudley 型熵上界。我们将完整推导有限维紧集情形，并用几类可计算凸体说明宽度与维数、半径和形状之间的关系。

## 46.1 有限高斯最大值的上界

**引理 46.1（指数矩上界）。** 若 $Z_1,\ldots,Z_M$ 为中心实高斯随机变量，方差至多 $\sigma^2$（不要求独立），且 $M\ge1$，则

$$
 \mathbb E\max_j Z_j\le \sigma\sqrt{2\log M}.
 \tag{46.1}
$$

**证明。** 当 $M=1$ 或 $\sigma=0$，期望为零。其余情形取 $\lambda>0$，
$\max_j Z_j\le\lambda^{-1}\log\sum_j e^{\lambda Z_j}$。由 $\log$ 的凹性与高斯指数矩，

$$
 \mathbb E\max_j Z_j\le
 \frac1\lambda\log\sum_j\mathbb E e^{\lambda Z_j}
 \le\frac{\log M}{\lambda}+\frac{\lambda\sigma^2}{2}.
$$

优化 $\lambda=\sqrt{2\log M}/\sigma$ 即得。证毕。

方差上界只依赖 $\|x-y\|_2$，故它适用于同一个高斯向量对许多不同短增量 $x-y$ 的读数，尽管这些读数往往高度相关。

## 46.2 覆盖数和二进尺度的代表点

令 $T\subset\mathbb R^d$ 非空紧，直径 $D=\operatorname{diam}T>0$（若 $D=0$，宽度为零）。令 $N(T,r)$ 为用中心限制在 $T$ 中的闭 Euclidean $r$ 球覆盖 $T$ 所需最少个数。由紧性有限。对 $r$ 递增，$N(T,r)$ 非增，且 $N(T,D)=1$。

选一点 $x_0\in T$，设 $r_j=2^{-j}D$（$j=0,1,\ldots$）。取 $T_0=\{x_0\}$；对 $j\ge1$，选大小为 $N_j=N(T,r_j)$ 的覆盖中心集 $T_j$。对每个 $x\in T$，取一个代表 $\pi_j(x)\in T_j$ 使 $\|x-\pi_j(x)\|_2\le r_j$，并取 $\pi_0(x)=x_0$。于是

$$
 \|\pi_j(x)-\pi_{j-1}(x)\|_2
 \le r_j+r_{j-1}=3r_j.
 \tag{46.2}
$$

这里无需假设不同尺度的中心集彼此嵌套，也不要求映射 $\pi_j$ 连续。我们只用每个 $x$ 都有覆盖代表，以及所有可能出现的相邻尺度点对是有限集合。

对固定标准高斯向量 $g$，有限望远镜分解给

$$
 \langle g,x-x_0\rangle
 =\sum_{j=1}^J\langle g,\pi_j(x)-\pi_{j-1}(x)\rangle
 +\langle g,x-\pi_J(x)\rangle.
 \tag{46.3}
$$

每层从 $T_{j-1}$ 跳到 $T_j$，代价随尺度缩小，而最后余项由 $\|g\|r_J$ 控制。

## 46.3 Dudley 熵积分

**定理 46.2（有限维高斯宽度的熵上界）。** 对上述非空紧集，

$$
 \boxed{w(T)\le12\int_0^D\sqrt{\log N(T,r)}\,dr.}
 \tag{46.4}
$$

常数十二只是一份由简单二进尺度链得到的通用常数，并不声称最优。

**证明。** 对每层所有满足 (46.2) 的点对 $(u,v)\in T_j\times T_{j-1}$，定义
$M_j=\max\{\langle g,u-v\rangle:\|u-v\|\le3r_j\}$，允许相同点对出现。该集合非空（实际某点的代表对就在其中），其大小至多 $N_jN_{j-1}$，每个读数方差至多 $9r_j^2$。由引理 46.1，

$$
 \mathbb E M_j\le3r_j\sqrt{2\log(N_jN_{j-1})}
 \le6r_j\sqrt{\log N_j}
 \tag{46.5}
$$

因为 $N_{j-1}\le N_j$。由 (46.3) 对 $x\in T$ 取上确界，

$$
 \sup_{x\in T}\langle g,x-x_0\rangle
 \le\sum_{j=1}^J M_j+\|g\|r_J .
$$

取期望，左端等于 $w(T)$（$g$ 中心）；末项因 $\mathbb E\|g\|\le\sqrt d$、$r_J\to0$ 而趋零。令 $J\to\infty$，由 (46.5) 得

$$
 w(T)\le6\sum_{j\ge1}r_j\sqrt{\log N(T,r_j)} .
$$

最后对每个区间 $[r_{j+1},r_j]$，由于覆盖数非增，积分满足

$$
 \int_{r_{j+1}}^{r_j}\sqrt{\log N(T,r)}\,dr
 \ge(r_j-r_{j+1})\sqrt{\log N(T,r_j)}
 =\tfrac12 r_j\sqrt{\log N(T,r_j)}.
$$

求和并允许将积分上限放宽到 $D$，得到 (46.4)。证毕。

在有限维 Euclidean 有界集上该积分有限。例如下一节的体积覆盖界使其在零点附近至多有 $\sqrt{|\log r|}$ 型奇异。这里的证明对任意有限维紧集完整，不需要额外假设高斯过程的样本连续性；内积过程的连续性已经内含。

从另一方向，[上一章](45_gaussian_softmax_comparison_and_sudakov_width.md)的 Sudakov 下界也能直接用覆盖数写出。对任意 $0<r<D$，在 $T$ 中选取一个极大的两两距离严格大于 $r$ 的分离点集。紧性保证任何此类点集有限；逐点贪心选取终会停止（否则有无限分离点，违背紧性）。极大性说明其 $r$ 球覆盖 $T$，故其大小至少 $N(T,r)$。于是若 $N(T,r)\ge2$，

$$
 w(T)\ge\frac{c_0}{\sqrt2}r\sqrt{\log N(T,r)}.
 \tag{46.6}
$$

若覆盖数为一，右端为零而宽度非负，结论仍成立。上下两界的区别是：下界可选择一个尺度，上界则把所有尺度累加；一般不能只用某一个固定尺度就推出同一水平的界。

## 46.4 球、立方体与交叉多面体

若 $T\subset RB_2^d$，$R>0$，可用最大 $r$ 分离集估计覆盖数。它的开半径 $r/2$ 球互不相交，并包含于 $(R+r/2)B_2^d$ 中。比较 Euclidean 体积，若该分离集大小为 $m$，

$$
 m(r/2)^d\kappa_d\le(R+r/2)^d\kappa_d,
$$

故 $m\le(1+2R/r)^d$。由分离集的覆盖性质得到

$$
 N(T,r)\le(1+2R/r)^d.
 \tag{46.7}
$$

代入 (46.4)，用 $D\le2R$，换元 $r=2Ru$，得到某一绝对常数 $C$ 使

$$
 w(T)\le24R\sqrt d\int_0^1\sqrt{\log(1+1/u)}\,du
 \le C R\sqrt d.
$$

末积分有限：在 $u\in(0,1]$ 有 $\log(1+1/u)\le\log 2-\log u$，换元 $u=e^{-v}$ 后被积函数有指数衰减。这是通过熵积分得到球尺度的粗阶界。对球本身，还可直接求其支撑函数 $R\|g\|$：

$$
 R\sqrt{\frac{2d}{\pi}}\le w(RB_2^d)=R\mathbb E\|g\|_2\le R\sqrt d,
$$

其中下界来自 $\|g\|_2\ge d^{-1/2}\sum_i|g_i|$，上界来自 Cauchy–Schwarz。

形状改变时，宽度可以显著不同。对 $\ell^\infty$ 单位球（立方体）$B_\infty^d$，其支撑函数为 $\sum_i|g_i|$，故

$$
 w(B_\infty^d)=d\sqrt{2/\pi}.
$$

对 $\ell^1$ 单位球（交叉多面体）$B_1^d$，支撑函数为 $\max_i|g_i|$，由引理 46.1 用 $2d$ 个读数 $g_i,-g_i$ 得上界 $\sqrt{2\log(2d)}$，由 (45.8) 得 $d\ge2$ 时下界 $c_0\sqrt{\log d}$。三种不同范数球的宽度因几何方向集合而不同。

最后，宽度对于凸包不变，因为线性函数在集合与其凸包上有相同上确界；对于 Minkowski 和，$\sup_{x\in T,y\in S}\langle g,x+y\rangle=\sup_{x\in T}\langle g,x\rangle+\sup_{y\in S}\langle g,y\rangle$，因此 $w(T+S)=w(T)+w(S)$。这让宽度成为一种自然的几何凸体量，而不只是随机测量的统计量。

## 习题

<div data-mb-exercise="ch46-ex01">

**练习 46.1。** 对任意 $M\ge2$，若中心高斯族的方差均不超过四，利用 (46.1) 给出最大值期望上界。相关性是否影响这一证明？

</div>

<div data-mb-exercise="ch46-ex02">

**练习 46.2。** 对 $T=[0,1]\subset\mathbb R$，直接计算高斯宽度；说明 $N(T,r)\le 1+\lceil1/r\rceil$ 对 $0<r\le1$ 给出的熵积分确实有限。

</div>

<div data-mb-exercise="ch46-ex03">

**练习 46.3。** 设 $T$ 在 $\mathbb R^d$ 中有限，有 $m$ 个点且直径不超过 $D$，给出由 (46.4) 推出的简单宽度上界。再用固定参考点及引理 46.1 得到更好的常数界。

</div>

<div data-mb-exercise="ch46-ex04">

**练习 46.4。** 证明两点集合 $T=\{-v,v\}$ 与线段 $\operatorname{conv}T$ 的高斯宽度相同，虽然它们的覆盖数在充分小尺度时不同。

</div>

<div data-mb-exercise="ch46-ex05">

**练习 46.5。** 对两个非空有界紧集 $T,S$，验证 $w(T+S)=w(T)+w(S)$。于是求长方体 $\prod_{i=1}^d[-a_i,a_i]$（$a_i\ge0$）的精确宽度。

</div>
