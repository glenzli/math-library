# 第三十三章　随机函数的分量数为什么在对数尺度上呈高斯涨落

上一章已经证明随机函数图的循环点数在平方根尺度上具有 Rayleigh 极限。整张图的分量数则由循环点组成的置换有多少条循环决定，并不等于循环点总数。关键区别在于：给定循环点数后，诱导出的循环核心就是一个均匀置换。因此可以将分量计数还原成一组参数逐渐减小的 Bernoulli 变量之和，并严密说明随机的平方根尺度只给对数长度造成有界误差，最终不影响中心极限定理。

## 33.1 条件在循环点数下，核心是均匀置换

沿用上一章的均匀随机函数 $f:[n]\to[n]$、循环点数 $C_n$、弱连通分量数 $K_n$。记 $P_m$ 为 $m$ 个元素上的均匀随机置换的循环个数。

**命题 33.1（条件置换分布）。** 对每个 $1\le m\le n$，
$$
 \mathcal L(K_n\mid C_n=m)=\mathcal L(P_m),
 \tag{33.1}
$$
其中 $\mathcal L(X)$ 表示随机变量 $X$ 的概率分布。

**证明。** 固定一个大小为 $m$ 的循环点集合 $S\subseteq[n]$。对于任意指定的 $S$ 上的置换 $\pi$，函数在 $S$ 上取值已经由 $\pi$ 决定。剩余节点的选择等价于上一章命题 32.1 中的根树森林：每个根属于 $S$，其他节点沿父点达到一个根，不出现额外有向循环。任意一份这样的森林可以与任意 $S$ 上的置换相配而得到唯一函数，其循环点集合仍恰是 $S$。所以对固定 $S$ 而言，每种置换对应的函数数一致，即给定 $S$ 为循环点集合时，限制到 $S$ 的函数是均匀置换。这一条件事件有正概率，例如让所有非根节点指向任意固定根构造即可。每个弱连通分量对应恰一个核心循环，故条件于 $S$ 时 $K_n$ 的分布就是 $P_m$ 的分布；对所有大小为 $m$ 的 $S$ 条件平均，仍得到同一结论。

## 33.2　置换的循环计数给出 Bernoulli 和的精确表示

对 $m\ge1$，令 $G_m(s)=\mathbb E s^{P_m}$，$0\le s\le1$（作为有限多项式也可取其他形式值）。令 $G_0(s)=1$，表示空置换有零条循环。

**定理 33.2（条件生成函数与矩）。** 有
$$
 G_m(s)=\prod_{j=1}^m\frac{s+j-1}{j}
       =\prod_{j=1}^m\left(1+\frac{s-1}{j}\right).
 \tag{33.2}
$$
若记 $H_m=\sum_{j=1}^m1/j$、$H_m^{(2)}=\sum_{j=1}^m1/j^2$，则
$$
 \begin{aligned}
 \mathbb E(K_n\mid C_n=m)&=H_m,\\
 \operatorname{Var}(K_n\mid C_n=m)&=H_m-H_m^{(2)}.
 \end{aligned}
 \tag{33.3}
$$
整体生成函数为
$$
 \mathbb E s^{K_n}
   =\sum_{m=1}^n \frac mn\frac{(n)_m}{n^m}
                        \prod_{j=1}^m\left(1+\frac{s-1}{j}\right).
 \tag{33.4}
$$

**证明。** 从 $m-1$ 元排列生成 $m$ 元排列，有 $m$ 种唯一可逆的插入方式：让新标号 $m$ 自成一条单元素循环，或将它插到某个旧标号的后面（沿循环方向），后者有 $m-1$ 种。反过来，如果新标号自成循环就删除该循环，否则将它从循环移去并连起其前后节点，就得到唯一原排列与插入位置。这给所有 $m!$ 个排列的等概率构造：均匀选择 $m-1$ 元排列及独立的均匀插入方案。循环个数只在新标号自成循环时增加一，概率为 $1/m$。所以
$$
 G_m(s)=G_{m-1}(s)\left(1-\frac1m+\frac{s}{m}\right).
$$
从 $G_0=1$ 递推得 (33.2)。

每个因子是一枚成功率为 $1/j$ 的 Bernoulli 变量的生成函数。因此若取相互独立的 $B_j\sim\mathrm{Bernoulli}(1/j)$，则 $P_m$ 与 $S_m=\sum_{j=1}^mB_j$ 同分布；也可以在实际逐步插入过程中独立选择方案而直接得到此表示。利用独立性，$S_m$ 的均值为 $H_m$、方差为 $\sum_j(1/j)(1-1/j)=H_m-H_m^{(2)}$。结合命题 33.1，得 (33.3)。再对 $C_n$ 取全期望，代入 (32.2) 的权，得 (33.4)。这给了一个有限精确分布公式，而无需逐个枚举随机函数的分量。

## 33.3　循环核心的随机对数长度具有一致矩界

**定理 33.3（分量数的均值与方差量级）。** 当 $n\to\infty$，
$$
 \mathbb E K_n=\tfrac12\log n+O(1),\qquad
 \operatorname{Var}(K_n)=\tfrac12\log n+O(1).
 \tag{33.5}
$$

**证明。** 先证明 $Z_n=\log(C_n/\sqrt n)$ 的绝对二阶矩有与 $n$ 无关的上界。对 $t\ge0$，若 $m=\lfloor e^{-t}\sqrt n\rfloor\ge1$ 且 $m\le n$（必然满足第二条），则由练习 32.5 得
$$
 \mathbb P(Z_n<-t)\le\mathbb P(C_n\le m)
 \le \frac{m(m+1)}{2n}\le\frac{m^2}{n}\le e^{-2t}.
$$
若 $m=0$，左边事件不可能发生，所以同一界仍成立。对上尾，当 $t\ge\log2$，上一章定理 32.3 的一致尾界直接给
$$
 \mathbb P(Z_n>t)\le e^{-e^{2t}/4}.
$$
在 $0\le t<\log2$ 时至多为一。因此正负两尾统一被足够快的衰减函数控制；由尾积分公式 $\mathbb E |Z_n|^2=\int_0^\infty2t\mathbb P(|Z_n|>t)\,dt$，得该二阶矩一致有界。

调和和初等积分估计给 $\log m\le H_m\le1+\log m$，且 $H_m^{(2)}\le2$（从第二项开始与 $\int_1^\infty x^{-2}dx$ 比较）。从而
$$
 H_{C_n}-\tfrac12\log n
   = Z_n+(H_{C_n}-\log C_n)
$$
的一、二阶绝对矩均一致有界。由 (33.3) 的全期望，$\mathbb E K_n=\mathbb EH_{C_n}=\frac12\log n+O(1)$。全方差公式给
$$
 \operatorname{Var}(K_n)
    =\mathbb E(H_{C_n}-H_{C_n}^{(2)})
       +\operatorname{Var}(H_{C_n}).
$$
第一项仍为 $\frac12\log n+O(1)$，第二项由一致二阶界为 $O(1)$。所以方差的量级和常数也得出。这里没有仅凭 $C_n/\sqrt n$ 的分布收敛去推断对数矩有界；低尾的专门估计是为此所必需的。

## 33.4 中心极限定理与随机长度的消除

**定理 33.4（随机映射分量数的中心极限定理）。** 当 $n\to\infty$，
$$
 \frac{K_n-\frac12\log n}{\sqrt{\frac12\log n}}
      \xrightarrow{\mathrm d}\mathcal N(0,1).
 \tag{33.6}
$$

**证明。** 先讨论固定长度 $m$ 的 Bernoulli 和 $S_m=\sum_{j=1}^mB_j$。令 $X_j=B_j-1/j$，$\sigma_m^2=\sum_{j=1}^m\mathbb E X_j^2=H_m-H_m^{(2)}\sim\log m$，故 $\sigma_m\to\infty$。每个 $X_j$ 中心化且 $|X_j|\le1$，因此 $\mathbb E|X_j|^3\le\mathbb E X_j^2$。对固定实数 $t$，Taylor 展开复指数给
$$
 \mathbb E e^{itX_j/\sigma_m}
 =1-\frac{t^2}{2\sigma_m^2}\mathbb E X_j^2+R_{j,m},
 \qquad |R_{j,m}|\le\frac{|t|^3}{6\sigma_m^3}\mathbb E|X_j|^3.
$$
余项求和的绝对值至多为 $|t|^3/(6\sigma_m)\to0$。各因子偏离一的最大值为 $O(\sigma_m^{-2})$（固定 $t$），偏离一的绝对值之和为 $O(1)$；故用零点附近的复对数展开 $\log(1+w)=w+O(|w|^2)$，二次误差之和趋零。独立性使归一化和的特征函数为这些因子的乘积，所以乘积的对数趋于 $-t^2/2$。由 Lévy 特征函数连续性定理，$(S_m-H_m)/\sigma_m$ 弱收敛到标准正态。

再处理随机长度。命题 33.1 与 (33.2) 说明，可以在一个辅助概率空间上令循环点数 $C_n$ 与整个独立 Bernoulli 序列 $(B_j)_{j\ge1}$ 独立，并以 $S_{C_n}$ 表示 $K_n$ 的分布：给定 $C_n=m$ 时 $S_{C_n}$ 恰为 $S_m$ 的分布。这是分布上的构造，不声称原函数的循环点数与分量数独立。

令 $m_0=\lfloor\sqrt n\rfloor$。固定 $0<\varepsilon<1<M$；由 Rayleigh 极限 (32.3)，可先选 $\varepsilon$ 充分小、$M$ 充分大，使事件 $\varepsilon\sqrt n\le C_n\le M\sqrt n$ 的补事件概率在充分大 $n$ 时任意小。在该事件内，由 $B_j\ge0$，
$$
 |S_{C_n}-S_{m_0}|
 \le\sum_{j=\lfloor\varepsilon\sqrt n\rfloor+1}^{\lceil M\sqrt n\rceil} B_j.
$$
右边的期望为这段调和和，固定 $\varepsilon,M$ 时被一个与 $n$ 无关的常数控制。由 Markov 不等式，除以 $\sqrt{\frac12\log n}$ 之后，这段和超过任一给定正数的概率趋零。结合补事件概率可任意小，得到
$$
 \frac{S_{C_n}-S_{m_0}}{\sqrt{\frac12\log n}}
     \xrightarrow{\mathbb P}0.
$$
最后 $H_{m_0}=\frac12\log n+O(1)$、$\sigma_{m_0}^2=\frac12\log n+O(1)$（由调和和估计且 $m_0/\sqrt n\to1$）。固定长度的中心极限定理与这些确定性的中心、尺度替换给
$$
 \frac{S_{m_0}-\frac12\log n}{\sqrt{\frac12\log n}}
             \xrightarrow{\mathrm d}\mathcal N(0,1).
$$
由 Slutsky 定理将随机长度的概率趋零误差加回，即得 (33.6)。平方根量级的循环核心确实随机，但经过对数之后，它造成的长度差只带来比所关心的 $\sqrt{\log n}$ 涨落更小的误差，这正是条件置换方法发挥作用的地方。

## 习题

<div data-mb-exercise="ch33-ex01">

计算 $m=3$ 时均匀置换的循环数生成函数，列出其三个概率、均值与方差，核对 (33.3) 对应的条件结果。

</div>

<div data-mb-exercise="ch33-ex02">

利用上一章 $n=3$ 的循环点分布以及 (33.4)，计算三点随机函数的弱连通分量数的精确生成函数，求 $K_3=1,2,3$ 的概率。

</div>

<div data-mb-exercise="ch33-ex03">

直接用 (33.4) 证明随机函数图恰有一个弱连通分量的概率为 $\frac1n\sum_{m=1}^n(n)_m/n^m$，然后由上一章的矩极限给出这概率乘以 $\sqrt n$ 的极限。

</div>

<div data-mb-exercise="ch33-ex04">

证明随机函数图的分量数 $K_n$ 与循环点数的协方差非负。当 $n\ge2$ 时，说明它为何严格正（不用中心极限定理）。

</div>

<div data-mb-exercise="ch33-ex05">

由 (33.5) 用 Chebyshev 不等式证明 $K_n/(\frac12\log n)\to1$ 于概率。解释这个结论与 (33.6) 的中心极限定理所描述的涨落尺度有何区别。

</div>
