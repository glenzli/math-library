# 第五章　把协方差读成频率分布

把每天的读数减去昨天的读数，整条记录里不变的偏移量会被消掉。每隔一天正负交替的成分却不会消失：减去前一天相反的值，反而使幅度加倍。都是在做差分，哪部分被去掉、哪部分被放大，取决于原来波动得有多快。

同样的区别也能从一份协方差表里读出。本章把所有滞后上的协方差合在一起，写成圆周上的一个非负测度。它可以在一整段频率上铺开，也可以把一大块质量集中到某个频率点；后一种情形不能画成一条普通的密度曲线。

## 5.1 不是每张协方差表都有效

以下沿用定义 1.3 的弱平稳性，将序列中心化，使 $\mathbb E X_t=0$。记 $\gamma(k)=\mathbb E[X_tX_{t+k}]$，其中 $k,t\in\mathbb Z$。$\gamma$ 为实偶函数，$\gamma(0)$ 是方差。令 $\mathbb T=\mathbb R/(2\pi\mathbb Z)$，角度可用 $[-\pi,\pi)$ 代表，并记 $m(d\theta)=d\theta/(2\pi)$ 为归一化均匀测度。

对任意有限组复系数 $(c_j)$，由协方差的偶性，
$$
\sum_{j,k}c_j\overline{c_k}\gamma(j-k)
=\mathbb E\left|\sum_j c_j X_j\right|^2\ge0. \tag{5.1}
$$
复系数只是为了能一次写出正弦和余弦；右边仍是非负的实数。把缺失的下标补以零系数，再整体平移，可等价地只检查 $j,k\in\{0,\ldots,n-1\}$ 的向量且 $n$ 任意。满足式（5.1）的实偶函数称为**正半定协方差序列**。这要求每一组线性组合都有非负方差，不能用逐项 $\gamma(k)\ge0$ 代替。

**定理 5.1（圆周上的 Herglotz 表示）。** 实偶函数 $\gamma:\mathbb Z\to\mathbb R$ 满足式（5.1），当且仅当存在有限非负 Borel 测度 $\nu$ 使
$$
\gamma(k)=\int_{\mathbb T}e^{ik\theta}\,\nu(d\theta)\qquad(k\in\mathbb Z). \tag{5.2}
$$
该测度唯一，在 $\theta\mapsto-\theta$ 下对称，且 $\nu(\mathbb T)=\gamma(0)$。当 $\gamma$ 来自弱平稳序列时，称 $\nu$ 为该序列的**谱测度**。

**证明。** 若式（5.2）成立，把它代入式（5.1）的左边，便得到 $\int_{\mathbb T}|\sum_j c_j e^{ij\theta}|^2\,\nu(d\theta)\ge0$。反方向由正半定性出发，对整数 $N\ge1$ 定义
$$
p_N(\theta)=\frac1N\sum_{j,k=0}^{N-1}\gamma(j-k)e^{-i(j-k)\theta}
=\sum_{|h|<N}\left(1-\frac{|h|}{N}\right)\gamma(h)e^{-ih\theta}.
$$
第一式是用 $c_j=e^{-ij\theta}/\sqrt N$ 代入式（5.1），所以 $p_N\ge0$。第二式按 $j-k$ 计数得出，每个差为 $h$ 的有 $N-|h|$ 对。令 $\nu_N=p_Nm$，利用纯指数在整周上的积分，得 $\nu_N(\mathbb T)=\gamma(0)$，并且对每个 $k$，
$$
\int_{\mathbb T}e^{ik\theta}\,\nu_N(d\theta)
=\max\{0,1-|k|/N\}\gamma(k)\longrightarrow\gamma(k).
$$
故 $\int g\,d\nu_N$ 对每个三角多项式 $g$ 都有极限。

说明三角多项式可以一致逼近圆周上的任意连续函数。令
$$
K_N(u)=\frac1N\left|\sum_{j=0}^{N-1}e^{iju}\right|^2.
$$
它是非负三角多项式，$\int K_N\,dm=1$。当代表角度满足 $\delta\le |u|\le\pi$，其中 $0<\delta<\pi$，有限几何和给出 $K_N(u)\le [N\sin^2(\delta/2)]^{-1}$。对连续函数 $f$，令 $(f*K_N)(\theta)=\int f(\theta-u)K_N(u)\,m(du)$，它是三角多项式：换积分变量以后，将 $K_N(\theta-u)$ 展成有限指数和即可。其与 $f$ 的差，在 $|u|<\delta$ 的积分由 $f$ 的一致连续性控制，在其余角度由 $2\|f\|_\infty/[N\sin^2(\delta/2)]$ 控制。先取小 $\delta$ 再取大 $N$，便得到一致逼近。

由于 $\nu_N$ 的总质量固定为 $\gamma(0)$，一致逼近说明 $\int f\,d\nu_N$ 对每个实连续 $f$ 都是 Cauchy 列。其极限 $L(f)$ 是正线性泛函。用《测度与积分》定理 13.6 的紧度量空间情形 Riesz–Markov 表示，得到有限非负测度 $\nu$。分别取 $f$ 为余弦与正弦，便得式（5.2）。任何两个满足式（5.2）的有限测度都在三角多项式上积分相同，因一致逼近也在连续函数上积分相同，从而由同一表示的唯一性相等。把 $\nu$ 反射后，其整数矩从 $\gamma(k)$ 变为 $\gamma(-k)=\gamma(k)$，故反射不改变 $\nu$。取 $k=0$ 得总质量；$\gamma(0)=0$ 时，这个测度就是零测度。

反过来，由谱测度也可直接造出具有给定协方差的实序列，不需要假设它是高斯过程。若 $v=\nu(\mathbb T)>0$，令 $\Theta$ 的分布为 $\nu/v$，另取独立的均匀相位 $U\sim m$。置
$$
X_t=\sqrt{2v}\cos(t\Theta+U).
$$
给定 $\Theta$，对 $U$ 积分可知各期均值为零，$\mathbb E[X_tX_{t+k}\mid\Theta]=v\cos(k\Theta)$，因为余弦乘积中的双相位项平均为零。再取期望得到 $\gamma(k)$。若 $v=0$，取零序列即可。这一构造只保证所需的二阶量，不表示别的同谱序列有相同分布。

## 5.2 密度和原子不是一回事

若 $\nu(d\theta)=p(\theta)m(d\theta)$，则把 $p$ 称为**谱密度**，这里约定密度相对于 $m$，不是相对于未归一化的 $d\theta$。例如，方差为 $v$ 的白噪声谱测度是 $v m$，密度为常数 $v$。这是因为常数的非零阶 Fourier 系数都为零，且式（5.2）有唯一性。

**命题 5.2（绝对可和的协方差有连续谱密度）。** 若弱平稳序列的协方差满足 $\sum_{k\in\mathbb Z}|\gamma(k)|<\infty$，则其谱测度为 $p m$，其中
$$
p(\theta)=\sum_{k\in\mathbb Z}\gamma(k)e^{-ik\theta}
$$
一致收敛到连续非负函数。

**证明。** 绝对可和保证一致收敛。定理 5.1 证明中的 $p_N$ 也一致收敛到 $p$：先截掉绝对值总和任意小的尾部，余下有限项的因子都趋于 $1$。由 $p_N\ge0$ 得 $p\ge0$。逐项积分可知 $p m$ 的整数矩正是 $\gamma(k)$，再用唯一性即得结论。

这一条件不是必要条件；有谱密度而协方差不绝对可和的例子见练习 5.2。另一个不同的现象是根本没有谱密度。若 $X_t=Z$ 对所有 $t$ 成立，且 $Z$ 为均值零、方差 $v>0$ 的随机变量，则 $\gamma(k)=v$ 对所有 $k$ 成立，谱测度是 $v\delta_0$，其中 $\delta_0$ 为集中在频率 $0$ 的单位点质量。单点在 $m$ 下的测度为零，却承载了这里全部的谱质量，所以不存在相对于 $m$ 的密度。这样的零频原子表示一项随样本改变、却在同一条记录里保持不变的随机偏移，不是已经减掉的确定均值。

## 5.3 滤波怎样重新分配波动

第二章按时点配对来算有限滤波的协方差。在频率表示里，同一件事变成把谱乘以一个非负函数。这个结论允许原来有原子，也允许滤波的权重不只有有限项。

**定理 5.3（绝对可和线性滤波的谱）。** 设 $X$ 为均值零的实值弱平稳序列，谱测度为 $\nu$，并设 $(a_j)_{j\in\mathbb Z}$ 为绝对可和的实系数。则
$$
Y_t=\sum_{j\in\mathbb Z}a_jX_{t-j},\qquad A(\theta)=\sum_{j\in\mathbb Z}a_j e^{-ij\theta}
$$
分别在 $L^2$ 与一致范数下收敛。$Y$ 均值为零且弱平稳，其谱测度为
$$
\nu_Y(d\theta)=|A(\theta)|^2\nu(d\theta). \tag{5.3}
$$

**证明。** 因为 $\|X_{t-j}\|_2=\sqrt{\gamma(0)}$ 不依赖 $t,j$，任何有限尾和的 $L^2$ 范数都由 $\sqrt{\gamma(0)}$ 乘相应的 $|a_j|$ 尾和控制。因此定义 $Y_t$ 的和在 $L^2$ 中收敛，也保持均值为零。定义 $A$ 的和一致收敛，仍由绝对可和控制。

对有限截断，可按第二章的配对计算；传到极限是合法的，因为 $L^2$ 内积连续，且双重级数由 $\gamma(0)(\sum_j|a_j|)^2$ 绝对控制。于是
$$
\begin{aligned}
\mathbb E[Y_tY_{t+k}]
&=\sum_{r,s\in\mathbb Z}a_r a_s\gamma(k+r-s)\\
&=\int_{\mathbb T}e^{ik\theta}
     \left(\sum_r a_r e^{ir\theta}\right)
     \left(\sum_s a_s e^{-is\theta}\right)\nu(d\theta)
 =\int_{\mathbb T}e^{ik\theta}|A(\theta)|^2\nu(d\theta).
\end{aligned}
$$
在第二行交换积分与双和，可由 $\sum|a_r a_s|\nu(\mathbb T)<\infty$ 保证。协方差只依赖 $k$，由定理 5.1 的唯一性，这便是 $Y$ 的谱测度。特别地，若 $\nu$ 在角度 $\theta_0$ 有一个原子，经过滤波后，该处质量同样乘以 $|A(\theta_0)|^2$。

**例题 5.4（同样的白噪声，慢的部分留下得更多）。** 第三章的平稳 AR(1) 在 $\phi=1/2$ 时可写为 $X_t=\sum_{j\ge0}2^{-j}\varepsilon_{t-j}$，其中 $\varepsilon$ 是方差为 $v>0$ 的白噪声。求 $X$ 的谱密度，比较频率 $0$ 与 $\pi$ 处的密度，并求总谱质量。

**解。** 权重绝对可和，由几何和，
$$
A(\theta)=\frac{1}{1-\tfrac12 e^{-i\theta}},\qquad
p_X(\theta)=\frac{v}{\tfrac54-\cos\theta}.
$$
所以 $p_X(0)=4v$，$p_X(\pi)=4v/9$，比值是 $9$：用同样宽的很窄频带分别围绕这两点，低频带保留的波动更多。整个圆周上的质量不是某一点的密度，而是 $\operatorname{Var}(X_t)$。因噪声各期正交，可直接算得 $\operatorname{Var}(X_t)=v\sum_{j\ge0}4^{-j}=4v/3$，与第三章的方差公式一致。

## 习题

[查看本章题解](SOLUTIONS.md#第五章)

<div data-mb-exercise="ch05-ex01">

**练习 5.1**　设 $X_t$ 是方差 $v>0$ 的白噪声。对整数 $M\ge2$，取 $Y_t=M^{-1}\sum_{j=0}^{M-1}X_{t-j}$。求谱密度、全部密度零点、自协方差和方差，并说明原点处的密度为何不等于方差。

</div>

<div data-mb-exercise="ch05-ex02">

**练习 5.2**　令 $p(\theta)=\mathbf 1_{\{|\theta|\le\pi/2\}}$，角度用 $[-\pi,\pi)$ 表示。求 $pm$ 的所有整数 Fourier 矩，并证明这些矩不绝对可和。为什么它们仍能作为实值弱平稳序列的自协方差？

</div>

<div data-mb-exercise="ch05-ex03">

**练习 5.3**　设 $X_t=U+A\cos(\omega t)+B\sin(\omega t)+\varepsilon_t$，其中 $0<\omega<\pi$，$U,A,B$ 均值为零、两两不相关，方差依次为 $\tau_0^2,\tau^2,\tau^2$。$\varepsilon$ 是方差 $v>0$ 的白噪声，各 $\varepsilon_t$ 与 $U,A,B$ 均不相关。求 $X$ 的谱测度。对整数 $s\ge1$，求季节差分 $X_t-X_{t-s}$ 的谱，说明在 $\tau>0$ 时何时恰好把两处非零频率的原子都去掉。

</div>

<div data-mb-exercise="ch05-ex04">

**练习 5.4**　给定任意整数 $K\ge0$，构造两个处处严格为正的光滑谱密度，使它们给出的实值弱平稳序列在所有 $|k|\le K$ 的滞后有完全相同的自协方差，却不具有相同的谱测度。

</div>

<div data-mb-exercise="ch05-ex05">

**练习 5.5**　设 $X$ 是均值零的实值弱平稳序列，谱测度为 $\nu$。证明样本平均 $\overline X_N=N^{-1}\sum_{t=1}^{N}X_t$ 总有 $L^2$ 极限，且极限的方差是 $\nu(\{0\})$。何时样本平均在均方意义下趋于零？

</div>
