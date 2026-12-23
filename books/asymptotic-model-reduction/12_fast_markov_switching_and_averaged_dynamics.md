# 第十二章　快速切换的状态，能不能换成一条平均方程

慢变量在每个时刻都由当前模式推动，而模式可能在两个方向不同的推动规则之间反复切换。即使平均起来两个方向大致抵消，也不能只把切换次数加多就宣布误差消失：慢变量在切换过程中自己也在变，收到的推动不再是同一个固定数。本章令一个有限马尔可夫链负责快切换。对每个暂时冻结的慢位置解一个小型线性方程，就能把快速偏差的积分拆成末端变化和一个鞅，并把这两个部分分别控制。

## 12.1 模型固定哪些量，平均哪些量

设有限状态链的生成矩阵为 $Q=(q_{ij})$，其中 $q_{ij}\ge0$（$i\ne j$），各行和为零。链不可约，平稳行向量为 $\pi$，满足 $\pi Q=0$。快链 $J^\varepsilon$ 的生成矩阵是 $Q/\varepsilon$，起始状态可以任意；其条件跳率不随慢位置变化。给每个状态一个向量场 $f_i:\mathbb R^d\to\mathbb R^d$，假设各场有界、连续可微且一阶导数有界。慢变量与平均方程分别是
$$
\dot X_t^\varepsilon=f_{J_t^\varepsilon}(X_t^\varepsilon),\qquad
\dot x_t=\overline f(x_t),\qquad
\overline f(x)=\sum_i\pi_i f_i(x),
\qquad X_0^\varepsilon=x_0 .
$$
两条曲线从同一确定点 $x_0$ 出发。每个有限时间窗内，快链几乎必然只跳有限次，因为它的总跳率被有限常数控制，故第一条方程可逐段按常微分方程拼接，慢位置本身不跳跃。

对每个固定的 $x$，解状态方向上的有限 Poisson 方程
$$
Qh(x,\cdot)=f(x,\cdot)-\overline f(x),\qquad
\sum_i\pi_i h(x,i)=0.
\tag{12.1}
$$
$Qv=0$ 的实解都是常数：取最大状态，用 $(Qv)_i=\sum_{j\ne i}q_{ij}(v_j-v_i)$ 和不可约性把最大值传到全部状态。由 $\pi Q=0$ 和维数，$Q$ 在均值零子空间上可逆。右端逐坐标的平稳均值为零，所以（12.1）唯一可解。这个固定的有限维逆是有界线性映射；因此 $h$ 和其对 $x$ 的一阶导数均有界。

## 12.2 跳变记成鞅，再用慢方程比较近似

**定理 12.1（快切换的均方平均界）。** 对任意固定 $T>0$，存在 $C_T<\infty$ 使 $0<\varepsilon\le1$ 时
$$
\mathbb E\sup_{0\le t\le T}|X_t^\varepsilon-x_t|^2\le C_T\varepsilon .
\tag{12.2}
$$
常数不依赖初始快状态。结论控制固定时间窗，不宣称在任意长的时间上都有同样的界。

**证明。** 沿每次跳变之间的慢轨迹，$h(X_t^\varepsilon,J_t^\varepsilon)$ 的普通导数为 $D_xh\,f$；在 $i\to j$ 的跳跃上则改变 $h(X_t^\varepsilon,j)-h(X_t^\varepsilon,i)$。按条件速率 $q_{ij}/\varepsilon$ 扣掉这部分跳跃的条件漂移，得到平方可积鞅
$$
M_t=h(X_t^\varepsilon,J_t^\varepsilon)-h(x_0,J_0^\varepsilon)
-\int_0^t D_xh(X_s^\varepsilon,J_s^\varepsilon)f_{J_s^\varepsilon}(X_s^\varepsilon)\,ds
-\frac1\varepsilon\int_0^t(Qh)(X_s^\varepsilon,J_s^\varepsilon)\,ds .
$$
具体地，每一个按边计数的跳跃过程减去速率积分是鞅；在它上面乘以跳前的有界差值并求和，即得上式。不同边上的跳不会同时发生，故鞅平方补偿给
$$
\mathbb E|M_T|^2=\frac1\varepsilon\,
 \mathbb E\int_0^T\sum_{j\ne J_s^\varepsilon}
 q_{J_s^\varepsilon,j}|h(X_s^\varepsilon,j)-h(X_s^\varepsilon,J_s^\varepsilon)|^2\,ds
\le C T/\varepsilon ,
$$
向量情形按坐标求和即可。由 Doob 最大不等式，$\mathbb E\sup_{t\le T}|M_t|^2\le4CT/\varepsilon$。

用（12.1）将 $\int_0^t(f_{J_s^\varepsilon}-\overline f)(X_s^\varepsilon)\,ds$ 表为 $\varepsilon$ 乘有界端点差、慢导数的积分以及 $-M_t$。前两项的上确界有固定界，因此这整个积分的上确界平方期望不超过 $C_T\varepsilon$。最后，从两个慢变量的积分方程相减，余下的平均场差由全局 Lipschitz 常数乘 $|X_s^\varepsilon-x_s|$ 控制。Gronwall 不等式给所求上界。更一般的多时间尺度平均与鞅近似可见 [Kang、Kurtz 与 Popović 的论文](https://arxiv.org/abs/1208.3783)。

**例题 12.2（为什么不是均方根 $O(\varepsilon)$）。** 取两状态各以率 $\lambda$ 跳到对方，$f_0=-1,f_1=1$，并从平稳律开始。对快链，速度的自相关为 $e^{-2\lambda|t-s|/\varepsilon}$，因为条件均值在到达当前状态后以速率 $2\lambda/\varepsilon$ 衰减。于是 $x_t=x_0$，
$$
\operatorname{Var}(X_T^\varepsilon)
=2\int_0^T(T-s)e^{-2\lambda s/\varepsilon}\,ds
=\frac{\varepsilon T}{\lambda}-\frac{\varepsilon^2}{2\lambda^2}
(1-e^{-2\lambda T/\varepsilon}).
$$
当 $T>0$ 固定，这确为 $O(\varepsilon)$ 方差，但均方根的领先尺度是 $\sqrt\varepsilon$。平均方程忽略的随机波动通常比它在均值上的偏差更大。

## 习题

[查看本章题解](SOLUTIONS.md#第十二章)

<div data-mb-exercise="ch12-ex01">

**练习 12.1。** 两状态的跳率 $q_{01}=a,q_{10}=b$ 均正，给定某一位置上的两个驱动值 $f_0,f_1$。求平稳平均和满足（12.1）的正确子差 $h_1-h_0$，再写出归一化的两项。

</div>

<div data-mb-exercise="ch12-ex02">

**练习 12.2。** 在上一题让两个驱动为全局常数，从指定状态 $i$ 启动快链。计算 $\mathbb E(X_T^\varepsilon-x_T)$，比较其尺度与（12.2）的均方根尺度。

</div>

<div data-mb-exercise="ch12-ex03">

**练习 12.3。** 将例题 12.2 的对称跳率换成快链之前的非对称 $a,b$，令两个常驱动相差 $\Delta=f_1-f_0$，并从平稳快状态出发。求慢位移的方差除以 $\varepsilon$ 的极限。

</div>

<div data-mb-exercise="ch12-ex04">

**练习 12.4。** 用两个相互不通的吸收状态，构造一个例子说明：删掉不可约性之后，选取某个平稳律作平均，不保证对任意起始状态都成立（12.2）。

</div>

<div data-mb-exercise="ch12-ex05">

**练习 12.5。** 在两状态链令 $f_i(x)=v_i\sin x$，初始位置 $0<x_0<\pi$。写出其平均轨迹的显式公式，并验证该模型的正确子及其一阶导数有界。

</div>
