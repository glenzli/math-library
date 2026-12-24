# 第二十三章　沿同一根链反复取样，真正增加了多少构象统计信息

上一章的有限构象误差来自同一时刻独立抽取的若干根链。实际计算中，也可能只模拟一根链很长时间，并沿途记录构象读数。由于 Hookean 弹簧在弹性恢复和热噪声共同作用下有一定记忆，相邻时刻的读数高度相关。记录更多时间点，未必相当于增加相同数目的独立样本。本章在无流平衡的线性模型里精确算出构象二次型的相关函数、连续时间平均误差和等间距离散采样误差，并说明记录间距如何影响有效样本数。

## 23.1 平衡连接向量与二次构象的两种相关

沿用第二十章的无量纲无流模型，构象松弛时间 $\tau>0$：
$$
 dR_t=-\frac1{2\tau}R_t\,dt+\frac1{\sqrt\tau}\,dW_t .
 \tag{23.1}
$$
设初态 $R_0$ 为标准 $d$ 维中心高斯，独立于后续布朗增量。由第二十章的变常数公式，$t\ge s$ 时
$$
 R_t=e^{-(t-s)/(2\tau)}R_s+
 \frac1{\sqrt\tau}\int_s^t e^{-(t-u)/(2\tau)}dW_u .
$$
第二项是独立于过去的中心高斯，协方差为 $(1-e^{-(t-s)/\tau})I_d$。所以每个时刻的 $R_t$ 仍为标准高斯，且各时刻共同高斯，跨时协方差为
$$
 \mathbb E R_tR_s^{\mathsf T}=e^{-|t-s|/(2\tau)}I_d .
 \tag{23.2}
$$
它只依赖时间差；联合过程的所有有限维分布由这些均值和协方差确定，故过程平稳。在线性连接向量上，衰减指数的时间尺度是 $2\tau$。但构象读数是向量分量的乘积，其相关时间不一定相同。

对实对称矩阵 $B$，定义标量构象读数 $g_B(R_t)=R_t^{\mathsf T}BR_t$，其平衡均值为 $\operatorname{tr} B$。

**定理 23.1（构象二次型的精确相关函数）。** 对任意实对称 $B,C$，平衡模型 (23.1) 满足
$$
 \operatorname{Cov}(g_B(R_t),g_C(R_s))
 =2e^{-|t-s|/\tau}\operatorname{tr}(BC).
 \tag{23.3}
$$
特别地，若 $B\ne0$，单个二次型读数的归一化自相关为 $e^{-|t-s|/\tau}$，单侧积分相关时间为 $\tau$。

**证明。** 令 $t\ge s$、$h=t-s$，并记 $\rho=e^{-h/(2\tau)}$。可将 $R_t$ 写成 $\rho R_s+\sqrt{1-\rho^2}G$，其中 $G$ 是独立标准高斯（$h=0$ 时后一项为零）。对 $R_s$ 条件化后，交叉项均值为零，所以
$$
 \mathbb E[g_B(R_t)\mid R_s]=\rho^2 g_B(R_s)+(1-\rho^2)\operatorname{tr} B.
$$
于是与 $g_C(R_s)$ 的协方差等于 $\rho^2\operatorname{Cov}(g_B(R_s),g_C(R_s))$。由上一章 (22.5) 对单个 $A=I$ 的样本，后一协方差为 $2\operatorname{tr}(BC)$，从而得到 (23.3)。若 $s>t$，交换时间和矩阵并利用 $\operatorname{tr}(BC)=\operatorname{tr}(CB)$，仍是同一公式。对 $B=C\ne0$，瞬时方差为 $2\operatorname{tr}(B^2)>0$，故归一化相关为 $e^{-h/\tau}$，其 $h\ge0$ 的积分恰为 $\tau$。

因此不能从连接向量的相关时间 $2\tau$ 直接认为构象二次统计也是 $2\tau$。二次读数的关联来自两个线性因子的共同配对，衰减指数恰加倍，积分时间变成 $\tau$。

## 23.2 连续时间平均的精确协方差

在时间窗 $[0,T]$ 中定义
$$
 \bar g_{B,T}=\frac1T\int_0^Tg_B(R_t)dt,
 \qquad T>0 .
$$
由平稳性，$\mathbb E\bar g_{B,T}=\operatorname{tr}B$。但误差取决于整个窗内的双重时间积分。

**定理 23.2（时间平均的精确误差）。** 对上述平衡模型及实对称 $B,C$，
$$
 \operatorname{Cov}(\bar g_{B,T},\bar g_{C,T})
 =\frac{4\operatorname{tr}(BC)}{T^2}
   \left[\tau T-\tau^2(1-e^{-T/\tau})\right].
 \tag{23.4}
$$
对 $B\ne0$，长时间方差满足
$$
 \operatorname{Var}(\bar g_{B,T})
 \sim\frac{4\tau\operatorname{tr}(B^2)}{T}
 \qquad(T/\tau\to\infty).
 \tag{23.5}
$$

**证明。** 平稳标准高斯的四阶矩有限，故每个时刻的二次型均具有相同有限的二阶矩。由 Cauchy–Schwarz，双时间积分中乘积期望的绝对值在有限时间窗上有可积上界，因此可将协方差与双重积分交换。结合 (23.3)，按 $t\ge s$ 和 $s\ge t$ 分开，再以 $h=|t-s|$ 代换，得到
$$
 \begin{aligned}
 \operatorname{Cov}(\bar g_{B,T},\bar g_{C,T})
 &=\frac{2\operatorname{tr}(BC)}{T^2}
     \int_0^T\int_0^T e^{-|t-s|/\tau}ds\,dt\\
 &=\frac{4\operatorname{tr}(BC)}{T^2}\int_0^T(T-h)e^{-h/\tau}dh .
 \end{aligned}
$$
计算最后的积分为 $\tau T-\tau^2(1-e^{-T/\tau})$，即 (23.4)。当 $T/\tau\to\infty$ 时，括号与 $\tau T$ 的比值趋一，取 $C=B$ 即得 (23.5)。

如果将 (23.4) 的方差与同一个二次型的独立样本平均方差 $2\operatorname{tr}(B^2)/m$ 对比，可定义这一瞬时统计量的连续时间平均有效样本数
$$
 m_{\rm eff}(T)=\frac{T^2}{2[\tau T-\tau^2(1-e^{-T/\tau})]} .
 \tag{23.6}
$$
当 $T\downarrow0$，括号由指数展开为 $T^2/2+O(T^3/\tau)$，所以有效样本数趋一：非常短的时间平均几乎就是一个瞬时样本。当 $T/\tau\to\infty$，$m_{\rm eff}(T)\sim T/(2\tau)$，说明取得相当于独立样本的同等方差，平均需要每 $2\tau$ 长度的持续记录才能再增加约一个有效样本。这里有效样本数是特定二次统计量的方差等效量，并不是声称时间轨迹已变成完全独立的样本集合。

## 23.3 等时间隔采样的方差与有效样本数

若以固定时间间隔 $\Delta>0$ 连续读取 $m$ 次，记
$$
 \widehat g_{B,m,\Delta}=\frac1m\sum_{j=0}^{m-1}g_B(R_{j\Delta}),
 \qquad q=e^{-\Delta/\tau}\in(0,1).
$$
各样本边缘分布相同但互相相关。

**命题 23.3（离散时间平均的方差）。** 对 $B\ne0$，
$$
 \operatorname{Var}(\widehat g_{B,m,\Delta})
 =\frac{2\operatorname{tr}(B^2)}{m^2}
   \left[m+2\sum_{k=1}^{m-1}(m-k)q^k\right].
 \tag{23.7}
$$
其中有限和可化为
$$
 \sum_{k=1}^{m-1}(m-k)q^k
 =\frac{q[(m-1)-mq+q^m]}{(1-q)^2}.
 \tag{23.8}
$$
若 $\Delta$ 固定且 $m\to\infty$，有
$$
 \operatorname{Var}(\widehat g_{B,m,\Delta})
 \sim\frac{2\operatorname{tr}(B^2)}m\frac{1+q}{1-q}.
 \tag{23.9}
$$

**证明。** 由 (23.3)，$m$ 个对角项的协方差为瞬时方差 $2\operatorname{tr}(B^2)$；对每个正整数滞后 $k<m$，有 $2(m-k)$ 个有序样本对相隔 $k\Delta$，各自的协方差为 $2\operatorname{tr}(B^2)q^k$。将这些项全部相加并除以 $m^2$，即得 (23.7)。利用有限几何级数公式及逐项求导得到
$$
 \sum_{k=1}^{m-1}(m-k)q^k=m\sum_{k=1}^{m-1}q^k
     -q\frac d{dq}\left(\sum_{k=1}^{m-1}q^k\right),
$$
化简给 (23.8)。而对于固定 $q\in(0,1)$，有限和除以 $m$ 后趋于 $\sum_{k\ge1}q^k=q/(1-q)$，可由前式或支配收敛得到。代入 (23.7) 即得 (23.9)。

从 (23.9) 看，长序列的有效样本数与 $m(1-q)/(1+q)$ 渐近相等。若再令 $\Delta/\tau\downarrow0$，利用
$$
 \frac{1-e^{-\Delta/\tau}}{1+e^{-\Delta/\tau}}
 \sim\frac{\Delta}{2\tau},
$$
便得到有效样本数与 $m\Delta/(2\tau)$ 同阶，这和连续长时间记录的结果相接。应分清两个极限：固定总时间窗 $T$ 时，令采样越来越密，只会让离散平均逼近该时间窗的连续平均，而不会使它的方差趋零。事实上取 $\Delta=T/m$，(23.7) 未按滞后合并前的形式正是 (23.4) 中双重积分的 Riemann 和，因为核 $e^{-|t-s|/\tau}$ 在紧时间窗连续。这直接证明固定窗的离散方差趋向连续公式。

## 23.4 多根链与同一时间窗怎样分配

如果模拟的 $M$ 根链具有独立初值及布朗扰动，且各自都在平衡，则在每根链上做相同的时间平均再对这 $M$ 个结果取平均，方差为单根链时间平均方差的 $1/M$。例如对整个构象矩阵 $\bar A_T=T^{-1}\int_0^T R_tR_t^{\mathsf T}dt$，各矩元的跨时协方差与无流平衡下的瞬时协方差相比都具有相同的系数 $e^{-|t-s|/\tau}$（可取对称矩阵 $B,C$ 选择相应分量）。故由 (22.4) 和 (23.6) 之间的比例，
$$
 \mathbb E\|\bar A_T-I_d\|_F^2
 =\frac{d(d+1)}{m_{\rm eff}(T)} .
$$
若再对 $M$ 根独立链的矩阵平均，右边进一步除以 $M$。但这里每根链都假定已经处于平稳初态；若初始构象不是平衡分布，还会有初始松弛带来的时间平均偏差，不能直接用无偏公式替代它。这正是为何先将初始瞬态和统计采样波动分别分析，再将误差量合并，比只报告记录了多少个时间步更可靠。

## 23.5 习题

<div data-mb-exercise="ch23-ex01">

**23.1** 平衡模型中取 $d=3,B=I_3$。求 $g_B(R_t)$ 的均值、瞬时方差以及相隔时间 $\tau\log2$ 的两时协方差。

</div>

<div data-mb-exercise="ch23-ex02">

**23.2** 取 $d=2,B=\operatorname{diag}(1,-1)$，连续平均时间窗为 $T=2\tau$。求平均读数方差和 (23.6) 的有效样本数。

</div>

<div data-mb-exercise="ch23-ex03">

**23.3** 对 $d=1,B=(1)$，取 $m=3,\Delta=\tau\log2$。用 (23.7) 求离散平均方差，比较用三根独立瞬时样本的方差。

</div>

<div data-mb-exercise="ch23-ex04">

**23.4** 对固定 $\Delta=\tau\log3$ 的长序列，求 (23.9) 的渐近方差放大倍数以及有效样本数与记录数的渐近比值。为何不能把所有记录直接视为独立样本？

</div>

<div data-mb-exercise="ch23-ex05">

**23.5** 若 $d=3$，用四根相互独立的平衡链，每根链连续平均时间 $T=\tau$，求最终构象矩阵估计的 Frobenius 均方误差，并明确这里的误差公式需要哪些独立与平稳条件。

</div>

[查看习题解答](SOLUTIONS.md#第二十三章)
