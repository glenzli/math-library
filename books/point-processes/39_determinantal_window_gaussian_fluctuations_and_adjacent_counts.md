# 第三十九章　一个窗口接近正态，两个相邻窗口可不可以分开看

上一章算出了单个长窗口里的计数方差：点数的期望随长度线性增加，波动方差却只按对数增长。这样小的波动究竟是什么形状？由于点之间并不独立，直接把各位置的指示放进独立中心极限定理是不对的。好在，对一个固定的窗口，点数的生成函数可以改写成若干独立 Bernoulli 变量的生成函数；这些变量隐藏在限制后的核的特征值中。随后再看两个相邻窗口，就会发现这种单窗口表示并不能让两个计数也相互独立。

## 39.1　对单个窗口，独立性藏在特征方向里

给定上一章的核 $K$ 和窗口 $B$，记 $K_B$ 的特征值为 $\kappa_1,\ldots,\kappa_b$，$b=|B|$。由于 $K$ 是正交投影，对任一支撑在 $B$ 的向量 $v$，有 $0\le v^*Kv\le v^*v$，故 $0\le K_B\le I$，全部特征值落在 $[0,1]$。

**命题 39.1（窗口计数的谱分解）。** 窗口计数 $M_B$ 与独立变量 $\sum_{j=1}^b Z_j$ 同分布，其中 $Z_j\sim\mathrm{Bernoulli}(\kappa_j)$。

**证明。** 将上一章的生成函数恒等式中 $B$ 内的 $t_x$ 取为 $z-1$，窗外取零。按窗外单位行展开行列式，得到

$$
\mathbb E z^{M_B}=\det(I_B+(z-1)K_B)
=\prod_{j=1}^b(1-\kappa_j+\kappa_j z).
$$

右边是所述独立和的生成函数，有限支持下相同生成函数给相同分布。特征值 0 和 1 分别给恒为 0 或恒为 1 的项，不涉及随机波动。∎

从独立和可同时读出 $\mathbb E M_B=\operatorname{tr}K_B$ 及 $\operatorname{Var}(M_B)=\operatorname{tr}(K_B-K_B^2)$，与跨窗口边界的算法一致。要强调：$Z_j$ 只是为单个计数构造的同分布表示，不是原来各位置上的留点指示；换成另一个窗口，主子矩阵和这份表示一般都不同。

## 39.2　方差虽小，只要继续增长就足以得到正态极限

设一列有限窗口的方差为 $s^2=\sum_j\kappa_j(1-\kappa_j)$，随系统增大而趋于无穷。由命题可用独立中心化变量 $Z_j-\kappa_j$ 代替计数；它们绝对值都不超过 1，因此 Lindeberg 条件随 $s\to\infty$ 自动满足。更具体地，

$$
\mathbb E|Z_j-\kappa_j|^3
=\kappa_j(1-\kappa_j)[(1-\kappa_j)^2+\kappa_j^2]
\le\kappa_j(1-\kappa_j).
$$

Berry–Esseen 不等式于是给出统一分布函数误差 $C/s$，其中 $C$ 不依赖各特征值。对 Fourier 圆周，取 $r/N\in[\eta,1-\eta]$、$\ell\to\infty$、$\ell\le N/4$。由上一章知道 $s^2=\pi^{-2}\log\ell+O_\eta(1)$，所以

$$
\frac{M_B-(r/N)\ell}{\sqrt{\log\ell}/\pi}
\Longrightarrow \mathcal N(0,1).
$$

用精确 $s$ 作标准化时，Berry–Esseen 给 $O_\eta((\log\ell)^{-1/2})$ 的分布函数误差。对一个固定的小窗口，没有方差趋无穷可用，这个结论不能将离散直方图强行变成正态。

## 39.3　相邻窗口的波动会抵消

取两个相邻的窗口 $B,C$，各长 $\ell$，并要求 $2\ell\le N/4$。它们的并集是一个长 $2\ell$ 的窗口，所以直接从方差求

$$
\begin{aligned}
2\operatorname{Cov}(M_B,M_C)
&=\operatorname{Var}(M_{B\cup C})-\operatorname{Var}(M_B)-\operatorname{Var}(M_C)\\
&=\frac{\log(2\ell)-2\log\ell}{\pi^2}+O_\eta(1).
\end{aligned}
$$

因此 $\operatorname{Cov}(M_B,M_C)=-(2\pi^2)^{-1}\log\ell+O_\eta(1)$，并且相关系数趋于 $-1/2$。这不是对有限窗口的偶然修正：它与两个方差的主要尺度相同。仅把各自的边际正态近似画在图上，再假设它们独立，会明显高估整个长窗口的波动。而仅有单个窗口的正态极限及二阶协方差，也不构成这两个计数的联合正态性证明。

作为对照，若从 $N$ 个格点中等概率地选取 $r$ 个位置，任意指定格点的留点概率仍是 $p=r/N$，总点数也固定。此时长度 $\ell$ 窗口的计数服从超几何分布，方差为

$$
\ell p(1-p)\frac{N-\ell}{N-1}.
$$

在前述比例范围内，这与 $\ell$ 同阶，比 Fourier 投影的 $\log\ell$ 大得多。因此这里的波动抑制来自 Fourier 核的距离结构，而不仅是总量固定。

## 习题

<div data-mb-exercise="ch39-ex01">

取 $N=8,r=4$，窗口为两个相邻位置。写出 $K_B$ 的两个特征值，并用谱分解分别计算窗口空着与两点全选中的概率。

</div>

<div data-mb-exercise="ch39-ex02">

对窗口 $B=E$ 直接用谱生成函数求总点数分布。结果为什么不要求各个位置的留点指示都恒定？

</div>

<div data-mb-exercise="ch39-ex03">

对等概率选取 $r$ 元子集的对照模型，先求两个不同格点的留点指示协方差，再推导超几何计数方差。

</div>

<div data-mb-exercise="ch39-ex04">

若 $r=\lfloor N/2\rfloor$、$\ell=\lfloor N^{1/3}\rfloor$，写出单窗口计数方差的首项与正态极限中可用的渐近标准差。

</div>

<div data-mb-exercise="ch39-ex05">

在两个相邻等长窗口的设定中，求差值 $M_B-M_C$ 的方差首项。若假设两边独立，会高估还是低估这个差值的波动？不需要判断差值的极限分布。

</div>
