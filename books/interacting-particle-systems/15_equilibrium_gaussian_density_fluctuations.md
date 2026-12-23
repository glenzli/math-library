# 第十五章　热方程的旁边，剩下怎样的密度波动

[上一章](14_ring_hydrodynamics_via_martingale_modes.md)把环上的经验密度推向热方程。若把误差乘 $\sqrt N$，就不会再看到确定的密度曲线。对乘积平衡而言，任何单一时刻都像重新看到独立的占据，似乎很容易做中心极限定理。但隔两个时刻的读数来自同一群粒子，两时刻之间不能当成独立抽签。

本章证明任意有限组时刻和探针的联合 Gaussian 极限。计算它的协方差，靠的是单粒热核；证明它确实是 Gaussian，则靠补偿钟的小步和二次变差，并且要证实新噪声没有偷偷依赖开局的随机读数。

## 15.1 取热核反向移动的探针

沿用上一章每边速率 $N^2$ 的环。令初态服从独立 $\operatorname{Bernoulli}(\rho)$ 的乘积平衡，$0<\rho<1$，$\chi=\rho(1-\rho)$。每次交换只是置换独立同分布的读数，因此每个时刻的边缘配置仍然有该乘积分布。定义
$$
Y_t^N(\phi)=\frac1{\sqrt N}\sum_j\phi(x_j)(\eta_t(j)-\rho),\qquad
S_t^N=e^{t\Delta_N},\qquad
\langle g,h\rangle_N=\frac1N\sum_jg_jh_j.
$$
由[第五章](05_exclusion_duality_and_correlations.md)的单粒协方差公式，有
$$
\mathbb E\big[Y_t^N(\phi)Y_s^N(\psi)\big]
=\chi\langle\phi,S_{|t-s|}^N\psi\rangle_N .
$$
这里使用环上单粒热算子自伴随；格点函数的限制在符号里省略。协方差已有极限，但这还没有证明联合 Gaussian。

固定有限组实探针 $\phi_a\in C^1(\mathbb T)$ 和时刻 $t_a\in[0,T]$，$a=1,\ldots,m$。欲求任意线性组合的极限，可把它的各个实权重吸收到相应 $\phi_a$。定义
$$
h_s=\sum_{\{a:s\le t_a\}} S_{t_a-s}^N\phi_a,\qquad
A_N=Y_0^N(h_0),\qquad X_N=\sum_a Y_{t_a}^N(\phi_a).
$$
上一章练习 14.5 的反向热探针也适用于中心化、乘 $\sqrt N$ 的读数。因此
$$
X_N=A_N+M_T,\qquad
M_t=\sum_j\int_0^t d_j(s)\,d\widetilde K_j(s),\qquad
d_j(s)=\frac{h_s(j+1)-h_s(j)}{\sqrt N}\bigl(\eta_{s-}(j)-\eta_{s-}(j+1)\bigr),
$$
其中 $\widetilde K_j(s)=K_j(s)-N^2s$。单个探针只积分到它自己的观察时刻，再相加；有限多个确定端点不影响时间积分且几乎不会碰上钟跳。

## 15.2 新噪声的尺度不随当前站点格局剧变

设 $D=\sum_a\|\phi_a'\|_\infty$。因离散热平均与循环平移交换，且最大范数收缩，$\max_j|h_s(j+1)-h_s(j)|\le D/N$。因此 $|d_j(s)|\le D N^{-3/2}$，且可预测二次变差
$$
B_t=\langle M\rangle_t=\int_0^t\sum_j w_j(s) U_j(s)\,ds,\qquad
w_j(s)=N|h_s(j+1)-h_s(j)|^2,\quad
U_j(s)=(\eta_s(j)-\eta_s(j+1))^2
$$
满足 $0\le B_t\le TD^2$。此处间隔 $s$ 中的 $U_j$ 只用于时间积分。

**命题 15.1（确定性的二次变差近似）。** 置 $b_N=\mathbb E B_T=2\chi\int_0^T\sum_j w_j(s)\,ds$，则
$$
\mathbb E|B_T-b_N|\le \sqrt{3}\,TD^2/\sqrt N.
$$

**证明。** 固定 $s$，两个站点不同的概率是 $2\chi$，所以 $\mathbb E U_j(s)=2\chi$。不共享站点的 $U_j(s),U_k(s)$ 独立；固定 $j$ 至多有三个可能相关的 $k$（包括自身）。各方差、协方差的绝对值至多 $1$，各权重至多 $D^2/N$，故
$$
\operatorname{Var}\left(\sum_j w_j(s)U_j(s)\right)
\le 3 D^4/N.
$$
再用 Cauchy–Schwarz 估计该量的中心化绝对偏差，沿时间积分即得结论。证明没有把不同时刻的配置当作独立样本；所需的独立性仅发生在同一时刻的无共享站点之间。

**引理 15.2（补偿小跳的特征函数）。** 对每个固定实数 $\lambda$、任意开局可测且 $|Z|\le1$ 的随机量 $Z$，在本章模型中有
$$
\mathbb E[Z e^{i\lambda M_T}]-e^{-\lambda^2 b_N/2}\mathbb E Z\longrightarrow0,
$$
其中误差界与 $Z$ 无关。

**证明。** 取 $V_t=\exp(i\lambda M_t+\lambda^2 B_t/2)$。对固定 $N$，有限时间内钟只跳有限次，连续部分由补偿项和 $B_t$ 积分给出。链式法则在钟 $j$ 跳时增加 $V_{t-}(e^{i\lambda d_j}-1)$，而 $M$ 的连续补偿为 $-\sum_j N^2d_j\,dt$，$B$ 的连续项为 $\sum_jN^2d_j^2\,dt$。把跳的增量再次拆为补偿钟积分与漂移，漂移系数恰为
$$
V_{s-}\sum_jN^2\bigl(e^{i\lambda d_j}-1-i\lambda d_j+\lambda^2 d_j^2/2\bigr).
$$
余项的模至多 $|\lambda d_j|^3/6$（实轴上三阶导数模为 $1$）。又 $\sum_j N^2 |d_j|^3\le D N^{-3/2}\sum_j N^2d_j^2\le D^3N^{-3/2}$，且 $|V|\le e^{\lambda^2 TD^2/2}$。乘 $Z$ 后取期望，补偿积分部分为零，因为它从零出发、被积函数有界并适应过去、$Z$ 在初始已知。故 $|\mathbb E[Z V_T]-\mathbb E Z|$ 至多固定常数乘 $N^{-3/2}$。最后把 $V_T$ 中的 $B_T$ 替换成 $b_N$，由命题 15.1 及指数在 $[0,TD^2]$ 上的 Lipschitz 性，期望误差趋零。改乘 $e^{-\lambda^2 b_N/2}$ 即得所求。

## 15.3 联合 Gaussian 极限与常数层

**定理 15.3（平衡密度的有限维涨落）。** 在上述乘积平衡下，任意有限组读数 $(Y_{t_a}^N(\phi_a))_{a=1}^m$ 收敛于一个均值为零的 Gaussian 向量，其协方差为
$$
\Sigma_{ab}
=\chi\int_{\mathbb T}\phi_a(x)(S_{|t_a-t_b|}\phi_b)(x)\,dx.
$$
这里 $S_t$ 是第十四章的连续热平均。结论只宣称有限维分布收敛，不宣称在某个函数空间中的整条噪声路径已收敛。

**证明。** 先把线性组合权重吸收入探针，仍考察 $X_N=A_N+M_T$。$A_N$ 是独立中心化有界变量的三角阵列和，每项不超过 $\|h_0\|_\infty/\sqrt N$，且 $\|h_0\|_\infty$ 受探针上界之和控制。把各项的特征函数在零增量处展开，线性项为零，二阶项为 $-\lambda^2$ 乘该项方差的一半，余项之和为 $O_\lambda(N^{-1/2})$；取对数时额外二阶误差之和为 $O_\lambda(N^{-1})$。所以
$$
\mathbb E e^{i\lambda A_N}
=\exp\bigl(-\lambda^2 a_N/2+o(1)\bigr),
\qquad a_N=\chi\langle h_0,h_0\rangle_N.
$$
对引理 15.2 取 $Z=e^{i\lambda A_N}$，从而 $\mathbb E e^{i\lambda X_N}=\exp(-\lambda^2(a_N+b_N)/2)+o(1)$。这一步不是预设 $A_N$ 与 $M_T$ 有限 $N$ 已经独立。

因 $M$ 的条件初始均值为零、平方等距给 $\mathbb E M_T^2=b_N$，所以 $a_N+b_N=\mathbb E X_N^2$。由已有的两时刻协方差，这是 $\chi\sum_{a,b}\langle\phi_a,S_{|t_a-t_b|}^N\phi_b\rangle_N$。对固定 $t$，$S_t^N\phi$ 一致接近 $S_t\phi$ 的格点取值：对三角模式用第十四章的指数收敛，然后利用两边最大范数收缩和一致多项式逼近。再取 Riemann 和，得方差趋于 $\sum_{a,b}\Sigma_{ab}$。适用于任意实线性组合，故由特征函数连续性定理和 Cramér–Wold 判据得到联合 Gaussian 极限，协方差也可退化。

**例 15.4（常数与余弦不是同一种噪声）。** 对归一化余弦 $\phi(x)=\sqrt2\cos(2\pi x)$，极限两时刻协方差为 $\chi e^{-4\pi^2|t-s|}$，与一个平稳 Ornstein–Uhlenbeck 模式一致。对 $\phi\equiv1$，协方差却总是 $\chi$，因为整个过程共享同一个初态总粒子数。固定总数的平衡消去这一层，而不是让时间久一点再假装它衰减。

## 习题

[查看本章题解](SOLUTIONS.md#第十五章)

<div data-mb-exercise="ch15-ex01">

**练习 15.1（同一速度的两个独立模式）。** 取 $\phi(x)=\sqrt2\cos(2\pi kx)$、$\psi(x)=\sqrt2\sin(2\pi kx)$，$k\ge1$。计算任意两时刻的三个极限协方差，说明不同模式的有限组极限读数何时独立。

</div>

<div data-mb-exercise="ch15-ex02">

**练习 15.2（去掉出发点后看新噪声）。** 对归一化单模式 $\phi$，热衰减速率为 $\lambda>0$。设 $G_0,G_t$ 为两个极限读数，$t>0$。求 $W_t=G_t-e^{-\lambda t}G_0$ 的方差，并说明它和 $G_0$ 是否独立。

</div>

<div data-mb-exercise="ch15-ex03">

**练习 15.3（相邻两边究竟有多相关）。** 对单时刻乘积平衡和 $N\ge4$，取三个相邻站点，计算 $U_j,U_{j+1}$ 的协方差及单边方差。在 $\rho=1/2$ 时，邻边协方差为何变为零？是否所有模型参数下都能忽略它？

</div>

<div data-mb-exercise="ch15-ex04">

**练习 15.4（只留下守恒层）。** 对常数探针 $1$，直接从二项分布推出极限，并和定理 15.3 比对。若初态改为恰有 $k_N$ 个粒子的平衡，且中心减去 $k_N/N$，同一探针给出的是什么？

</div>

<div data-mb-exercise="ch15-ex05">

**练习 15.5（二次变差的热能量）。** 只取一个终点 $T$ 和探针 $\phi$。以 $h_s=S_{T-s}^N\phi$ 从离散能量恒等式直接计算 $b_N$，再求其在定理 15.3 情形下的极限。

</div>
