# 第十四章　快链加性驱动的路径中心极限定理

上一章可以在指定时刻给出平均误差的高斯分布。但如果任务是记录整段缓慢变化的轨迹，知道每个时刻的边缘分布还不够：两段时间内的扰动可能相关，曲线也可能在越来越细的时间格上突然抖动。本章先用分段常数观测向量提取所有时刻的联合极限，再在大小两种时间间隔上分别估计四阶增量。这样得到的是一致拓扑下的连续路径极限，而不只是每张独立的时间切片。

## 14.1 正确子与多时刻的特征函数

沿用[第十二章](12_fast_markov_switching_and_averaged_dynamics.md)的有限不可约生成矩阵 $Q=(q_{ij})$、平稳律 $\pi$ 和速率为 $Q/\varepsilon$ 的链 $J_t^\varepsilon$。设状态向量观测 $b_i\in\mathbb R^d$，$\bar b=\sum_i\pi_i b_i$、$f_i=b_i-\bar b$，任选初始律，不要求其平稳。令 $Qh=f,\ \pi h=0$，并定义
$$
W^\varepsilon(t)=\varepsilon^{-1/2}\int_0^t f_{J_s^\varepsilon}\,ds,\qquad
D=\sum_i\pi_i\sum_{j\ne i}q_{ij}(h_j-h_i)(h_j-h_i)^{\mathsf T}.
$$

**定理 14.1（连续路径中心极限定理）。** 对每个固定 $T>0$，$W^\varepsilon$ 在 $C([0,T];\mathbb R^d)$ 的一致拓扑下依分布趋于 $D^{1/2}B$，其中 $B$ 是标准 $d$ 维 Brownian 运动，$D^{1/2}$ 是非负对称平方根，允许 $D$ 奇异。

**证明。** 定义补偿鞅 $M_t^\varepsilon=h_{J_t^\varepsilon}-h_{J_0^\varepsilon}-\varepsilon^{-1}\int_0^t f_{J_s^\varepsilon}ds$。于是 $W^\varepsilon=-\sqrt\varepsilon M^\varepsilon$ 加一致有界于 $2\sqrt\varepsilon\max_i|h_i|$ 的余项。固定多个读数时刻 $t_l$ 和测试向量 $u_l$，它们对 $\sqrt\varepsilon M^\varepsilon(t_l)$ 的线性组合是
$$
N_T^\varepsilon=\sqrt\varepsilon\int_0^T \xi(s)^{\mathsf T}dM_s^\varepsilon,\qquad
\xi(s)=\sum_l u_l\,\mathbf 1_{\{s\le t_l\}} .
$$
与[第十三章](13_markov_averaging_fluctuations_and_affine_response.md)相同，令 $z_{ij}(s)=\xi(s)^{\mathsf T}(h_j-h_i)$，则 $e^{iN_t^\varepsilon}$ 的相对条件漂移为
$$
L_i^\varepsilon(s)=\varepsilon^{-1}\sum_{j\ne i}q_{ij}
 \left[e^{i\sqrt\varepsilon z_{ij}(s)}-1-i\sqrt\varepsilon z_{ij}(s)\right].
$$
因 $z_{ij}$ 有界，指数补偿 $e^{iN_t^\varepsilon-\int_0^t L_{J_s^\varepsilon}^\varepsilon(s)ds}$ 是有界鞅，期望为一。展开有 $L_i^\varepsilon=-a_i/2+O(\sqrt\varepsilon)$，其中 $a_i=\sum_{j\ne i} q_{ij}z_{ij}^2$ 分段常数。每个分段内解 $Qk=a-\pi a$；补偿鞅公式给中心化时间积分为 $O(\varepsilon)$ 有界端点项减去 $\varepsilon$ 倍一个二阶矩为 $O(1/\varepsilon)$ 的鞅差。因此
$$
\int_0^T L_{J_s^\varepsilon}^\varepsilon(s)ds
\longrightarrow-\tfrac12\int_0^T \xi(s)^{\mathsf T}D\xi(s)\,ds
$$
在概率意义下成立。补偿指数一致有界，用其期望等式即得 $N_T^\varepsilon$ 的特征函数极限。展开积分是 $\sum_{l,j}u_l^{\mathsf T}D u_j\,\min(t_l,t_j)$，所以联合极限正是所求 Brownian 运动的多时刻律；把 $\sqrt\varepsilon M^\varepsilon$ 换成其相反数不改变这个中心高斯律。

## 14.2 四阶增量如何把点连成路径

继续上述证明。令 $s\le t$，$\delta=t-s$。若 $\delta\le\varepsilon$，$|W^\varepsilon(t)-W^\varepsilon(s)|\le \max_i|f_i|\delta/\sqrt\varepsilon$，其四次幂至多 $C\delta^2$。若 $\delta\ge\varepsilon$，余项的增量四次幂至多 $C\varepsilon^2\le C\delta^2$，所以只需估计鞅。在任一坐标上令 $Y_u=\sqrt\varepsilon(M_u^\varepsilon-M_s^\varepsilon)$，从 $Y_s=0$ 起。跳跃大小为 $\sqrt\varepsilon\,\Delta h$；补偿恰消去对 $Y$ 的一阶漂移。于是 $Y^2$ 的漂移有常数上界，而 $Y^4$ 的漂移可由展开其跳跃增量写成
$$
\varepsilon^{-1}\sum_{j\ne i}q_{ij}\left[
6Y^2\varepsilon(\Delta h)^2+4Y\varepsilon^{3/2}(\Delta h)^3+
\varepsilon^2(\Delta h)^4\right]
\le C(Y^2+\varepsilon).
$$
最后一步用 $2\sqrt\varepsilon |Y|\le Y^2+\varepsilon$。每个固定 $\varepsilon$ 下，有限速率链的跳数有 Poisson 上界，足以使这些矩计算可积。先积分平方漂移得 $\mathbb E Y_u^2\le C(u-s)$，再积四阶得 $\mathbb E Y_t^4\le C(\delta^2+\varepsilon\delta)$。对向量合并各坐标，得到统一估计
$$
\mathbb E |W^\varepsilon(t)-W^\varepsilon(s)|^4\le C|t-s|^2.
$$
因此路径律紧：取 $0<\eta<1/4$，第 $m$ 层二进网格上有 $2^m$ 条相邻间隔。由刚得的四阶界，某个间隔上增量超过 $K2^{-m\eta}$ 的概率至多 $CT^2 K^{-4}2^{-m(1-4\eta)}$。所有层求和有限且随 $K\to\infty$ 消失；在余下事件上沿逐级加密的网格拼接，连续路径的 Hölder 半范数有统一界，加上 $W^\varepsilon(0)=0$ 即给 Arzelà–Ascoli 的紧集。紧性和已经确定的各时刻联合极限唯一决定路径律，定理证毕。更一般的状态依赖扩散近似见 [Kang、Kurtz 与 Popović](https://arxiv.org/abs/1208.3783)。

## 习题

<div data-mb-exercise="ch14-ex01">

**习题 14.1。** 两态链的跳转率为 $q_{12}=a>0,q_{21}=b>0$，观测为 $b_1,b_2$。求 $D$，并说明结果在向量观测时可以有多高的秩。

</div>

<div data-mb-exercise="ch14-ex02">

**习题 14.2。** 证明对任意向量 $u$，$u^{\mathsf T}D u=0$ 当且仅当 $u^{\mathsf T}f_i=0$ 对全部状态成立。

</div>

<div data-mb-exercise="ch14-ex03">

**习题 14.3。** 证明任意初始律下 $\sup_{t\le T}|\mathbb E W^\varepsilon(t)|\le 2\sqrt\varepsilon\max_i |h_i|$，并在两态固定初始状态时求精确均值。

</div>

<div data-mb-exercise="ch14-ex04">

**习题 14.4。** 对平稳两态链的标量观测，设 $s=a+b$、瞬时方差 $v=\sum_i \pi_i f_i^2$。用其相关函数直接求 $\operatorname{Var}W^\varepsilon(t)$ 并验证极限。

</div>

<div data-mb-exercise="ch14-ex05">

**习题 14.5。** 用 $\varepsilon^{-\gamma}\int_0^t f_{J_s^\varepsilon}ds$ 代替 $W^\varepsilon(t)$。若 $D\ne0$，分别讨论 $\gamma<1/2$、$\gamma>1/2$ 的路径律。

</div>
