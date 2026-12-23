# 第十三章　平均方程忽略的波动，怎样传到慢轨迹

上一章说明，两条慢轨迹在固定时间窗上通常只差 $\sqrt\varepsilon$ 的量级，但这个量级本身不是一种概率分布。若两条系统的平均推动完全相同，它们的波动仍可能因为快状态的停留时间不同而差很多。本章先选一个能把误差传递算清的情形：各状态共享同一个线性反馈，只是在外部推动上有所不同。这样就能把快切换产生的方差和慢方程对不同时间扰动的响应分开计算。

## 13.1 无偏的快推动会留下怎样的协方差

仍用有限不可约生成矩阵 $Q$、平稳律 $\pi$ 和速率 $Q/\varepsilon$ 的快链。固定一个实 $d\times d$ 矩阵 $A$，各模式的方程为
$$
\dot X_t^\varepsilon=AX_t^\varepsilon+b_{J_t^\varepsilon},\qquad
\dot x_t=Ax_t+\overline b,\qquad
\overline b=\sum_i\pi_i b_i ,
$$
两边从同一点出发。这里线性项可无界，但该特定方程有全局解，以下不需要把它代入上章的有界向量场假设。解状态 Poisson 方程 $Q h=b-\overline b$、$\pi h=0$，定义
$$
D=\sum_i\pi_i\sum_{j\ne i}q_{ij}(h_j-h_i)(h_j-h_i)^{\mathsf T}.
\tag{13.1}
$$
$D$ 是半正定的；它用的是修正常量 $h_i$ 的跳跃，而非直接求瞬时驱动 $b_i$ 的边际协方差。

**定理 13.1（固定时刻的慢变量涨落）。** 对固定 $T>0$，
$$
\frac{X_T^\varepsilon-x_T}{\sqrt\varepsilon}
 \ \xrightarrow{\ d\ }\ \mathcal N(0,C_T),\qquad
C_T=\int_0^T e^{A(T-s)}D e^{A^{\mathsf T}(T-s)}\,ds .
\tag{13.2}
$$
只断言固定时刻的分布收敛，不据此宣称整条轨迹已在某个函数空间里收敛。

**证明。** 先用线性系统的传播公式，再计算鞅的特征函数。

## 13.2 将扰动从积分中传过线性系统

写 $W(s)=e^{A(T-s)}$（$0\le s\le T$）。常数变易公式给出
$$
X_T^\varepsilon-x_T=\int_0^T W(s)(b_{J_s^\varepsilon}-\overline b)\,ds .
$$
快链的补偿鞅是
$$
M_t^\varepsilon=h_{J_t^\varepsilon}-h_{J_0^\varepsilon}
-\varepsilon^{-1}\int_0^t(b_{J_s^\varepsilon}-\overline b)\,ds .
$$
将它代回，并用分部积分计算 $\int W(s)\,d h_{J_s^\varepsilon}$。后者由首尾两项与 $\int W'(s)h_{J_s^\varepsilon}\,ds$ 组成，因 $h$ 取有限个值，整个量在固定窗口内有统一界。因此
$$
\frac{X_T^\varepsilon-x_T}{\sqrt\varepsilon}
=-\sqrt\varepsilon\int_0^T W(s)\,dM_s^\varepsilon+O(\sqrt\varepsilon).
\tag{13.3}
$$
在这个模型内，随机快状态的初始选择只来自上述有界项和后面要平均的条件方差，不需单独取静态初值。

## 13.3 在跳跃之前的状态里算指数补偿

任取实向量 $\zeta$。令 $B_t^\varepsilon=\sqrt\varepsilon\int_0^t\zeta^{\mathsf T}W(s)\,dM_s^\varepsilon$，若发生 $i\to j$ 跳跃，其增量是 $\sqrt\varepsilon\,z_{ij}(s)$，其中 $z_{ij}(s)=\zeta^{\mathsf T}W(s)(h_j-h_i)$。对复指数 $e^{i B_t^\varepsilon}$，在状态 $i$ 的相对条件漂移为
$$
L_i^\varepsilon(s)=\frac1\varepsilon\sum_{j\ne i}q_{ij}
 \bigl(e^{i\sqrt\varepsilon z_{ij}(s)}-1-i\sqrt\varepsilon z_{ij}(s)\bigr).
$$
理由是：跳跃以速率 $q_{ij}/\varepsilon$ 乘上指数因子 $e^{i\sqrt\varepsilon z_{ij}}$，而补偿鞅的连续漂移给出最后的线性项。故
$$
e^{i B_t^\varepsilon-\int_0^t L_{J_s^\varepsilon}^\varepsilon(s)ds}
$$
的漂移为零。由于 $z_{ij}$ 有界，$|L_i^\varepsilon(s)|$ 在固定时间窗内有统一上界，所以这个局部鞅在窗内有界，是期望恒为一的鞅。

Taylor 展开给
$$
L_i^\varepsilon(s)=-a_i(s)/2+O(\sqrt\varepsilon),\qquad
a_i(s)=\sum_{j\ne i}q_{ij}z_{ij}(s)^2 .
$$
因 $a_i(s)$ 和其时间导数有界，按每个 $s$ 解 $Qk(s,\cdot)=a(s,\cdot)-\pi a(s,\cdot)$，并取 $\pi$ 均值零，得到一个有界且一阶时间导数有界的正确子。对 $k(s,J_s^\varepsilon)$ 做上章的跳跃补偿，给 $\int_0^T(a_{J_s^\varepsilon}(s)-\pi a(s,\cdot))\,ds\to0$ 于 $L^2$：乘 $\varepsilon$ 后，端点和时间导数项为 $O(\varepsilon)$，鞅项的均方根为 $O(\sqrt\varepsilon)$。同时
$$
\int_0^T \sum_i\pi_i a_i(s)\,ds
=\int_0^T\zeta^{\mathsf T}W(s)D W(s)^{\mathsf T}\zeta\,ds
=\zeta^{\mathsf T}C_T\zeta.
$$
于是指数鞅中的补偿因子有界，并依概率趋到 $\exp(\zeta^{\mathsf T}C_T\zeta/2)$。用其期望恒为一，以及 $|e^{iB_T^\varepsilon}|=1$，得到 $\mathbb E e^{iB_T^\varepsilon}\to\exp(-\zeta^{\mathsf T}C_T\zeta/2)$。在（13.3）中的负号只相当于将 $\zeta$ 换成 $-\zeta$，极限不变。由特征函数连续性定理完成证明。用于更一般多尺度模型的方差与扩散近似见 [Kang、Kurtz 与 Popović](https://arxiv.org/abs/1208.3783)。

## 习题

[查看本章题解](SOLUTIONS.md#第十三章)

<div data-mb-exercise="ch13-ex01">

**练习 13.1。** 两状态对称跳率为 $\lambda$，标量驱动是 $-1,1$，令 $A=0$。计算 $D$ 与 $C_T$，与例题 12.2 的方差尺度比较。

</div>

<div data-mb-exercise="ch13-ex02">

**练习 13.2。** 两状态的非对称跳率为 $a,b$，标量驱动之差为 $\Delta$。直接从正确子与跳率推导 $D$，并与练习 12.3 的慢位移方差极限比较。

</div>

<div data-mb-exercise="ch13-ex03">

**练习 13.3。** 在标量模型取 $A=-\gamma$、$\gamma>0$，快驱动的扩散方差为 $D$。求固定时刻的极限方差，并核对 $\gamma\downarrow0$ 时与没有反馈的情况一致。

</div>

<div data-mb-exercise="ch13-ex04">

**练习 13.4。** 在两个慢维度令 $A=\operatorname{diag}(-\gamma_1,-\gamma_2)$，$\gamma_1,\gamma_2>0$ 且不等，取 $D=d_0vv^{\mathsf T}$，其中 $d_0>0$ 且向量 $v$ 两分量均非零。虽然 $D$ 秩为一，$C_T$ 对 $T>0$ 是否仍只秩一？

</div>

<div data-mb-exercise="ch13-ex05">

**练习 13.5。** 在标量模型且快链不可约时，证明 $D=0$ 当且仅当所有状态的 $b_i$ 相同。

</div>
