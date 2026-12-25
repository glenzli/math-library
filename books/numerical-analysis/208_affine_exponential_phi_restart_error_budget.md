# 第二百零八章 常量源项的指数作用、Phi 函数与分段重启误差

上一章仅考虑齐次线性演化，对常量源项 $y'=Ay+b$，稳态或许不存在，矩阵 $A$ 也可能奇异。这时不应把积分写成需要 $A^{-1}$ 的形式再强行求逆。整函数 $\varphi_1$ 及一个增广线性系统能直接表达常量源项的指数作用。当时间较长而 Krylov 小空间不能一次覆盖全过程时，则必须把每一段求解误差正确传播至最终时刻。

## 208.1 奇异矩阵也能使用的源项函数

设 $A\in\mathbb R^{n\times n}$、$u,b\in\mathbb R^n$，初值问题

$$
y'(t)=Ay(t)+b,\qquad y(0)=u .
$$

通过常数变易或直接微分，精确解为

$$
y(t)=e^{tA}u+\int_0^t e^{(t-s)A}b\,ds .
$$

定义整函数（在复平面各处都解析）

$$
\varphi_1(z)=\sum_{j=0}^\infty\frac{z^j}{(j+1)!}
=
\begin{cases}
(e^z-1)/z,&z\ne0,\\
1,&z=0.
\end{cases}
$$

有限维矩阵函数按绝对收敛的幂级数定义。因为指数幂级数在有界时间区间上一致绝对收敛，可逐项积分，得到

$$
y(t)=e^{tA}u+t\varphi_1(tA)b .
$$

恒等式 $tA\varphi_1(tA)=e^{tA}-I$ 对所有矩阵成立；仅当 $A$ 可逆时才能据此写出 $t\varphi_1(tA)=A^{-1}(e^{tA}-I)$。即使可逆，在小特征值方向先作 $e^{tA}-I$ 的相消再求逆也可能丢失有效数字。对小矩阵或小参数，可直接通过级数、稳定的标量指数减一函数或适合的矩阵函数算法计算 $\varphi_1$。

## 208.2 两种不必求逆的 Krylov 构造

一种做法是增广系统。令

$$
\mathcal A=\begin{pmatrix}A&b\\0&0\end{pmatrix},\qquad
\mathcal u=\begin{pmatrix}u\\1\end{pmatrix}.
$$

若 $Y'=\mathcal AY$，$Y(0)=\mathcal u$，则末分量恒为1，上部恰满足原仿射方程。由唯一性可知 $e^{t\mathcal A}\mathcal u=(y(t)^T,1)^T$。所以第207章的指数作用方法和缺陷误差公式可直接应用于增广系统；取前 $n$ 个分量的误差范数不超过增广向量的总误差范数。该认证应使用 $\mathcal A$ 的传播界，不能因为 $A$ 耗散就假定增广系统同样耗散。

另一种做法是分别用初值 $u$ 和源项 $b$ 建立 Krylov 空间。如果 $b\ne0$，从 $v_1=b/\beta$ 得到 Arnoldi 压缩 $H_m$，其中 $\beta=\|b\|_2$。近似源项响应为

$$
z_m(t)=\beta t V_m\varphi_1(tH_m)e_1 .
$$

它的初值为零，并满足小系统的积分关系和微分关系

$$
z'_m(t)=\beta V_me^{tH_m}e_1=\beta V_m\bigl(I+tH_m\varphi_1(tH_m)\bigr)e_1 .
$$

用 $b=\beta V_me_1$ 和 Arnoldi 关系就得到原仿射方程的缺陷

$$
r_b(t)=Az_m(t)+b-z'_m(t)
=\beta h_{m+1,m}v_{m+1}\,t e_m^T\varphi_1(tH_m)e_1 .
$$

若 $H_m$ 恰好闭合于不变空间，缺陷为零，源项响应精确。否则假定原矩阵仍有 $\|e^{tA}\|_2\le e^{t\omega}$ 的传播界，源项响应的误差不超过

$$
\beta |h_{m+1,m}|\int_0^t e^{(t-s)\omega}s |e_m^T\varphi_1(sH_m)e_1|\,ds.
$$

取 $L\ge\|H_m\|_2$，上一章 Hessenberg 的零矩同样适用。因为 $(m+k)!\ge m!k!$，级数给

$$
s|e_m^T\varphi_1(sH_m)e_1|
\le\frac{s^mL^{m-1}}{m!}e^{sL},
$$

从而源项贡献的误差界为

$$
\beta |h_{m+1,m}|\,e^{t\max(\omega,L)}
\frac{L^{m-1}t^{m+1}}{(m+1)!}.
$$

约定 $m=1$ 时 $L^0=1$；若 $b=0$ 则源项精确为零无需建立此空间。初值空间的指数误差仍用第207章单独控制，两项相加给完整解的误差。此构造可以分别选择初值和常量源项空间的大小，代价是可能需要两套原矩阵作用。

## 208.3 每一段的本地误差如何传播

考虑分段时刻 $0=t_0<t_1<\cdots<t_N=T$，令 $h_j=t_{j+1}-t_j$。固定常量源项 $b$ 时，精确的一步仿射流映射为

$$
\Phi_h(v)=e^{hA}v+h\varphi_1(hA)b .
$$

计算过程从近似 $\widehat y_0$ 开始，每一步重新建立 Krylov 空间，得到 $\widehat y_{j+1}$，并认证以当下实际输入为初值的局部误差

$$
\|\widehat y_{j+1}-\Phi_{h_j}(\widehat y_j)\|_2\le\epsilon_j .
$$

局部误差证书仅针对该步真实输入，并不假设前一步已经精确。设 $E_j=\|y(t_j)-\widehat y_j\|_2$。

**定理（仿射演化的分段误差预算）。** 若 $\|e^{sA}\|_2\le e^{s\omega}$ 对 $s\ge0$ 成立，则

$$
E_N\le e^{T\omega}E_0+
\sum_{j=0}^{N-1}e^{(T-t_{j+1})\omega}\epsilon_j.
$$

**证明。** 原仿射解与以近似值为起点的精确流之差，是齐次响应 $e^{h_jA}(y(t_j)-\widehat y_j)$，因为两者的常量源项相同。因此 $E_{j+1}\le e^{h_j\omega}E_j+\epsilon_j$。从 $j=0$ 展开这个递推，每一步的后续指数乘积为 $e^{(T-t_{j+1})\omega}$，即得结论。证毕。

若 $\omega\le0$，误差预算可简单取 $E_0+\sum_j\epsilon_j$，而负的 $\omega$ 还允许利用早期误差的衰减。若 $\omega>0$，早期误差可能被放大，不能直接将局部误差相加。比如 $E_0=0$ 且想认证终点绝对误差不超过 $\tau$，一组充分的先验分配为

$$
\epsilon_j\le\frac{\tau}{N}\exp(-(T-t_{j+1})\omega).
$$

对自适应分步，不必先知道 $N$，但可以逐步维护已经消耗的预算及剩余经认证的数值工作；不应因为每步都用同一个名义容差就声称全局容差相同。

## 208.4 两个检验和一个容易遗漏的误差来源

若 $A=0$，理论解退化为 $y(t)=u+tb$，而 $\varphi_1(0)=1$，所以两个 Krylov 构造都可正确处理这个奇异极端。若 $A$ 有零特征值，源项在零空间方向可不断线性增长，此时求平衡解再指数衰减的做法不一定有意义。

局部误差证书还必须针对实际数值输入、包括实际用到的源项。如果代码使用 $\widetilde b$ 代替 $b$，且已知 $\|\widetilde b-b\|_2\le\delta_b$，则除了近似指数和局部源项函数的误差外，还有这两份精确仿射流本身的差：

$$
\|\Phi_h(v)-\widetilde\Phi_h(v)\|_2
\le\delta_b\int_0^h e^{s\omega}\,ds .
$$

当 $\omega\ne0$ 时积分为 $(e^{h\omega}-1)/\omega$，当 $\omega=0$ 时为 $h$。应将其并入每一步的误差预算；如果 $A$ 也有未认证的计算偏差，则还要另外控制矩阵作用误差，不能由本章的常量源项结论自动覆盖。

## 习题

<div data-mb-exercise="ch208-ex01">

设 $A=\operatorname{diag}(0,-2)$、$u=(1,1)^T$、$b=(3,2)^T$。计算任意 $t\ge0$ 的真解，并分别写出 $e^{tA}u$ 与 $t\varphi_1(tA)b$。说明能否直接使用逆矩阵公式。

</div>

<div data-mb-exercise="ch208-ex02">

取 $A=0_{n\times n}$、$b\ne0$。证明增广矩阵 $\mathcal A$ 的平方为零、增广指数给精确仿射解。计算其对称部分的最大特征值，说明原矩阵耗散不蕴涵增广矩阵耗散。

</div>

<div data-mb-exercise="ch208-ex03">

取 $A=\begin{pmatrix}0&0\\1&0\end{pmatrix}$、$u=0$、$b=e_1$。从源项做一步 Arnoldi，求近似响应、原仿射缺陷及真误差。比较第208.2节的显式界（合法取 $\omega=1/2$、$L=0$）。

</div>

<div data-mb-exercise="ch208-ex04">

设传播率 $\omega=-2$，初始误差不大于0.01，做三段长度均为0.5的计算，每段已经认证的本地误差至多0.002。求最终严格误差界并与直接相加的界比较。

</div>

<div data-mb-exercise="ch208-ex05">

设 $\omega=1$，总时间2，精确初值，两段长度都为1。要求终点误差至多 $10^{-3}$，给出按最终加权贡献平均分配的两段误差预算。若第一段的常量源项又有已知范数误差 $10^{-4}$，算出它要占用多少第一段本地误差预算。

</div>

[本章习题解答](SOLUTIONS.md#第二百零八章)
