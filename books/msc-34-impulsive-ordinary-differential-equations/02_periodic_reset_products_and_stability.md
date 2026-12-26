# 第二章　周期复位怎样组成单周期矩阵

当连续演化和复位规则每隔同样长的时间重演，把每个周期的开头当作采样点，就能用同一个矩阵从一次采样推到下一次。矩阵的各个因子对应轨道遇到的一段连续演化或一次复位，次序取决于事件在周期里的位置。先在采样点找到指数衰减的条件，再给同周期内的演化一个统一上界，便能把矩阵判据用到任意起点和任意读数时刻。

## 2.1 按实际遇到的顺序乘算子

延用[第一章](01_event_times_and_well_posedness.md)的右连续约定。令 $T>0$，取连续 $T$ 周期函数 $A:[0,\infty)\to\mathbb R^{d\times d}$，在两次跳时之间求解 $\dot x=A(t)x$。每个周期选定 $q\ge1$ 个相位 $0<\theta_1<\cdots<\theta_q<T$，在 $kT+\theta_i$ 处用矩阵 $B_i\in\mathbb R^{d\times d}$ 复位，$k$ 为非负整数。不要求 $B_i$ 可逆。周期边界 $kT$ 没有复位。

对 $0\le s\le t$，记 $U(t,s)$ 为连续线性方程从 $s$ 到 $t$ 的解算子，$\Phi(t,s)$ 为带复位的解算子。后者在 $s$ 处接受给定的复位后初态，在 $t$ 处输出复位后状态，沿途计入 $(s,t]$ 中的复位。两者由第一章的构造给出，且因方程与复位线性而均为线性算子。令

$$
a=\max_{0\le t\le T}\|A(t)\|,\qquad
K=e^{aT}\prod_{i=1}^q\max\{1,\|B_i\|\},
\tag{2.1}
$$

其中矩阵范数均为欧氏向量范数诱导的算子范数。

<a id="impulsive-period-map-product"></a>

**命题 2.1（单周期矩阵和周期内上界）。** 在上述假设下，单周期矩阵 $M=\Phi(T,0)$ 为

$$
M=U(T,\theta_q)
\bigl(B_q U(\theta_q,\theta_{q-1})\bigr)
\cdots
\bigl(B_1 U(\theta_1,\theta_0)\bigr),
\tag{2.2}
$$

其中 $\theta_0=0$，括号自右向左按 $i=1,\ldots,q$ 相乘。$q=1$ 时为 $U(T,\theta_1)B_1U(\theta_1,0)$。令 $W(u)=\Phi(u,0)$ 对 $0\le u\le T$ 定义，则对非负整数 $k$ 及 $0\le u<T$，

$$
\Phi(kT+u,0)=W(u)M^k.
\tag{2.3}
$$

对所有 $0\le s\le t$ 且 $t-s\le T$，都有 $\|\Phi(t,s)\|\le K$。

**证明。** 从 $0$ 到 $\theta_1^-$ 先作用 $U(\theta_1,0)$，到事件处再左乘 $B_1$。下一段从刚得到的状态出发，继续交替乘，到 $T$ 得 (2.2)。在任意中间时刻 $r$ 将过程分开，由唯一性有 $\Phi(t,r)\Phi(r,s)=\Phi(t,s)$，而 $(s,r]$ 和 $(r,t]$ 只计入在 $r$ 发生的复位一次。将起止时刻共同加 $kT$ 时，向量场与复位表同时平移，故解算子相同。这就给出 $\Phi(kT,0)=M^k$ 和 $\Phi(kT+u,kT)=W(u)$，合起来为 (2.3)。

任一长度不超过 $T$ 的时间区间 $(s,t]$ 每种相位至多计入一次。命题 1.2 用于零解与任意解，连续段贡献的总因子至多为 $e^{aT}$，各复位因子由式 (2.1) 控制，得 $\|\Phi(t,s)\|\le K$。$\square$

例如 $\dot x=(\log2)x$、$T=1$，在每个半整数时刻将状态乘 $1/4$。单周期内连续演化的总因子为 $2$，所以 $M=1/2$。单次脉冲足以使增长的连续方程在逐周期采样时衰减。

## 2.2 采样矩阵的谱半径

记 $\rho(M)=\max\{|\lambda|:\lambda\text{ 为 }M\text{ 的复特征值}\}$。若存在常数 $C\ge1,\gamma>0$，使

$$
\|\Phi(t,s)\|\le C e^{-\gamma(t-s)}
\qquad(0\le s\le t),
\tag{2.4}
$$

则称零解一致指数稳定。这里初始时刻 $s$ 可以落在任意相位，也可以正好是一个复位时刻。

<a id="impulsive-periodic-exponential-stability"></a>

**定理 2.2（谱半径判据）。** 在命题 2.1 的条件下，零解一致指数稳定，当且仅当 $\rho(M)<1$。

**证明。** 先设 $\rho(M)<\sigma<1$。在复数域上线性算子 $M$ 可取一个上三角矩阵表示 $S$。具体地，选择一个复特征向量，将它归一后补成正交基，则矩阵第一列在对角元以下为零。对右下的小方块重复这一步，归纳到一维，便得到上三角形。它的对角元是 $M$ 的所有特征值。

令 $D_\varepsilon=\operatorname{diag}(1,\varepsilon,\ldots,\varepsilon^{d-1})$，其中 $0<\varepsilon\le1$。在 $D_\varepsilon^{-1}S D_\varepsilon$ 中，第 $i$ 行第 $j$ 列的严格上三角元被乘以 $\varepsilon^{j-i}$。故 $\varepsilon$ 足够小时，每行严格上三角元的绝对值和都小于 $\sigma-\rho(M)$。在复向量最大范数下，相应算子范数至多为最大绝对行和，故小于 $\sigma$。将坐标变换和范数等价的常数放进 $C_M\ge1$，得到原欧氏范数下

$$
\|M^k\|\le C_M\sigma^k
\qquad(k=0,1,2,\ldots).
\tag{2.5}
$$

由 (2.3) 及 $\|W(u)\|\le K$，可直接看出从 $s=0$ 出发在任意时间均有指数衰减。为推广到一般的 $s$，令 $b$ 为不早于 $s$ 的首个周期边界。若 $t<b$，区间长度小于 $T$，直接使用 $\|\Phi(t,s)\|\le K$。若 $t\ge b$，令 $c$ 为不晚于 $t$ 的最后一个周期边界，写 $c-b=kT$。中间的解算子为 $M^k$，两端区间各长至多 $T$，因此

$$
\|\Phi(t,s)\|\le K^2 C_M \sigma^k.
$$

取 $\gamma=-\log(\sigma)/T>0$。因 $t-s\le kT+2T$，上界至多 $K^2 C_M e^{2\gamma T}e^{-\gamma(t-s)}$，同一个常数也覆盖 $t<b$ 的情形。这给出 (2.4)，论证没有使用对任何复位矩阵求逆。

反过来，若 (2.4) 成立，令 $s=0,t=kT$，得 $\|M^k\|\le C e^{-\gamma kT}$。对任意复特征向量 $z$，上述实算子的欧氏估计在复数域仍成立，因为 $\|M^k z\|^2=|M^k\operatorname{Re}z|^2+|M^k\operatorname{Im}z|^2$。因此其特征值满足 $|\lambda|^k\le C e^{-\gamma kT}$。取 $k$ 次方根并令 $k\to\infty$，可得 $|\lambda|\le e^{-\gamma T}<1$，于是 $\rho(M)<1$。$\square$

这个判据关心长期衰减。即使 $\rho(M)<1$，某个方向在第一次采样时也可能放大。例如只含一次复位且 $A=0$ 时，取复位矩阵

$$
B=\begin{pmatrix}1/2&2\\0&1/2\end{pmatrix}.
$$

$M=B$ 的谱半径为 $1/2$，但 $B(0,1)^{\mathsf T}=(2,1/2)^{\mathsf T}$ 的长度大于一。衰减估计中的常数 $C$ 容纳第一次复位时的放大。当 $\rho(M)=1$ 时，也不能由谱半径单独推出有界性。例如 $A=0$ 时，每周期复位 $B=I$ 保持所有状态，而复位 $B=\begin{pmatrix}1&1\\0&1\end{pmatrix}$ 会使 $(0,1)^{\mathsf T}$ 的第一个坐标每周期增加一。

## 习题

<div data-mb-exercise="imp-02-order-of-resets">

**2.1** 取 $A=0$、$T=1$，在相位 $1/3$ 和 $2/3$ 处分别使用
$$
B_1=\begin{pmatrix}1&1\\0&1\end{pmatrix},\qquad
B_2=\begin{pmatrix}1&0\\1&1\end{pmatrix}.
$$
求单周期矩阵和初始向量 $(1,0)^{\mathsf T}$ 在第一个周期结束时的值。交换两个复位的相位后再算一次。

</div>

<div data-mb-exercise="imp-02-scalar-multiplier">

**2.2** 设 $\dot x=\alpha x$，每周期长度为 $T>0$，在固定内部相位 $\theta$ 将状态乘 $\beta\in\mathbb R$。给出一致指数稳定的条件。分别取 $T=1$、$(\alpha,\beta)=(\log 2,-1/4)$ 和 $(-\log 2,4)$，求采样状态 $x(k)$。

</div>

<div data-mb-exercise="imp-02-unit-spectral-radius">

**2.3** 令 $A=0$，每周期只有一次线性复位。分别选 $B=I$ 和 $B=\begin{pmatrix}1&1\\0&1\end{pmatrix}$。证明两个系统的单周期矩阵谱半径都等于一，计算初态 $(0,1)^{\mathsf T}$ 的逐周期状态，并解释两种行为的差别。

</div>

<div data-mb-exercise="imp-02-transient-matrix-growth">

**2.4** 对正文的 $B=\begin{pmatrix}1/2&2\\0&1/2\end{pmatrix}$，求 $B^k$ 的显式式子。直接从这个式子证明 $\|B^k\|\to0$，并找出一个单位向量在第一次复位后长度增加。

</div>

<div data-mb-exercise="imp-02-periodic-nilpotent-reset">

**2.5** 取 $A=0$、$T=1$，每周期在相位 $1/2$ 使用 $B=\begin{pmatrix}0&1\\0&0\end{pmatrix}$。从任意时刻 $s\ge0$ 输入任意状态，证明经过不超过两个时间单位，轨道恒等于零。特别说明起点恰好落在复位时刻时如何计数。

</div>
