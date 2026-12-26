# 习题解答

## 第一章　固定跳时、初值与逐段拼接

<div data-mb-solution="sol-imp-01-two-additive-resets" data-mb-for="imp-01-two-additive-resets">

**1.1** 初值为零，第一次复位前保持零，故 $x(1^-)=0$，$x(1)=1$。接下来在 $1\le t<2$ 有 $x(t)=e^{-(t-1)}$，故 $x(2^-)=e^{-1}$。第二次复位后 $x(2)=1+e^{-1}$。此后连续求解得到

$$
x(t)=(1+e^{-1})e^{-(t-2)}\qquad(t>2).
$$

</div>

<div data-mb-solution="sol-imp-01-memory-erasure" data-mb-for="imp-01-memory-erasure">

**1.2** 若 $R_k(x)=c$ 对所有 $x$ 成立，则 $x_\xi(t_k)=c=x_\eta(t_k)$，从 $t_k$ 开始后续分段使用同一起点和同一规则，由唯一性两条轨道重合。例如在 $\mathbb R$ 中取 $\dot x=0$，初值分别为 $0,1$，仅在 $t=1$ 取 $R(x)=0$，则事件前分别恒为 $0,1$，事件起两条都恒为零。

</div>

<div data-mb-solution="sol-imp-01-reset-errors" data-mb-for="imp-01-reset-errors">

**1.3** 用 $x,y$ 表示两条轨道，令 $D=|x-y|$。每个连续段有 $D(b)\le e^{L(b-a)}D(a)$，到段末的事件时取复位前极限。第 $k$ 次复位满足

$$
\begin{aligned}
D(t_k)&=|R_k(x(t_k^-))-S_k(y(t_k^-))|\\
&\le |R_k(x(t_k^-))-R_k(y(t_k^-))|
   +|R_k(y(t_k^-))-S_k(y(t_k^-))|\\
&\le r_k D(t_k^-)+\epsilon_k .
\end{aligned}
$$

初始距离为零。每出现一个 $\epsilon_k$，它随后的连续传播总长为 $t-t_k$，且只会遇到 $t_k<t_j\le t$ 的复位。依次将上述递推展开，对每个 $\epsilon_k$ 乘上这些因子并相加，得到

$$
D(t)\le\sum_{t_k\le t}\epsilon_k e^{L(t-t_k)}
              \prod_{t_k<t_j\le t}r_j.
$$

在 $t=t_k$ 时新增项的乘积为空、指数为零，故新增距离上界恰为 $\epsilon_k$。

</div>

<div data-mb-solution="sol-imp-01-integral-at-jump" data-mb-for="imp-01-integral-at-jump">

**1.4** 在 $0\le t<1$ 有 $x(t)=e^t$，所以 $x(1^-)=e$，复位后 $x(1)=2e$，且 $x(t)=2 e^t$ 对 $t>1$ 成立。复位的增量是 $e$。在 $t=1$，(1.2) 的右端为 $1+(e-1)+e=2e$。在 $t>1$ 时，

$$
1+\int_0^1 e^s\,ds+\int_1^t2e^s\,ds+e
=1+(e-1)+(2e^t-2e)+e
=2e^t .
$$

若在 $t=1$ 把和式误写成严格小于上限的事件，则会漏掉增量 $e$，得到的是 $e$，即复位前的值。

</div>

<div data-mb-solution="sol-imp-01-summable-zeno" data-mb-for="imp-01-summable-zeno">

**1.5** 对 $t<1$，令 $N(t)$ 为截至 $t$ 的事件数。每段连续解恒定，每次事件增加 $2^{-k}$，所以

$$
x(t)=\xi+\sum_{k=1}^{N(t)}2^{-k}
=\xi+1-2^{-N(t)}.
$$

当 $N(t)=0$ 时右端为 $\xi$，也覆盖第一个事件以前。$t\uparrow1$ 时 $N(t)\to\infty$，故左极限为 $\xi+1$。直接在 $t\ge1$ 定义 $x(t)=\xi+1$，则延拓在 $1$ 连续，保留所有更早的复位，并在 $t>1$ 满足零向量场。

</div>

## 第二章　周期复位怎样组成单周期矩阵

<div data-mb-solution="sol-imp-02-order-of-resets" data-mb-for="imp-02-order-of-resets">

**2.1** 因 $A=0$，连续段算子为恒等算子。原次序先乘 $B_1$ 再乘 $B_2$，所以

$$
M=B_2B_1=\begin{pmatrix}1&1\\1&2\end{pmatrix},\qquad
M(1,0)^{\mathsf T}=(1,1)^{\mathsf T}.
$$

交换两相位后，先作用 $B_2$ 再作用 $B_1$，故

$$
\widetilde M=B_1B_2=\begin{pmatrix}2&1\\1&1\end{pmatrix},\qquad
\widetilde M(1,0)^{\mathsf T}=(2,1)^{\mathsf T}.
$$

</div>

<div data-mb-solution="sol-imp-02-scalar-multiplier" data-mb-for="imp-02-scalar-multiplier">

**2.2** 一个周期中的两个连续因子分别为 $e^{\alpha\theta}$ 与 $e^{\alpha(T-\theta)}$，乘上 $\beta$ 得 $M=\beta e^{\alpha T}$。因其为一维矩阵，谱半径就是 $|\beta|e^{\alpha T}$，故一致指数稳定当且仅当 $|\beta|e^{\alpha T}<1$。设初值为 $\xi$，第一组参数的单周期因子为 $-1/2$，给 $x(k)=(-1/2)^k\xi$。第二组的因子为 $2$，给 $x(k)=2^k\xi$。

</div>

<div data-mb-solution="sol-imp-02-unit-spectral-radius" data-mb-for="imp-02-unit-spectral-radius">

**2.3** 两个单周期矩阵都是上三角矩阵，且对角为 $1,1$，故 $\rho(M)=1$。对 $B=I$，每一步保持 $(0,1)^{\mathsf T}$。对 $B=\begin{pmatrix}1&1\\0&1\end{pmatrix}$，每次将第二坐标加到第一坐标，故第 $k$ 个周期边界的状态是 $(k,1)^{\mathsf T}$。第一种轨道有界且保持初值，第二种轨道的第一坐标线性增长。

</div>

<div data-mb-solution="sol-imp-02-transient-matrix-growth" data-mb-for="imp-02-transient-matrix-growth">

**2.4** 写 $B=\tfrac12 I+2N$，其中 $N=\begin{pmatrix}0&1\\0&0\end{pmatrix}$，满足 $N^2=0$。对 $k\ge1$ 展开矩阵幂，仅有零次和一次的 $N$ 项：

$$
B^k=2^{-k}I+2k\,2^{-(k-1)}N
=\begin{pmatrix}2^{-k}&k2^{2-k}\\0&2^{-k}\end{pmatrix}.
$$

$B^0=I$。由于 $\|N\|=1$，故 $\|B^k\|\le2^{-k}+4k2^{-k}$。$k2^{-k}$ 的相邻比 $(k+1)/(2k)$ 对 $k\ge2$ 不超过 $3/4$，所以该上界趋于零。取单位向量 $(0,1)^{\mathsf T}$，第一次复位后得到 $(2,1/2)^{\mathsf T}$，长度为 $\sqrt{17}/2>1$。

</div>

<div data-mb-solution="sol-imp-02-periodic-nilpotent-reset" data-mb-for="imp-02-periodic-nilpotent-reset">

**2.5** 从 $s$ 开始后严格晚于 $s$ 的首个复位最多等待一个时间单位，第二次再晚一个时间单位。连续段上状态不变，第二次复位后的状态为 $B^2x(s)=0$，以后仍恒为零。若 $s$ 正好是复位时刻，输入约定为当前复位后的状态，因而以后的首次计数应从下一个周期的复位开始。即使输入尚未落在 $B$ 的像中，两次新的复位以后仍必归零。

</div>
