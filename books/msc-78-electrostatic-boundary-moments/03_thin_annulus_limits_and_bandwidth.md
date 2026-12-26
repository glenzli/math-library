# 第三章　两条圆边界靠近时，哪些模式会变得敏感

环域变薄时，两圆上的同向电荷仍能形成明显的外场；反向电荷却会让两边的电势迹彼此抵消。把这两种组合分开，便能看清矩量系统的哪个特征值在变小。进一步看，固定某个角模与同时保留越来越多角模有不同的极限。本章用精确的谱乘子量出给定带宽上的误差，并说明逐模成立的薄环近似如何扩展到整个函数空间。

## 3.1　同向和反向模的两个尺度

沿用[第二章](02_two_boundary_modes_and_moment_matrix.md)的 $\rho=e^{-\mu}$ 与 $S_n$。在欧氏正交组合 $(1,1)^{\mathsf T}/\sqrt2$、$(1,-1)^{\mathsf T}/\sqrt2$ 下，迹矩阵的两个特征值为

$$
\lambda_n^+(\mu)=\frac{1+e^{-n\mu}}{2n},\qquad
\lambda_n^-(\mu)=\frac{1-e^{-n\mu}}{2n}.
\tag{3.1}
$$

固定 $n\ge1$ 并让 $\mu\downarrow0$，有 $\lambda_n^+\to1/n$ 和 $\lambda_n^-/\mu\to1/2$。因此若给定一个不随 $\mu$ 缩小的反向电势系数，所需反向电荷系数的量级为 $1/\mu$。在单个 $n$ 的两个圆周系数上使用欧氏范数，定义 $\kappa_2$ 为最大奇异值与最小奇异值之比。这里矩阵对称正定，故

$$
\kappa_2(S_n)=\frac{1+e^{-n\mu}}{1-e^{-n\mu}}
=\coth(n\mu/2)\sim \frac{2}{n\mu}.
\tag{3.2}
$$

对比第 1 章的平均分支，固定平均势差时，平均电荷也按 $1/\mu$ 增长。但该分支来自径向对数解和总电荷约束，已由 (1.3) 单独确定。

## 3.2　薄环近似的有限带误差与强极限

在反向电荷的零平均角密度空间中，令 $B_\mu$ 表示将反向迹乘子乘以 $2/\mu$ 后得到的算子。在非零角模 $m$ 上，它的系数为

$$
b(|m|\mu),\qquad
b(x)=\frac{1-e^{-x}}{x}=\int_0^1 e^{-xt}\,dt,\quad b(0)=1.
$$

利用 $0\le1-e^{-xt}\le xt$，得到

$$
0\le 1-b(x)\le x/2 .
\tag{3.3}
$$

$b$ 随正实参数严格递减。在 $L^2$ 中记 $\Pi_N$ 为角模 $0<|m|\le N$ 的正交投影。

**定理 3.1（有限带控制与全空间强收敛）。** 对每个 $N\ge1$，

$$
\|(B_\mu-I)\Pi_N\|_{2\to2}=1-b(N\mu)\le N\mu/2 .
\tag{3.4}
$$

当 $N\mu<2$，限制在这个有限带上的逆满足

$$
\|(B_\mu|_{\operatorname{Ran}\Pi_N})^{-1}-I\|_{2\to2}
\le \frac{N\mu}{2-N\mu}.
\tag{3.5}
$$

当 $\mu\downarrow0$，对每个固定的 $f\in L^2_0$ 都有 $\|B_\mu f-f\|_2\to0$，而 $\|B_\mu-I\|_{2\to2}=1$ 对每个 $\mu>0$ 成立。

**证明。** 在有限带内，$1-b(|m|\mu)$ 的最大值由 $|m|=N$ 取得，所以 Parseval 直接给出 (3.4)。若 $N\mu<2$，由 (3.3) 得 $b(|m|\mu)\ge1-N\mu/2>0$。逐模由 $(1-b)/b$ 估计逆与恒等的差，即得 (3.5)。在全空间，序列 $\bigl(1-b(|m|\mu)\bigr)^2|\widehat f(m)|^2$ 被可和的 $|\widehat f(m)|^2$ 控制，且逐项趋于零，故强收敛成立。固定 $\mu>0$ 时，$b(|m|\mu)\to0$ 随 $|m|\to\infty$，因此差算子的范数上确界为 $1$。$\square$

一个准确的带宽检验是取 $\mu=1/N$。两个圆靠近且模式个数增加，但 (3.4) 的精确误差始终是 $1-b(1)=e^{-1}$。要让有限带内的一致误差趋于零，须让 $N\mu$ 趋于零。

## 3.3　全部保留模组成的矩量系统有另一个条件数

在两个圆的各 Fourier 系数上都使用同一归一化角测度。保留 $0<|m|\le N$ 后，矩量矩阵由各 $S_{|m|}$ 作分块对角拼接。最大的特征值是 $\lambda_1^+$，因为 $(1+\rho^n)/n$ 随 $n$ 递减。最小的特征值是 $\lambda_N^-$：将

$$
\frac{1-\rho^n}{n}=(1-\rho)\frac{1+\rho+\cdots+\rho^{n-1}}{n}
$$

看成递减数列的前 $n$ 项平均值，就见到它也随 $n$ 递减。因此完整有限系统的条件数为

$$
\kappa_{2,N}=\frac{\lambda_1^+}{\lambda_N^-}
=\frac{N(1+\rho)}{1-\rho^N}.
\tag{3.6}
$$

固定 $\rho$ 并加大 $N$，此条件数按 $N$ 增长；固定 $N$ 并取 $\rho\uparrow1$，它按 $2/(1-\rho)$ 增长。如果在第 $n$ 模对两端系数都作 $\sqrt{2n}$ 的基底重标度，块的两个特征值成为 $1\pm\rho^n$，完整系统的条件数为 $(1+\rho)/(1-\rho)$。这样可以移除固定间距时来自模式阶数的代价，两边界靠近时的反向模敏感性仍能由这个条件数直接读出。

## 习题

<div data-mb-exercise="exact-condition-number-of-a-coupled-mode">

**3.1　算一个块的条件数。** 取 $\rho=1/2$、$n=2$。求 $S_n$ 的两个特征值及 $\kappa_2(S_n)$，并指出哪个电荷方向对应较小的电势响应。

</div>

<div data-mb-exercise="charge-amplification-for-fixed-different-traces">

**3.2　固定端点电势时，两个电荷组合的极限。** 固定一个 $n\ge1$ 的角模和非零系数 $G$。分别给两端迹系数 $(G,G)$ 与 $(G,-G)$，求对应角电荷。令 $\mu\downarrow0$，找出哪一组保持有界，哪一组乘 $\mu/2$ 后才有有限的非零极限。

</div>

<div data-mb-exercise="growing-band-thin-annulus-error">

**3.3　让保留带和薄度按同一尺度改变。** 令 $N$ 取正整数、$\mu=1/N$。求 (3.4) 中的精确误差范数，再求有限带上逆与恒等之差的精确范数。

</div>

<div data-mb-exercise="whole-band-conditioning-and-rescaling">

**3.4　整个矩量系统与单块不是同一个范数问题。** 取 $\rho=1/2$、$N=3$。求完整系统的条件数，并与第 $3$ 模的单块条件数比较。再求作 §3.3 基底重标度后的完整条件数。

</div>

<div data-mb-exercise="sobolev-rate-for-the-opposite-trace-limit">

**3.5　有一阶角向导数时的强误差界。** 设零平均 $f$ 满足 $\sum_m m^2|\widehat f(m)|^2<\infty$。由 (3.3) 证明 $\|(B_\mu-I)f\|_2\le(\mu/2)\|f_\theta\|_2$。用 $f=\cos\theta$ 求误差与 $\mu\|f_\theta\|_2$ 的比在 $\mu\downarrow0$ 时的极限。

</div>

[查看习题解答](SOLUTIONS.md#第三章)
