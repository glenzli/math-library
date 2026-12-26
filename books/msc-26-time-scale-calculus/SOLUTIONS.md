# 习题解答

## 第一章　读数有空档时怎样定义导数与积分

<div data-mb-solution="timescale-01-forward-square-answer" data-mb-for="timescale-01-forward-square">

**1.1** 在 $T=\{0\}\cup[1,2]\cup\{4\}$ 中，$\sigma(0)=1$、$\sigma(t)=t$ 对 $1\le t<2$ 成立、$\sigma(2)=4$，且按最大点约定 $\sigma(4)=4$。因此 $\mu(0)=1$、$\mu(2)=2$，其余时刻的步长为零。最大点 $4$ 左孤立，故 $T^\kappa=\{0\}\cup[1,2]$。令 $f(t)=t^2$，乘积法则给出 $f^\Delta(t)=t+\sigma(t)$，具体为

$$
f^\Delta(t)=\begin{cases}1,&t=0,\\2t,&1\le t<2,\\6,&t=2.\end{cases}
$$

在两个散点也可分别用 $(1^2-0^2)/1$ 和 $(4^2-2^2)/2$ 检验。时刻 $1$ 的差商只从右侧取极限，仍得到 $2$。

</div>

<div data-mb-solution="timescale-01-integration-by-parts-answer" data-mb-for="timescale-01-integration-by-parts">

**1.2** 由乘积法则，$(fg)^\Delta=f^\Delta g+(f\circ\sigma)g^\Delta$。右侧可用给定的两份导数扩充为 $T$ 上的有界 Borel 函数。由于 $\sigma$ 在右稠密点连续，这个扩充在 $T^\kappa$ 中的右稠密点连续。于是定理 1.2 应用于 $fg$，得到

$$
\int_c^d f(\sigma(t))g^\Delta(t)\,\Delta t
=f(d)g(d)-f(c)g(c)-\int_c^d f^\Delta(t)g(t)\,\Delta t.
$$

当终点 $b$ 左孤立时，导数在该点扩充的值不影响积分，因为投影到 $b$ 的实点只有 $b$。若交换端点，积分与端点差同时变号，等式仍成立。

</div>

<div data-mb-solution="timescale-01-mixed-integral-answer" data-mb-for="timescale-01-mixed-integral">

**1.3** 在 $[0,1]$ 上投影是恒等，故 $G(1)=\int_0^1 t\,dt=1/2$。空档 $[1,2)$ 的权重给到时刻 $1$，所以 $G(2)-G(1)=1\cdot1=1$，得 $G(2)=3/2$。在 $[2,3]$ 上又是普通积分，增量为 $\int_2^3t\,dt=5/2$，所以 $G(3)=4$。在时刻 $1$，$G^\Delta(1)=(G(2)-G(1))/(2-1)=1$。通常的 $\int_0^3t\,dt=9/2$，二者之差来自空档内 $\int_1^2t\,dt=3/2$ 被左端读数乘长度的 $1$ 代替。

</div>

<div data-mb-solution="timescale-01-accumulating-grid-answer" data-mb-for="timescale-01-accumulating-grid">

**1.4** 在 $1/3$ 到 $1$ 之间有 $1/3\to1/2$ 与 $1/2\to1$ 两个跳跃，故

$$
\int_{1/3}^{1}t\,\Delta t
=\tfrac13(\tfrac12-\tfrac13)+\tfrac12(1-\tfrac12)=\tfrac{1}{18}+\tfrac14=\tfrac{11}{36}.
$$

对 $t\in T$、$t>0$，在 $[0,t]$ 上有 $0\le\ell_T(x)\le t$，所以 $0\le G(t)\le t^2$。因为 $\sigma(0)=0$ 且 $G(0)=0$，相对差商满足 $0\le G(t)/t\le t$，当 $t\to0$ 时趋于零。故 $G^\Delta(0)=0$。

</div>

<div data-mb-solution="timescale-01-point-mass-difference-answer" data-mb-for="timescale-01-point-mass-difference">

**1.5** 在 $T_1$ 上，投影为恒等，指示函数只在零这个单点上为一。Lebesgue 积分为零，积分原函数恒为零，故 $G^\Delta(0)=0$。在 $T_2$ 上，整个 $[0,1)$ 投到时刻 $0$，带来长度为一的积分，$[1,2]$ 上则为零，所以 $\int_0^2g(t)\,\Delta t=1$。此时 $\sigma(0)=1$，$G^\Delta(0)=(G(1)-G(0))/(1-0)=1$。时刻 $0$ 在 $T_1$ 的积分中权重为零，在 $T_2$ 的积分中权重等于前跳长度一。

</div>

## 第二章　一阶方程怎样跨过连续段与跳跃

<div data-mb-solution="timescale-02-finite-regressivity-answer" data-mb-for="timescale-02-finite-regressivity">

**2.1** 两个前跳长度为 $1,2$，故正回归条件是 $1+c>0$ 且 $1+2c>0$，等价于 $c>-1/2$。当 $c=1/2$ 时乘子依次为 $3/2$ 和 $2$，由初值 $e_p(0)=1$ 得 $e_p(1)=3/2$、$e_p(3)=3$。若 $c=-1/2$，直接用跳跃更新可得 $y(1)=1/2$、$y(3)=0$。第二个乘子 $1+2c=0$，故系数在时刻 $1$ 失去回归性，实指数公式的假设不成立。

</div>

<div data-mb-solution="timescale-02-hybrid-decay-answer" data-mb-for="timescale-02-hybrid-decay">

**2.2** 在 $[0,1]$ 的连续段，$y(t)=2e^{-t/2}$，因此 $y(1)=2e^{-1/2}$。从 $1$ 到 $2$ 的跳跃长度为一，乘子为 $1-1/2=1/2$，故 $y(2)=e^{-1/2}$。随后在 $[2,3]$ 按同一变化率衰减，得到

$$
y(t)=\begin{cases}2e^{-t/2},&0\le t\le1,\\ e^{-(t-1)/2},&2\le t\le3.\end{cases}
$$

两段与中间的乘子共同满足方程。所有跳跃乘子为正，定理 2.3 亦保证解唯一。

</div>

<div data-mb-solution="timescale-02-forced-steps-answer" data-mb-for="timescale-02-forced-steps">

**2.3** 直接在任意一次跳跃用 $y(\sigma(t))=(1+\mu(t)/2)y(t)+\mu(t)$。第一次 $\mu(0)=2$，给出 $y(2)=2$。第二次 $\mu(2)=1$，给出 $y(3)=(3/2)\cdot2+1=4$。

为用常数变易，先算 $e_p(0)=1$、$e_p(2)=2$ 和 $e_p(3)=3$。括号中的第一项积分贡献为 $2/e_p(2)=1$，第二项为 $1/e_p(3)=1/3$。所以 $y(2)=2\cdot1=2$、$y(3)=3(1+1/3)=4$。若第一次错误地用 $e_p(0)=1$ 作积分分母，括号值会变为 $2$，于是误得 $y(2)=2\cdot2=4$。

</div>

<div data-mb-solution="timescale-02-accumulating-exponential-answer" data-mb-for="timescale-02-accumulating-exponential">

**2.4** 候选函数 $u(t)=1+t$ 连续、初值 $u(0)=1$，且在每个 $t\in T^\kappa$ 有 $u^\Delta(t)=1=p(t)u(t)$。在 $t=0$，商 $(u(s)-u(0))/s$ 对非零 $s\in T$ 恒为一。在任一右散点，乘子为

$$
1+\mu(t)p(t)=\frac{1+\sigma(t)}{1+t},
$$

所以 $u(\sigma(t))=(1+\mu(t)p(t))u(t)$。所有乘子为正，由唯一性知 $e_p=u$。对整数 $N>n\ge1$，从 $1/N$ 到 $1/n$ 的若干跳跃，每次 $1/k$ 跳到 $1/(k-1)$，故乘子连乘为

$$
\prod_{k=n+1}^{N}\frac{1+1/(k-1)}{1+1/k}=\frac{1+1/n}{1+1/N}.
$$

令 $N\to\infty$，该比值趋于 $1+1/n$，与从积聚点的初值相接。

</div>

<div data-mb-solution="timescale-02-negative-versus-singular-answer" data-mb-for="timescale-02-negative-versus-singular">

**2.5** 两次步长都等于一。$p=-2$ 时每份乘子为 $-1$，从初值一得 $(y(0),y(1),y(2))=(1,-1,1)$。乘子可逆，所以系数回归。由于乘子为负，它不正回归。对任意初值，终点值等于初值，故能由终点唯一倒推。

$p=-1$ 时每份乘子为零，从初值一得 $(1,0,0)$。此系数既不回归也不正回归。任意初值都会给终点零，故给定终点零时无法唯一倒推，给定非零终点时无解。两种情形的前向递推对给定初值都完全确定。

</div>
