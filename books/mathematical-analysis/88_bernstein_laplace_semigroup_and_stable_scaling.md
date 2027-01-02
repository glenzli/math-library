# 第八十八章　Bernstein 卷积半群的正则变化与稳定尺度极限

本章研究由 Bernstein 函数产生的卷积概率半群的尺度极限。利用 Laplace 变换连续性定理和正则变化，根据时间参数选取空间归一化尺度，并确定内部指数下的稳定极限。分别讨论指数一时的退化弱极限和指数零时的紧化弱极限；论证仅依赖一维边缘分布，不要求随机过程的路径性质。

## 88.1　概率测度的 Laplace 变换连续性定理

设 $\mu_n$ 是 $[0,\infty)$ 上的概率测度，且 $L_n(\lambda)=\int e^{-\lambda x}\,d\mu_n(x)$ 对所有 $\lambda>0$ 趋于 $L(\lambda)$。若 $L(\lambda)\to1$ 当 $\lambda\downarrow0$，则存在唯一概率测度 $\mu$，使 $\mu_n$ 弱收敛于 $\mu$ 且 $\mathcal L\mu=L$。

为证明紧性，可使用估计

$$
\mu_n([R,\infty))\le
\frac{1-L_n(\lambda)}{1-e^{-\lambda R}}.
$$

先取充分小的 $\lambda>0$ 使 $1-L(\lambda)$ 足够小，再取充分大的 $R$ 使分母至少 $1/2$，即可将充分大 $n$ 的尾质量一致控制在任意给定正数之下；对其余有限个测度，增大 $R$ 即可获得相同的尾界。因此序列紧。利用概率测度的弱序列紧性（亦可先在紧化半轴上抽取子列，再由上述一致尾界排除无穷端点原子），抽取弱收敛子列后，每个 $e^{-\lambda x}$ 有界连续，故子列极限 Laplace 变换是 $L$。Laplace 变换的唯一性可由映射 $x\mapsto e^{-x}$ 到 $[0,1]$ 后的整数矩及 Weierstrass 逼近证明。由此所有弱收敛子列具有同一极限，整个序列弱收敛。

这就是非负半轴上的 Laplace 变换连续性定理。极限变换在零点的右连续延拓值为一，保证极限测度仍为概率测度。若不满足条件，仍可考虑紧化半轴 $[0,\infty]$，其中将 $e^{-\lambda\infty}$ 定义为零，但不能直接推出非负半轴上的概率弱极限存在。

## 88.2　内部指数与空间尺度选择

设 $\psi$ 是非零 Bernstein 函数且 $\psi(0+)=0$（即无杀灭项；以下以 $\psi(0)=0$ 记其连续延拓）。由第七十章存在概率测度半群 $\mu_t$，满足 $\mathcal L\mu_t(\lambda)=e^{-t\psi(\lambda)}$。可用 $X_t$ 表示具有分布 $\mu_t$ 的任意非负随机变量；以下仅需要这些一维分布，不假定 $X_t$ 在同一概率空间上。

假设 $\psi$ 在无穷端正则变化，具有指数 $\alpha\in(0,1]$。函数 $\psi$ 严格递增：Lévy 表示的导数为 $b+\int x e^{-\lambda x}d\nu(x)$，其中 $b\ge0$、$\nu$ 为 Lévy 测度；由于 $\psi(0)=0$ 而 $\psi\not\equiv0$，至少 $b>0$ 或 $\nu\ne0$ 成立，故导数严格为正。因为 $\alpha>0$，由单调二进尺度估计知它在无穷端无界。取

$$
r_t=\psi^{-1}(1/t),\quad a_t=r_t^{-1},\qquad t\downarrow0.
$$

则 $r_t\to\infty$。对任何 $\lambda>0$，

$$
\mathbb E e^{-\lambda X_t/a_t}
=\exp\left[-\frac{\psi(\lambda r_t)}{\psi(r_t)}\right]
\longrightarrow e^{-\lambda^\alpha}.
$$

若改为 $\psi$ 在零端正则变化且指数 $\alpha\in(0,1]$，令 $t\to\infty$，则 $1/t$ 最终位于 $\psi$ 的值域内，并用同一公式定义 $r_t$；此时 $r_t\to0$，仍得到相同的 Laplace 变换极限。

当 $0<\alpha<1$ 时，$\lambda^\alpha$ 是 Bernstein 函数，其表示为

$$
\lambda^\alpha=\frac{\alpha}{\Gamma(1-\alpha)}
\int_0^\infty(1-e^{-\lambda x})x^{-1-\alpha}dx.
$$

第八十七章的尾积分恒等式或换元与分部积分即可证明该表示。由 Laplace 连续性，$X_t/a_t$ 弱收敛至具有变换 $e^{-\lambda^\alpha}$ 的正稳定分布，记随机变量为 $S_\alpha$。当 $\alpha=1$，极限是 Dirac 测度 $\delta_1$，即 $X_t/a_t$ 依分布趋于常数一。因此对每个 $\varepsilon>0$，$\mathbb P(|X_t/a_t-1|>\varepsilon)\to0$；这一概率结论只依赖各单时刻的分布。若选在同一概率空间上表示，即为依概率收敛。两种情形的尺度均满足方程 $t\psi(1/a_t)=1$。

例如 $\psi(\lambda)=b\lambda+\lambda^\beta$，$b>0,0<\beta<1$。无穷端以线性项为渐近首项，故短时间尺度 $a_t\sim bt$，极限为一；零端以分数幂项为渐近首项，故长时间 $a_t\sim t^{1/\beta}$，极限为 $S_\beta$。这些尺度渐近式由尺度方程及相应首项得到，两个时间端点的指数并不相同。

## 88.3　零指数与紧化弱极限

若 $\psi$ 在无穷端慢变且无界，或者在零端慢变且趋于零，可以按前式取相应时间端的 $r_t$。此时在相应时间端尺度方程有唯一有限正解，且 $r_t$ 趋于相反的空间端点。由慢变性，$\psi(\lambda r_t)/\psi(r_t)\to1$ 对每个 $\lambda>0$ 成立，Laplace 变换趋于常数 $e^{-1}$。常数极限变换在零点的右极限小于一，故没有半轴上的概率弱极限；若原半轴上有任意弱收敛子列，其极限变换必为此常数，与总质量一矛盾。

在紧化空间 $[0,\infty]$ 上则有精确弱极限

$$
\operatorname{Law}(X_t/a_t)\ \Longrightarrow\ e^{-1}\delta_0+(1-e^{-1})\delta_\infty.
$$

**证明。** 将归一化变量映射为 $V_t=e^{-X_t/a_t}\in[0,1]$，其所有正整数矩趋于 $e^{-1}$，零阶矩为一。这恰是 $\{0,1\}$ 上在一处有质量 $e^{-1}$ 的 Bernoulli 分布的矩。由单位区间多项式逼近得到弱收敛，再经逆映射转回紧化半轴。由此，对每个固定有限 $R>0$，集合 $[0,R]$ 在紧化半轴中的相对边界为 $\{R\}$，不带极限质量，故 $\mathbb P(X_t/a_t\le R)\to e^{-1}$。例如 $\psi(\lambda)=\log(1+\lambda)$ 是无穷端无界慢变的 Bernstein 函数；其短时间的尺度方程给 $r_t=e^{1/t}-1$。

## 88.4 习题

<div data-mb-exercise="ch88-ex01">

**习题 88.1（Laplace 变换连续性与紧性）。** 证明若对每个固定 $\lambda>0$，$L_n(\lambda)$ 逐点收敛到在零端连续延拓为一的函数，则上述概率连续性定理给出紧性。进一步说明只验证某一个正 $\lambda$ 的收敛为何不足以保证紧性。

</div>

<div data-mb-exercise="ch88-ex02">

**习题 88.2（稳定幂指数的精确尺度）。** 对 $\psi(\lambda)=c\lambda^\alpha$，$c>0,0<\alpha<1$，求尺度 $a_t$，并验证归一化分布对于所有 $t>0$ 相同。

</div>

<div data-mb-exercise="ch88-ex03">

**习题 88.3（不同时间端点的稳定尺度）。** 对 $\psi(\lambda)=\lambda^\alpha+\lambda^\beta$，$0<\alpha<\beta<1$，判断两个时间端的指数和尺度，并给出相应稳定极限。

</div>

<div data-mb-exercise="ch88-ex04">

**习题 88.4（有界指数的尺度方程）。** 若 $\psi(\lambda)=1-e^{-\lambda}$，解释何时尺度方程有解，求长时间的尺度首项与极限。并解释为何不能据此推断短时间也存在同一个尺度方程。

</div>

<div data-mb-exercise="ch88-ex05">

**习题 88.5（零指数的紧化弱极限）。** 对 $\psi(\lambda)=\log(1+\lambda)$，求短时间精确尺度，证明紧化极限中的两个质量并解释为何在各固定正阈值处的极限不能构成有限随机变量的分布函数。

</div>

[本章习题解答](SOLUTIONS.md#第八十八章)
