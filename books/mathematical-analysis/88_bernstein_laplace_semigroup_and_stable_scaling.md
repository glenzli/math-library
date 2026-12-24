# 第八十八章 Bernstein 卷积半群的正则变化稳定尺度极限

第七十章建立了由 Bernstein 函数产生的卷积测度半群，第八十七章又说明其 Lévy 尾与 Laplace 指数的正则变化密切相关。本章从另一方向理解这些指数：当时间趋于零或无穷时，选择与指数相匹配的空间尺度，就能得到非退化的稳定极限。证明只需要半轴上的 Laplace 变换连续性、指数的正则变化与紧化测度，而不预设随机过程的路径性质。我们还单独处理指数零和指数一的端点，展示弱极限何时会退化或出现质量逃向无穷。

## 88.1 Laplace 变换的概率测度连续性

设 $\mu_n$ 是 $[0,\infty)$ 上的概率测度，且 $L_n(\lambda)=\int e^{-\lambda x}\,d\mu_n(x)$ 对所有 $\lambda>0$ 趋于 $L(\lambda)$。若 $L(\lambda)\to1$ 当 $\lambda\downarrow0$，则存在唯一概率测度 $\mu$，使 $\mu_n$ 弱收敛于 $\mu$ 且 $\mathcal L\mu=L$。

为证明紧性，可使用估计

$$
\mu_n([R,\infty))\le
\frac{1-L_n(\lambda)}{1-e^{-\lambda R}}.
$$

先取足够小的 $\lambda>0$ 使 $1-L(\lambda)$ 足够小，再取 $R$ 足够大使分母至少 $1/2$。于是充分大的 $n$ 的尾质量统一很小；有限个其余测度可通过增大 $R$ 控制。因此序列紧。抽取弱收敛子列后，每个 $e^{-\lambda x}$ 有界连续，故子列极限 Laplace 变换是 $L$。Laplace 变换的唯一性可由映射 $x\mapsto e^{-x}$ 到 $[0,1]$ 后的整数矩及 Weierstrass 逼近证明。由此所有收敛子列拥有同一极限，整个序列弱收敛。

这个命题等价于半轴上的 Laplace 连续性定理；其连续于零的条件确保极限没有丢失概率质量。若不满足条件，仍可考虑紧化半轴 $[0,\infty]$，其中将 $e^{-\lambda\infty}$ 定义为零，但不应自动声称原半轴上的概率弱极限存在。

## 88.2 稳定指数与尺度选择

设 $\psi$ 是非零 Bernstein 函数且 $\psi(0)=0$。由第七十章存在概率测度半群 $\mu_t$，满足 $\mathcal L\mu_t(\lambda)=e^{-t\psi(\lambda)}$。可用 $X_t$ 表示具有分布 $\mu_t$ 的任意非负随机变量；以下仅需要这些一维分布，不假定 $X_t$ 在同一概率空间上。

假设 $\psi$ 在无穷端正则变化，指数 $\alpha\in(0,1]$。它严格递增：Lévy 表示的导数为 $b+\int x e^{-\lambda x}d\nu(x)$，且 $b$ 或 $\nu$ 非零。因为 $\alpha>0$，它在无穷端无界。取

$$
r_t=\psi^{-1}(1/t),\quad a_t=r_t^{-1},\qquad t\downarrow0.
$$

则 $r_t\to\infty$。对任何 $\lambda>0$，

$$
\mathbb E e^{-\lambda X_t/a_t}
=\exp\left[-\frac{\psi(\lambda r_t)}{\psi(r_t)}\right]
\longrightarrow e^{-\lambda^\alpha}.
$$

若改为 $\psi$ 在零端正则变化且指数 $\alpha\in(0,1]$，令 $t\to\infty$，则 $1/t$ 最终位于 $\psi$ 的值域内，并用同一公式定义 $r_t$；此时 $r_t\to0$，仍有完全相同的变换极限。

当 $0<\alpha<1$ 时，$\lambda^\alpha$ 是 Bernstein 函数，其表示为

$$
\lambda^\alpha=\frac{\alpha}{\Gamma(1-\alpha)}
\int_0^\infty(1-e^{-\lambda x})x^{-1-\alpha}dx.
$$

第八十七章的尾积分恒等式或换元与分部积分直接证明它。由 Laplace 连续性，$X_t/a_t$ 弱收敛至具有变换 $e^{-\lambda^\alpha}$ 的正稳定分布，记随机变量为 $S_\alpha$。当 $\alpha=1$，极限是点质量 $\delta_1$，即 $X_t/a_t$ 依分布趋于常数一（也等价依概率趋于一，无需时间之间的联合关系）。两种结论均使用同一尺度方程 $t\psi(1/a_t)=1$。

例如 $\psi(\lambda)=b\lambda+\lambda^\beta$，$b>0,0<\beta<1$。无穷端线性项占优，故短时间尺度 $a_t\sim bt$，极限为一；零端分数幂项占优，故长时间 $a_t\sim t^{1/\beta}$，极限为 $S_\beta$。这里 $\sim$ 由方程和占优项直接得到，不能对两个时间端同时采用同一个幂指数。

## 88.3 幂指数零与紧化极限

若 $\psi$ 在无穷端缓慢变化且无界，或者在零端缓慢变化且趋于零，可以按前式取相应时间端的 $r_t$。此时比值 $\psi(\lambda r_t)/\psi(r_t)\to1$ 对每个 $\lambda>0$ 成立，Laplace 变换趋于常数 $e^{-1}$。这个常数在零点的右极限小于一，故没有半轴上的概率弱极限；若原半轴上有任意弱收敛子列，其极限变换必为此常数，与总质量一矛盾。

在紧化空间 $[0,\infty]$ 上则有精确弱极限

$$
\operatorname{Law}(X_t/a_t)\ \Longrightarrow\ e^{-1}\delta_0+(1-e^{-1})\delta_\infty.
$$

证明：将变量映射为 $V_t=e^{-X_t/a_t}\in[0,1]$，其所有正整数矩趋于 $e^{-1}$，零阶矩为一。这恰是 $\{0,1\}$ 上在一处有质量 $e^{-1}$ 的 Bernoulli 分布的矩。由单位区间多项式逼近得到弱收敛，再映回紧化半轴。由此，对每个固定 $R>0$，$\mathbb P(X_t/a_t\le R)\to e^{-1}$。例如 $\psi(\lambda)=\log(1+\lambda)$ 是无穷端无界缓慢变化的 Bernstein 函数；其短时间的尺度方程给 $r_t=e^{1/t}-1$。

## 88.4 习题

<div data-mb-exercise="ch88-ex01">

证明若对每个固定 $\lambda>0$，$L_n(\lambda)$ 逐点收敛到在零端连续延拓为一的函数，则上述概率连续性定理给出紧性。进一步说明只验证某一个正 $\lambda$ 的收敛为何不足以保证紧性。

</div>

<div data-mb-exercise="ch88-ex02">

对 $\psi(\lambda)=c\lambda^\alpha$，$c>0,0<\alpha<1$，求尺度 $a_t$，并验证归一化分布对于所有 $t>0$ 相同。

</div>

<div data-mb-exercise="ch88-ex03">

对 $\psi(\lambda)=\lambda^\alpha+\lambda^\beta$，$0<\alpha<\beta<1$，判断两个时间端的指数和尺度，并给出相应稳定极限。

</div>

<div data-mb-exercise="ch88-ex04">

若 $\psi(\lambda)=1-e^{-\lambda}$，解释何时尺度方程有解，求长时间的尺度首项与极限。并解释为何不能据此推断短时间也存在同一个尺度方程。

</div>

<div data-mb-exercise="ch88-ex05">

对 $\psi(\lambda)=\log(1+\lambda)$，求短时间精确尺度，证明紧化极限中的两个质量并解释为何在任何固定正阈值处的分布函数极限不是一个正常的有限随机变量分布函数。

</div>

[本章习题解答](SOLUTIONS.md#第八十八章)
