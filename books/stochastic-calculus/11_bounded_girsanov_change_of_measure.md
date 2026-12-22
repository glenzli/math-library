# 第十一章　给路径重新称重，漂移为什么会改变

给一条随机路径加上直线，会改变路径本身。还有另一种做法：路径一点不动，只增加某些路径出现的权重，同时减少另一些路径的权重。对正态变量，这个办法不过是把指数乘进密度后配方；对连续时间的整条路，新的权重还得和每个中途时刻相容。如果权重的倾向可以根据已经发生的路径调整，后面的增量就不再是简单加一个固定常数。本章用指数鞅构造这套权重，并从条件特征函数检验：扣掉哪一项之后，原来的坐标过程才在新概率下恢复为布朗运动。

## 11.1 指数权重不是自动归一化的

在满足通常条件的过滤概率空间上，设 $W$ 是相对于该过滤族的标准布朗运动。固定 $0<T<\infty$，让 $\theta$ 为 $[0,T]$ 上有界可预测过程，$|\theta_s|\le K$ 几乎处处（对 $ds\otimes d\mathbb P$）。记
$$
Z_t=\exp\!\left(\int_0^t\theta_s\,dW_s-\frac12\int_0^t\theta_s^2\,ds\right),\quad 0\le t\le T.
$$

**引理 11.1（有限时域上的真鞅）。** $Z$ 是严格正的连续真鞅，且 $\mathbb E_{\mathbb P}[Z_t^2]\le e^{K^2t}$。

**证明。** 用[第七章](07_ito_formula_for_continuous_ito_processes.md)的公式得到 $dZ_t=Z_t\theta_t\,dW_t$，$Z_0=1$。这首先只给出局部鞅。对整数 $n>1$，令 $\rho_n$ 为 $Z$ 首次达到 $n$ 的时刻，在 $[0,T]$ 未达到则记为 $\infty$。停下后的随机积分被积函数有界，故 $Z_{t\wedge\rho_n}$ 为真鞅。再用 Itô 公式计算平方，停下后的随机积分仍均值为零，于是
$$
\mathbb E_{\mathbb P} Z_{t\wedge\rho_n}^2
=1+\mathbb E_{\mathbb P}\int_0^t \mathbf 1_{\{s\le\rho_n\}}Z_s^2\theta_s^2\,ds
\le 1+K^2\int_0^t \mathbb E_{\mathbb P} Z_{s\wedge\rho_n}^2\,ds.
$$
Gronwall 不等式给出统一上界 $e^{K^2t}$。由于连续的 $Z$ 在紧时域上几乎必然有界，停下后的变量逐点趋向 $Z_t$；由平方上界及一致可积性，对每个 $t$ 也在 $L^1$ 中收敛。将停下的鞅等式取极限，得到真鞅；Fatou 引理保留平方上界。 $\square$

定义 $\mathcal F_T$ 上的新概率为
$$
\mathbb Q(A)=\mathbb E_{\mathbb P}[Z_T\mathbf 1_A].
$$
由引理知总质量为 $1$，且 $Z_T>0$ 几乎必然，因此 $\mathbb Q$ 与 $\mathbb P$ 在 $\mathcal F_T$ 上等价。鞅性质说明，限制在 $\mathcal F_t$ 时的密度恰是 $Z_t$，而不需要提前知道终点。对任意有界的 $\mathcal F_t$ 可测 $H$ 和 $s\le t$，
$$
\mathbb E_{\mathbb Q}[H\mid\mathcal F_s]=
\frac{\mathbb E_{\mathbb P}[Z_t H\mid\mathcal F_s]}{Z_s}.
$$
验证只需在共同的 $\mathcal F_s$ 事件上积分，两边都还原为同一个加权积分。

## 11.2 用条件特征函数检验新噪声

**定理 11.2（有界倾斜下的 Girsanov 公式）。** 在上述假设下，
$$
W_t^{\mathbb Q}=W_t-\int_0^t\theta_u\,du
$$
在 $\mathbb Q$ 下是 $[0,T]$ 上相对于原过滤族的标准布朗运动。

**证明。** 固定 $\xi\in\mathbb R$，令 $M^\xi_t=\exp(i\xi W_t^{\mathbb Q}+\xi^2t/2)$。目前只知道 $W^{\mathbb Q}$ 在旧测度下是布朗运动加有限变差过程，可以在 $\mathbb P$ 下使用 Itô 公式（对实部、虚部分别用）。二次变差项与 $\xi^2t/2$ 抵消，得到
$$
dM^\xi_t=i\xi M^\xi_t\,dW_t-i\xi M^\xi_t\theta_t\,dt.
$$
乘积 $Z_tM_t^\xi$ 的交叉项是 $i\xi Z_tM_t^\xi\theta_tdt$，抵消漂移；余项是 $ZM^\xi(\theta+i\xi)dW$。由于 $|M^\xi_t|=e^{\xi^2t/2}$ 在固定时域有界，且 $Z$ 的平方期望有引理的界，这一随机积分平方可积。所以 $ZM^\xi$ 是 $\mathbb P$ 下的真鞅，而条件换测度公式给出 $\mathbb E_{\mathbb Q}[M^\xi_t\mid\mathcal F_s]=M^\xi_s$。

因此对任意 $A\in\mathcal F_s$，
$$
\mathbb E_{\mathbb Q}\!\left[\mathbf 1_A e^{i\xi(W_t^{\mathbb Q}-W_s^{\mathbb Q})}\right]
=\mathbb Q(A)e^{-\xi^2(t-s)/2}.
$$
对每个 $A$ 使用有限测度的特征函数唯一性，就得到该增量独立于 $\mathcal F_s$，且服从 $N(0,t-s)$。结合连续路径及初值 $0$，这正是布朗运动的定义。 $\square$

## 11.3 同一坐标在不同概率下有不同漂移

若 $\theta\equiv\nu$，权重 $Z_t=e^{\nu W_t-\nu^2t/2}$ 使原坐标的均值变为 $\mathbb E_{\mathbb Q}W_t=\nu t$，方差保持 $t$。注意符号：这个**正**号的指数倾斜会使 $W$ 在新概率下带有**正**漂移，必须减去 $\nu t$ 才是新布朗运动。

对于有固定漂移的过程 $X_t=x_0+at+\sigma W_t$，若 $\sigma\ne0$，选 $\theta=-a/\sigma$，公式 $W_t=W_t^{\mathbb Q}+\theta t$ 便给出 $X_t=x_0+\sigma W_t^{\mathbb Q}$。路径没有改变，均值改变是因为观测同一条路径的概率变了。这里的等价只断言在给定的有限时域内成立；零漂移和常数非零漂移的无限时域路径律可以互相奇异。

## 习题

[查看本章题解](SOLUTIONS.md#第十一章)

<div data-mb-exercise="ch11-ex01">

**练习 11.1。** 令 $\theta_t=\nu$。写出 $Z_T$，直接对 $W_t$ 的正态密度配方，求它在 $\mathbb Q$ 下的分布（$t>0$）。

</div>

<div data-mb-exercise="ch11-ex02">

**练习 11.2。** 令 $m=T/2$，在 $[0,m]$ 取 $\theta=0$，在 $(m,T]$ 取 $\theta_t=\kappa\,\mathrm{sgn}(W_m)$，且 $\mathrm{sgn}(0)=0$。求 $Z_T$，说明为什么早期路径律不变，并求 $W_T-W_m$ 在 $\mathbb Q$ 下给定 $\mathcal F_m$ 的条件分布。

</div>

<div data-mb-exercise="ch11-ex03">

**练习 11.3。** 令 $\theta$ 是确定分割上的有界可预测阶梯过程。用有限和验证
$$
Z_t^{-1}=\exp\!\left(-\int_0^t\theta_s\,dW_s^{\mathbb Q}-\tfrac12\int_0^t\theta_s^2\,ds\right).
$$
解释此式在 $\mathcal F_t$ 上对应哪一个密度。

</div>

<div data-mb-exercise="ch11-ex04">

**练习 11.4。** 令 $X_t=3-4t+2W_t$。选常数 $\theta$ 使得 $X$ 在 $\mathbb Q$ 下没有漂移，写出 $Z_T$ 及 $X_T$ 在两个概率下的分布。用端点正态密度的比值复核结果。

</div>

<div data-mb-exercise="ch11-ex05">

**练习 11.5。** 在 $C([0,\infty),\mathbb R)$ 上，证明标准布朗运动的路径律和带非零常数漂移 $\nu$ 的布朗运动的路径律互相奇异。为什么这不违背定理 11.2？

</div>

## 延伸阅读

从有界倾斜到更一般的测度变换，可阅读 [Girsanov 的原始论文](https://www.mathnet.ru/php/archive.phtml?jrnid=tvp&option_lang=eng&paperid=4837&wshow=paper)。去掉有界假设后，指数的局部鞅性质不能代替归一化；建新概率之前仍然要证明需要的真鞅性质。
