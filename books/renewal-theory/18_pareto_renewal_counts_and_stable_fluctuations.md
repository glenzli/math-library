# 第十八章　平均等待时间还有限，为什么更新计数已经不是正态波动

大多数更新间隔不长，偶尔的一次却可能拖去很大一段观测时间。如果这些间隔的均值还有限，总更新次数的一阶尺度仍是时间除以平均间隔；但方差已经发散时，不能再期待第五章的平方根正态误差。我们选一类能直接计算变换的长尾间隔，先看等待总和，再把这个结果反过来读成更新计数。

## 18.1　有限均值的幂律间隔

取 $1<\alpha<2$，令独立同分布的间隔 $X_i$ 具有标准 Pareto 律：
$$
 \mathbb P(X_i>x)=x^{-\alpha}\quad(x\ge1),\qquad
 \text{密度 }\alpha x^{-\alpha-1}\mathbf1_{[1,\infty)}(x).
$$
记 $\mu=\mathbb E X_i=\alpha/(\alpha-1)$，$S_n=\sum_{i=1}^n X_i$、$S_0=0$，以及 $N(t)=\max\{n:S_n\le t\}$。大数定律仍给 $S_n/n\to\mu$，其逆关系 $S_{N(t)}\le t<S_{N(t)+1}$ 给 $N(t)/t\to1/\mu$。然而 $\mathbb E X_i^2=\infty$，[第五章](05_renewal_counts_and_reward_fluctuations.md)的有限方差正态结论不再适用。

**命题 18.1（Pareto 和的稳定尺度）。** 令 $a_n=n^{1/\alpha}$。则
$$
 \frac{S_n-n\mu}{a_n}\ \xrightarrow{\mathrm d}\ Z_\alpha,\qquad
 \mathbb E e^{iu Z_\alpha}
 =\exp\left\{\alpha\int_0^\infty
       (e^{iu x}-1-iu x)x^{-\alpha-1}\,dx\right\}.
\tag{18.1}
$$
这个极限非退化且无原子。下章另一段 $\alpha$ 取值下出现的非负稳定变量不是这里经过中心化的 $Z_\alpha$。

**证明。** 将 Pareto 密度积分中的变量除以 $a_n$，并用 $n a_n^{-\alpha}=1$，得到
$$
 n\bigl(\mathbb E e^{iu X_1/a_n}-1-iu\mu/a_n\bigr)
 =\alpha\int_{1/a_n}^{\infty}(e^{iu x}-1-iu x)x^{-\alpha-1}\,dx.
$$
靠近零，括号的绝对值不超过 $u^2 x^2/2$；远离零，不超过 $2+|u|x$。所以积分绝对可积，并在 $u$ 的紧区间上有统一支配，极限指数是连续函数。记 $\varphi_n=\mathbb E e^{iu X_1/a_n}$，则 $|\varphi_n-1|\le |u|\mu/a_n$。在一附近取对数，$\log\varphi_n-(\varphi_n-1)=O(a_n^{-2})$；而 $n a_n^{-2}\to0$。因此中心化和的特征函数 $\exp(n\log\varphi_n-iu n\mu/a_n)$ 收敛到 (18.1) 右边，由 Lévy 连续性定理得到分布极限。

该指数的实部等于 $-C_\alpha |u|^\alpha$，其中 $C_\alpha=\alpha\int_0^\infty(1-\cos x)x^{-\alpha-1}dx$ 有限且正。这由变量替换及余弦的偶性直接得到。故极限特征函数绝对值在整条实轴可积，Fourier 反演给连续密度；它也不可能是常数的分布，因为每个非零 $u$ 的特征函数模都严格小于一。指数还满足正比例缩放 $\psi(vu)=v^\alpha\psi(u)$（$v>0$），这正解释了这里的稳定叠加尺度。

## 18.2　一次超长等待，对计数造成相反符号的误差

**定理 18.2（有限均值更新计数的稳定波动）。** 令 $m_t=\lfloor t/\mu\rfloor$，则
$$
 \frac{N(t)-t/\mu}{a_{m_t}/\mu}\ \xrightarrow{\mathrm d}\ -Z_\alpha .
\tag{18.2}
$$
因而计数的自然波动尺度是 $t^{1/\alpha}$，比 $\sqrt{t}$ 大；反号是由计数反演产生的。

**证明。** 固定实数 $z$，设 $n_t=\lfloor t/\mu+z\,a_{m_t}/\mu\rfloor+1$（对足够大的 $t$ 它为正）。计数不超过括号内的整数，当且仅当 $S_{n_t}>t$。又 $a_{m_t}=o(t)$，使 $n_t/m_t\to1$、$a_{n_t}/a_{m_t}\to1$；舍入误差有界，于是
$$
 \frac{t-\mu n_t}{a_{n_t}}\longrightarrow -z.
$$
应用 (18.1) 于指标 $n_t$，极限的连续密度使概率 $\mathbb P(S_{n_t}>t)$ 趋到 $\mathbb P(Z_\alpha>-z)=\mathbb P(-Z_\alpha\le z)$。这正是 (18.2)。直观上，某几段间隔太长使固定次数的总耗时偏大，在同一钟表时间内便只能完成更少次数；并非计数和耗时各自获得了独立的一份噪声。

## 习题

<div data-mb-exercise="ch18-ex01">

**习题 18.1。** 从密度直接计算 $\mu$ 与二阶矩，说明为什么大数定律的线性计数尺度仍正确，而有限方差的正态波动定理不能引用。

</div>

<div data-mb-exercise="ch18-ex02">

**习题 18.2。** 对 (18.1) 的积分，将 $x\in(0,1]$ 与 $x>1$ 分开，写出可积上界各自所需的 $\alpha$ 条件。再证明积分指数的实部为 $-C_\alpha|u|^\alpha$。

</div>

<div data-mb-exercise="ch18-ex03">

**习题 18.3。** 将 (18.2) 改写成直接除以 $t^{1/\alpha}$ 的极限；对 $\alpha=3/2$，给出具体的系数。

</div>

<div data-mb-exercise="ch18-ex04">

**习题 18.4。** 若第一段等待改为一个几乎处处有限的非负变量 $D$，随后仍为同一 Pareto 序列，证明以同一中心和尺度归一的延迟计数仍有 (18.2) 的极限。

</div>

<div data-mb-exercise="ch18-ex05">

**习题 18.5。** 用稳定指数的尺度性质证明，$m$ 个独立 $Z_\alpha$ 的和除以 $m^{1/\alpha}$ 与 $Z_\alpha$ 同分布。说明为什么这个极限不是非退化高斯分布。

</div>

[本章习题解答](SOLUTIONS.md#第十八章)
