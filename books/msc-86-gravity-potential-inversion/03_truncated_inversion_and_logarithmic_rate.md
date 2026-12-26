# 第三章　截断反算误差为什么只按对数下降

深度固定后，可以逐个反算薄层源的 Fourier 系数。但多反算一个高波数，就可能把很小的观测误差乘上很大的指数。给密度图一个光滑性上界，便能同时估计保留波数内的噪声和舍弃波数外的真实信号。本章先算出一个可用的截断上界，再构造两个完全无法用有噪数据区分的薄层，证明对数阶已经是最坏情形下的精度界。

## 3.1　精确地拆开噪声与尾项

固定[第二章](02_exact_single_sheet_and_equivalent_sources.md)中的单层深度 $d>0$。设 $\widetilde y=A_d\sigma+\eta$，其中误差 $\eta\in L^2_0$，$\|\eta\|_2\le\delta$。对 $s>0$，采用 Sobolev 范数

$$
\|\sigma\|_{H^s}^2
=\sum_{k\ne0}(1+q_k^2)^s|\widehat\sigma(k)|^2,\qquad
\|\sigma\|_{H^s}\le R .
$$

这里 $R>0$ 是给定的正则性上界。对正整数 $N$，记 $\Pi_N$ 为保留 $0<q_k\le N$ 的正交投影。定义截断反算 $\sigma_N$ 为

$$
\widehat{\sigma_N}(k)
=\begin{cases}
e^{dq_k}\widehat{\widetilde y}(k), & 0<q_k\le N,\\
0, & q_k>N\text{ 或 }k=0 .
\end{cases}
$$

保留区中的误差就是指数放大的噪声，舍弃区是 $-(I-\Pi_N)\sigma$。两者位于互相正交的模式，由 Parseval 有

$$
\begin{aligned}
\|\sigma_N-\sigma\|_2^2
&=\sum_{0<q_k\le N}e^{2dq_k}|\widehat\eta(k)|^2
+\sum_{q_k>N}|\widehat\sigma(k)|^2\\
&\le e^{2dN}\delta^2+(1+N^2)^{-s}R^2.
\end{aligned}
\tag{3.1}
$$

若真正的源为零、误差恰为 $\eta=\delta\varphi_N$，则重建误差范数等于第一项的平方根 $\delta e^{dN}$；这个放大量确实能在单个光滑模式上实现。

## 3.2　选取随噪声尺度增长的截止波数

取 $0<\delta<R$，记 $L=\log(R/\delta)$。当 $L\ge\max(1,4d)$，取

$$
N=\left\lfloor\frac{L}{2d}\right\rfloor,\qquad N\ge\frac{L}{4d}.
$$

由 (3.1)，保留区误差范数不超过 $\delta e^{L/2}=R e^{-L/2}$，舍弃区误差不超过 $R(4d/L)^s$。对 $L\ge1$，由于函数 $x^s e^{-x/2}$ 在 $x=2s$ 取其正半轴最大值，

$$
\|\sigma_N-\sigma\|_2
\le C_{d,s} R L^{-s},\qquad
C_{d,s}=(2s/e)^s+(4d)^s .
\tag{3.2}
$$

例如取 $d=\log2$、$R=1$、$\delta=2^{-16}$、$s=2$，则 $N=8$。式 (3.1) 的保留区误差上界是 $1/256$，尾项上界是 $1/65$。这两个数分别来自观测噪声与源的光滑性，随 $N$ 朝相反方向变化。

## 3.3　任意反算规则都要面对的两个等数据源

**定理 3.1（固定 Sobolev 先验的匹配对数阶）。** 令最坏重建误差取遍所有确定性反算规则 $\mathcal R$，

$$
\mathfrak E(d,s,R,\delta)
=\inf_{\mathcal R}
\sup_{\substack{\|\sigma\|_{H^s}\le R\\\|\eta\|_2\le\delta}}
\|\mathcal R(A_d\sigma+\eta)-\sigma\|_2 .
$$

在 $d,s$ 固定且 $L=\log(R/\delta)\ge\max(1,4d)$ 时，

$$
(d^{-1}+2)^{-s}R L^{-s}
\ \le\ \mathfrak E(d,s,R,\delta)
\ \le\ C_{d,s}R L^{-s}.
\tag{3.3}
$$

**证明。** 上界由 §3.2 的一条明确反算规则给出。为证明下界，取 $n=\lceil L/d\rceil$ 及两个源

$$
\sigma_\pm=\pm a_n\varphi_n,\qquad
a_n=R(1+n^2)^{-s/2}.
$$

它们的 $H^s$ 范数都恰为 $R$，观测范数都是 $a_ne^{-dn}\le R e^{-L}=\delta$。对两个源分别取噪声 $\eta_\pm=-A_d\sigma_\pm$，就得到完全相同的数据零。任意规则对这组数据只能给一个输出。由三角不等式，它到两张源图的距离中至少一个不小于 $\tfrac12\|\sigma_+-\sigma_-\|_2=a_n$。

由于 $L\ge1$，有 $\sqrt{1+n^2}\le1+n\le L/d+2\le(d^{-1}+2)L$，所以下界由 $a_n$ 得出。$\square$

这里的对数阶是在定深、单层和固定 $H^s$ 上界的模型内得到的。第二章的等效源给出了另一种情况：若两个源在无噪声时就有相同的上方数据，降低噪声也不能用这些数据区分它们。

## 习题

<div data-mb-exercise="single-mode-noise-saturates-gain">

**3.1　构造达到最大放大的噪声。** 固定 $d,\delta>0$ 和正整数 $N$。在 $\sigma=0$ 时，给出一个允许的实噪声使截断逆的误差达到 $\delta e^{dN}$。比较把截止从 $N$ 提到 $N+1$ 后所允许的最坏噪声放大量。

</div>

<div data-mb-exercise="first-discarded-mode-bias">

**3.2　只在第一个舍去的波数上放信号。** 取 $\sigma=R(1+(N+1)^2)^{-s/2}\varphi_{N+1}$，且 $\eta=0$。求实际重建误差，并比较它与 (3.1) 的尾项范数界在 $N\to\infty$ 时的比例。

</div>

<div data-mb-exercise="numerical-cutoff-upper-and-lower-errors">

**3.3　比较一组噪声量级的上下界。** 对 $d=\log2$、$s=2$、$R=1$、$\delta=2^{-16}$，从 (3.1) 用 $N=8$ 写出误差范数的平方根上界。再用定理 3.1 证明中的 $n=16$ 构造具体的最坏情形下界。

</div>

<div data-mb-exercise="l2-prior-without-uniform-convergence">

**3.4　如果先验只给 $L^2$ 范数。** 把先验改成 $\|\sigma\|_2\le R$。对任意 $\delta>0$，用一对相反的高频源证明最坏误差至少为 $R$。找一个上界也恰是 $R$ 的规则。

</div>

<div data-mb-exercise="fractional-log-cutoff-and-aggressive-limit">

**3.5　截止还能设得更高吗。** 设 $0<\vartheta<1$ 固定，取 $N=\lfloor\vartheta L/d\rfloor$。证明当 $L$ 充分大时 (3.1) 仍给 $L^{-s}$ 阶误差界。再令 $\vartheta=1$，构造趋于零的噪声序列，使这个更高截止的反算误差不趋于零。

</div>

[查看习题解答](SOLUTIONS.md#第三章)
