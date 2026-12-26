# 第二章　内圈先验、条件稳定与频率截断

只要外圈数据相容，就能按第一章的公式继续到内圈。实际测量总会留下误差，增长很快的高频因子会把这些误差一并放大。若能在较深的位置先给解的大小设界，就可以把外圈的数据误差与内圈的增长上限结合起来，得到中间截面的精确稳定指数。计算时还可以只传递一部分频率，让舍弃真实信号和放大测量误差这两种代价同时受控。

## 2.1 内圈与外圈的界怎样在中间相遇

沿用[第一章](01_outer_cauchy_data_and_exact_compatibility.md)的 $s\in[0,L]$、Fourier 系数及归一化圆周 $L^2$ 范数。对一个闭圆环光滑解，将非零模态分为

$$
W(s,\theta)=\sum_{m\ne0} A_m e^{-|m|s} e^{im\theta},\qquad
V(s,\theta)=\sum_{m\ne0} B_m e^{|m|s} e^{im\theta}.
$$

则 $U=f_0-sg_0+W+V$，且 $\|W(s,\cdot)\|_2\le\|W(0,\cdot)\|_2$。$V$ 由外圈两份数据按式 (1.4) 确定。下述估计也适用于任何满足 $\sum_{m\ne0}|B_m|^2 e^{2|m|L}<\infty$ 的系数序列，此时每个截面的级数按 $L^2$ 理解。

<a id="annulus-intermediate-holder-stability"></a>

**定理 2.1（中间截面的 Hölder 界）。** 设 $0<s<L$，记 $\eta=s/L$。若 $\|V(0)\|_2\le \epsilon$、$\|V(L)\|_2\le M$，其中 $\epsilon,M\ge0$，则

$$
\|V(s)\|_2\le\epsilon^{1-\eta}M^\eta .
\tag{2.1}
$$

零均值增长项中的每个系数也满足 $|B_m|\le\min\{\epsilon,Me^{-|m|L}\}$。这里 $\|V(L)\|_2$ 是对内圈增长部分的上界。

**证明。** 由 Parseval，

$$
\|V(s)\|_2^2
=\sum_{m\ne0}(|B_m|^2)^{1-\eta}
             (|B_m|^2 e^{2|m|L})^\eta .
$$

用指数 $1/(1-\eta)$ 与 $1/\eta$ 的 Hölder 不等式控制和式，再取平方根，便得到 (2.1)。两端和式中的任一项都受该和式上界控制，因而得到逐系数的估计。$\square$

若已知的是整份内圈截面 $\|U(L)\|_2\le P$，也能得到所需的增长项上界。为写清外圈数据的大小，令 $\mathcal R g$ 的零系数为零、非零系数为 $g_m/|m|$，设

$$
E=|f_0|+L|g_0|+\|f-f_0\|_2+\|\mathcal Rg\|_2 .
$$

由 (1.4) 和 Parseval，$\|W(0)\|_2,\|V(0)\|_2\le E/2$。并且 $\|V(L)\|_2\le P+\|W(L)\|_2\le P+E/2$，这里先从 $U(L)$ 去掉零模态，投影不增大 $L^2$ 范数。零模态与 $W(s)$ 合计的范数至多为 $E$，因此

$$
\|U(s)\|_2
\le E+(E/2)^{1-s/L}(P+E/2)^{s/L}
\quad(0<s<L).
\tag{2.2}
$$

同一个估计可用于两条解的差。若只知道每条解的内圈范数至多 $P_0$，则两条解的差在内圈的上界可取 $2P_0$。由此，外圈的数据误差越小，中间截面的重建误差也会缩小。

<a id="annulus-single-mode-sharpness"></a>

**命题 2.2（指数的锐性和无先验的不稳定）。** 对固定 $0<s<L$，在 (2.1) 这类端点乘幂估计中，$\epsilon$ 的指数 $1-s/L$ 不能再增加，即使内圈上界固定为一。若不限制内圈大小，则任意固定深度 $s_0\in(0,L]$ 都存在一列闭圆环光滑调和解，其外圈两份数据都在 $C^\infty(\mathbb T)$ 中趋于零，而该深度的截面范数恒为一。

**证明。** 令 $n$ 为正整数，取

$$
U_n(s,\theta)=e^{n(s-L)}e^{in\theta}.
$$

它只有一个增长模态，$\|U_n(0)\|_2=e^{-nL}$、$\|U_n(L)\|_2=1$，而 $\|U_n(s)\|_2=(e^{-nL})^{1-s/L}$。所以 (2.1) 正好取等，若把外圈指数换成更大的数，任何与 $n$ 无关的常数都会被违背。同一组解的整份外圈数据范数为 $E=2e^{-nL}$，因此以 $E$ 衡量外圈误差也有相同的最优指数。为得到第二条，改用 $U_n(s,\theta)=e^{n(s-s_0)}e^{in\theta}$。它在 $s=s_0$ 的范数是一。外圈两读数为 $e^{-ns_0}e^{in\theta}$ 与 $-n e^{-ns_0}e^{in\theta}$。它们的每阶角导数都由一个关于 $n$ 的多项式乘 $e^{-ns_0}$ 控制，故在 $C^\infty$ 中趋于零。$\square$

## 2.2 截断频率后两种误差各有多大

假设外圈测得的增长系数为 $\widetilde B_m$，其总误差满足

$$
\left(\sum_{m\ne0}|\widetilde B_m-B_m|^2\right)^{1/2}
\le\delta .
$$

给定整数 $N\ge0$，在深度 $s$ 只传播 $0<|m|\le N$ 的测量值，记结果为

$$
\widetilde V_N(s,\theta)
=\sum_{0<|m|\le N}\widetilde B_m e^{|m|s}e^{im\theta}.
$$

若 $N=0$，这一和为空。零模态和衰减部分可按各自公式另行传播。

<a id="annulus-noise-cutoff-balance"></a>

**定理 2.3（截断误差与平衡频率）。** 若 $\|V(L)\|_2\le M$，则对 $0<s<L$，

$$
\|\widetilde V_N(s)-V(s)\|_2
\le e^{Ns}\delta+M e^{-(N+1)(L-s)} .
\tag{2.3}
$$

若 $0<\delta<M$，取 $N=\lfloor L^{-1}\log(M/\delta)\rfloor$，则

$$
\|\widetilde V_N(s)-V(s)\|_2
\le 2\,\delta^{1-s/L}M^{s/L}.
\tag{2.4}
$$

**证明。** 在保留的频率中，误差系数是 $(\widetilde B_m-B_m)e^{|m|s}$，用 Parseval 可将其范数控制在 $e^{Ns}\delta$ 以下。对于丢弃的频率，真系数在 $s$ 处等于 $(B_m e^{|m|L})e^{-|m|(L-s)}$，因 $|m|\ge N+1$，这一部分范数不超过 $M e^{-(N+1)(L-s)}$。相加即得 (2.3)。用 $N\le L^{-1}\log(M/\delta)<N+1$，可将第一项与第二项分别控制在 $\delta^{1-s/L}M^{s/L}$ 以下，故得 (2.4)。$\square$

例如 $L=1$、$M=1$、$\delta=e^{-4}$ 时，可取 $N=4$。在半深度 $s=1/2$，传播的测量误差至多为 $e^{-2}$，真信号的被截去部分至多为 $e^{-5/2}$。这个计算只使用测量误差界和内圈先验，可以在解未知时决定截断频率。

## 习题

<div data-mb-exercise="annulus-02-one-mode-equality">

**2.1** 令 $L=\log3$，$V(s,\theta)=e^{2(s-L)}e^{2i\theta}$。在 $s=0,L/2,L$ 三处算出 $L^2$ 范数，并检验 (2.1) 的等号。

</div>

<div data-mb-exercise="annulus-02-cutoff-integer-choice">

**2.2** 取 $M=1$、$\delta=e^{-5L/2}$。求定理 2.3 给出的截断频率，并在 $s=L/3$ 写出两项具体误差上界。

</div>

<div data-mb-exercise="annulus-02-data-noise-preconditioning">

**2.3** 若都在归一化 $L^2$ 中测得外圈数据 $\widetilde f,\widetilde g$，证明由它们按式 (1.4) 构造的增长系数误差至多为
$$
\tfrac12\bigl(\|\widetilde f-f\|_2+\|\widetilde g-g\|_2\bigr).
$$
再写出保留 $\mathcal R$ 时更精确的版本。

</div>

<div data-mb-exercise="annulus-02-inner-endpoint-instability">

**2.4** 即使已有整份内圈截面的先验 $\|U(L)\|_2\le1$，证明内圈截面也未必随外圈数据趋于零而趋于零。说明这为什么与 (2.2) 给出的中间截面估计相容。

</div>

<div data-mb-exercise="annulus-02-separate-error-extremizers">

**2.5** 固定 $N\ge1$ 与 $0<s<L$。先构造一类只有测量误差的系数，使 (2.3) 的第一项精确达到。再构造无测量误差且只有一个遗漏频率的真解，使第二项精确达到。

</div>
