# 第二十二章　当 Bessel 的阶和自变量一起变大，转折处该换哪把尺

固定阶数时，自变量越大，Bessel 函数越像一条缓慢变幅的余弦。可是阶数也在长、两者接近相等时，这种说法漏掉了主贡献来到积分端点的过程。若仍用固定阶的展开，就无法看清最先几个振荡从哪里出现。本章从整数阶的一个实积分出发，推出正确的局部尺是阶数的三分之一次幂，并同时控制曲线和它的斜率。

## 22.1　把整数阶写成一个有三次端点的积分

对整数 $n\ge1$，从[第四章](04_bessel_equation_regular_series.md)的正则级数出发，
$$
e^{ix\sin\theta}=\exp\bigl((x/2)e^{i\theta}\bigr)
                 \exp\bigl(-(x/2)e^{-i\theta}\bigr).
$$
两指数级数在 $\theta\in[-\pi,\pi]$ 上绝对一致收敛，提取第 $n$ 个 Fourier 系数得到
$$
J_n(x)=\frac1\pi\int_0^\pi \cos(n\theta-x\sin\theta)\,d\theta .
\tag{22.1}
$$
事实上在级数的乘积里，第一个指数的幂比第二个大 $n$，于是系数等于 $\sum_{j\ge0}(-1)^j(x/2)^{n+2j}/[(n+j)!j!]$；将 $[-\pi,\pi]$ 的积分利用共轭对称折半，就得到 (22.1)。

取 $x=n+s n^{1/3}$，其中 $s$ 保持在固定区间 $[-S,S]$。近 $\theta=0$，相位为
$$
n\theta-x\sin\theta
=n(\theta-\sin\theta)-s n^{1/3}\sin\theta .
$$
令 $u=n^{1/3}\theta$，两项首次在同一尺度上变为 $u^3/6$ 与 $-su$。与[第二十一章](21_airy_stationary_phase_and_linear_turning_points.md)的 Airy 积分相比，还需一次 $u=2^{1/3}t$ 的缩放，才把三次项变成 $t^3/3$。

## 22.2　控制窗口外的尾，才能把局部展开真的用进积分

**定理 22.1（整数大阶的紧窗 $C^1$ 极限）。** 对固定 $S>0$，置
$$
F_n(s)=n^{1/3}J_n(n+s n^{1/3}),\qquad
A(s)=2^{1/3}\operatorname{Ai}(-2^{1/3}s).
$$
有下列对 $|s|\le S$ 一致的估计：
$$
F_n(s)=A(s)+O_S(n^{-1/6}),\qquad
F_n'(s)=A'(s)+O_S(n^{-1/12}) .
\tag{22.2}
$$
这里撇号指对窗口参数 $s$。第一个极限与 [NIST DLMF 的转折区展开](https://dlmf.nist.gov/10.19#iii) 的首项一致；下述端点实积分论证只要一个紧窗，给的是便于直接核查但不追求最优阶的界。

**证明。** 写 $x=n+s n^{1/3}>0$、$\Phi(\theta)=n\theta-x\sin\theta$，选 $\theta_0=U n^{-1/3}$，先取 $U$ 大过只依赖 $S$ 的常数，再使 $\theta_0<1$。在 $[\theta_0,\pi]$，用 $1-\cos\theta\ge2\theta^2/\pi^2$ 得
$$
\Phi'(\theta)=n(1-\cos\theta)-s n^{1/3}\cos\theta
\ge c_0 n\theta^2 .
$$
这里 $c_0>0$ 可在 $U$ 足够大后固定；同时 $\Phi''=x\sin\theta\ge0$。将 $e^{i\Phi}$ 的尾用 $1/(i\Phi')$ 分部积分，利用 $1/\Phi'$ 单调，边界项加全变差至多 $2/\Phi'(\theta_0)$。乘前置 $n^{1/3}$ 后，尾部为 $O_S(U^{-2})$。

有限积分可对 $s$ 微分：$F_n'(s)$ 对应 $n^{2/3}\sin\theta\sin\Phi$ 的积分。相同的分部积分中，振幅比值 $\sin\theta/\Phi'(\theta)$ 的导数分子为 $n\cos\theta-x$。在尾段上它不大于 $-2n\theta^2/\pi^2+S n^{1/3}<0$；因此这一非负比值在尾段下降。边界和全变差至多 $2\sin(\theta_0)/\Phi'(\theta_0)$，乘 $n^{2/3}$ 后为 $O_S(U^{-1})$。对极限相位 $\Psi(u)=u^3/6-su$，在 $[U,\infty)$ 的导数是 $u^2/2-s$；$1/\Psi'$ 和 $u/\Psi'$ 都最终正且下降。同一论证分别给极限的无振幅与 $u$ 振幅尾 $O_S(U^{-2})$ 与 $O_S(U^{-1})$。因此极限积分也可在紧 $s$ 区间逐次截断后按 $s$ 微分。

在 $0\le u\le U$ 的内段，Taylor 展开给
$$
\Phi(u n^{-1/3})=\Psi(u)+O_S\bigl(n^{-2/3}(u^3+u^5)\bigr),
\qquad
n^{1/3}\sin(u n^{-1/3})=u+O(n^{-2/3}u^3).
$$
用正弦或余弦差的绝对值不超过相位差，积分得无振幅内段误差 $O_S(n^{-2/3}U^6)$；对导数还要乘 $u$，以及加入振幅误差，合并得 $O_S(n^{-2/3}U^7)$（$U\ge1$）。取 $U=n^{1/12}$，两组内外误差分别平衡到 $n^{-1/6}$、$n^{-1/12}$。换元 $u=2^{1/3}t$，利用第二十一章的 Airy 实积分，极限是 $A(s)$，其导数为 $A'(s)=-2^{2/3}\operatorname{Ai}'(-2^{1/3}s)$。这证明了两条估计。

这些界不声称适用于随 $n$ 一起无界增长的 $|s|$。它们比只算出一个极限值多给出一条斜率信息，下一章用这条信息证明每个小窗内的零点只有一个。

## 习题

<div data-mb-exercise="ch22-ex01">

**习题 22.1。** 从两个指数的乘积中提取第 $n$ 个 Fourier 系数，写出它对小 $x$ 展开的前两项。说明为什么取实部后可将 $[-\pi,\pi]$ 改为 $[0,\pi]$。

</div>

<div data-mb-exercise="ch22-ex02">

**习题 22.2。** 设 $|s|\le2$、$U^2>2\pi^2$。证明在 $\theta\ge U n^{-1/3}$ 的尾段可取 $\Phi'(\theta)\ge n\theta^2/\pi^2$，且 $\sin\theta/\Phi'(\theta)$ 下降。指出这两条分别在哪里用于导数尾的估计。

</div>

<div data-mb-exercise="ch22-ex03">

**习题 22.3。** 不用正文的平衡取法，改取 $U=n^{1/16}$。按同样的内外界，分别给出 $F_n$ 与 $F_n'$ 的误差阶，并解释为什么它们比 (22.2) 弱。

</div>

<div data-mb-exercise="ch22-ex04">

**习题 22.4。** 写出 $s=0$ 时 $n^{1/3}J_n(n)$ 与 $n^{2/3}J_n'(n)$ 的极限，使用[第二十章](20_airy_contour_and_positive_axis_asymptotics.md)的 Airy 初值，核对两个极限的符号。这里 $J_n'$ 指对自变量求导。

</div>

<div data-mb-exercise="ch22-ex05">

**习题 22.5。** 从 $\pi^{-1}\int_0^\infty \cos(u^3/6-su)\,du$ 写出对 $s$ 微分后的振幅及函数，并说明符号。另由复合函数的链式法则验证 $F_n'(s)$ 的确对应 $n^{2/3}J_n'$，而非 $n^{1/3}J_n'$。

</div>

[本章习题解答](SOLUTIONS.md#第二十二章)
