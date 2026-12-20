# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 题解。** 由题给的级数判别，
$$
\sum_{n=1}^{\infty}|y_n^{(p)}|^2=\sum_{n=1}^{\infty}n^{-2p}
$$
收敛当且仅当 $2p>1$，所以 $y^{(p)}\in\ell^2$ 当且仅当 $p>1/2$。

由命题 1.2，若有解，则 $x_n=y_n^{(p)}/a_n=n^{1-p}$。它的平方和是 $\sum_{n\ge1}n^{-(2p-2)}$，收敛当且仅当 $2p-2>1$，即 $p>3/2$。这个条件也保证读数属于 $\ell^2$，因此它恰好是 $y^{(p)}\in\mathcal R(A)$ 的条件。此时唯一的解为 $x=(n^{1-p})_{n\ge1}$。特别地，$p=1/2$ 时读数不在 $\ell^2$ 中；$p=3/2$ 时读数在 $\ell^2$ 中，但商的平方和是发散的调和级数。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 题解。** 沿用命题 1.4 的 $c_0=0$ 和 $c_m=1/a_m$（$m\ge1$）。由该命题，所求上确界不超过
$$
\left(c_m^2\delta^2+\sum_{n>m}|x_n|^2\right)^{1/2}.
$$
若 $m\ge1$，取 $\eta=\delta e_m$，则在保留的坐标中，噪声只落在放大因子为 $c_m$ 的第 $m$ 项上。命题 1.4 的误差恒等式给出等号。若 $m=0$，重建始终为零，误差等于 $\|x\|_2$，也就是上式的值，取 $\eta=0$ 即可。因此上式就是所求上确界，而且可以达到。

再限制 $\|x\|_2\le1$。尾和 $\sum_{n>m}|x_n|^2$ 至多为 $1$，取 $x=e_{m+1}$ 则恰好等于 $1$。所以对信号和噪声一同取上确界，结果是 $\sqrt{1+c_m^2\delta^2}$。无论怎样选 $m=m(\delta)$，这个量都不小于 $1$，不会趋于零。定理 1.5 固定了 $x$，而这里达到最大尾和的信号可以随截断点改变，两者并不矛盾。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 题解。** 若 $m(\delta)$ 不趋于无穷，就有一个固定的 $L\in\mathbb N_0$，使得对任意小的正 $\delta$ 都可能有 $m(\delta)\le L$。于是可以选取一列趋于零的正数 $\delta_j$，使每个 $m(\delta_j)\le L$。

取固定信号 $x=e_{L+1}$，并对每个 $\delta_j$ 都使用精确读数 $v=Ax$。它满足 $\|v-Ax\|_2=0\le\delta_j$。由命题 1.4 的 $R_mA=P_m$，
$$
R_{m(\delta_j)}v=P_{m(\delta_j)}e_{L+1}=0.
$$
于是定理 1.5 中的上确界沿这列 $\delta_j$ 至少为 $1$，与假定矛盾。因此 $m(\delta)\to\infty$。

现在对充分小的正 $\delta$ 有 $m(\delta)\ge1$。取固定信号 $x=0$，但让读数随 $\delta$ 变化：$v=\delta e_{m(\delta)}$。这个读数满足 $\|v-Ax\|_2=\delta$。由定义 1.3，
$$
\|R_{m(\delta)}v-x\|_2=\frac{\delta}{a_{m(\delta)}}.
$$
它不超过假定趋于零的上确界，故 $\delta/a_{m(\delta)}\to0$。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 题解。** 由于 $s>0$，对 $n>m$ 有 $n^{2s}\ge(m+1)^{2s}$。故
$$
\|(I-P_m)x\|_2^2
=\sum_{n>m}|x_n|^2
\le (m+1)^{-2s}\sum_{n>m}n^{2s}|x_n|^2
\le \frac{M^2}{(m+1)^{2s}}.
$$
开平方就得到尾部估计。由于 $a_m=1/m$（$m\ge1$），命题 1.4 给出
$$
\|R_m(Ax+\eta)-x\|_2^2
\le (m\delta)^2+\left(\frac{M}{(m+1)^s}\right)^2.
$$

为了让这两个误差项处于同一数量级，先在正实数中解 $\delta t=Mt^{-s}$，得到 $t=(M/\delta)^{1/(s+1)}$。由 $\delta\le M$ 知 $t\ge1$，可取 $m=\lfloor t\rfloor\ge1$。此时 $m\le t<m+1$，所以
$$
m\delta\le t\delta,\qquad
\frac{M}{(m+1)^s}\le Mt^{-s},\qquad
t\delta=Mt^{-s}=M^{1/(s+1)}\delta^{s/(s+1)}.
$$
将两个上界分别平方、相加再开方，即得所求估计。选法和上界都没有用到 $x$ 或 $\eta$ 的具体坐标，所以同一个截断点适用于题中全部允许的信号和噪声。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 题解。** 令 $t=(M/\delta)^{1/(s+1)}$，取 $n=\lceil t\rceil$。考虑两个信号
$$
x_+=Mn^{-s}e_n,\qquad x_-=-Mn^{-s}e_n.
$$
两者的加权平方和都恰好等于 $M^2$。分别取 $\eta_+=-Ax_+$ 和 $\eta_-=-Ax_-$。由 $a_n=1/n$ 和 $n\ge t$，
$$
\|\eta_\pm\|_2=Mn^{-(s+1)}\le Mt^{-(s+1)}=\delta.
$$
所以两组信号与噪声都符合题设，并且给出同一个读数 $Ax_\pm+\eta_\pm=0$。

规则 $T_\delta$ 对这个读数只能给出同一个结果。三角不等式给出
$$
2Mn^{-s}=\|x_+-x_-\|_2
\le \|T_\delta(0)-x_+\|_2+\|T_\delta(0)-x_-\|_2.
$$
因此至少有一个信号的重建误差不小于 $Mn^{-s}$。又因 $t\ge1$，有 $n\le t+1\le2t$，故
$$
Mn^{-s}\ge M(2t)^{-s}
=2^{-s}M^{1/(s+1)}\delta^{s/(s+1)}.
$$
这与练习 1.4 上界中的 $\delta$ 次幂相同。限制来自读数本身：它不能区分这两个信号，而不是某一种截断算法没有利用好读数。

</div>
