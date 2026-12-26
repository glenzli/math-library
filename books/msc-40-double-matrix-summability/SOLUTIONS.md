# 习题解答

## 第一章　共同尾部和边条质量

<div data-mb-solution="dm-01-rectangle-weights-answer" data-mb-for="dm-01-rectangle-weights">

**1.1** 每个所用格子的权重为 $1/((m+1)(n+1))$，一共 $(m+1)(n+1)$ 个，行和及绝对值和都是一。固定 $i_0$ 行若 $m<i_0$ 则质量为零，否则有 $n+1$ 项，质量为 $1/(m+1)$；固定 $j_0$ 列同理为零或 $1/(n+1)$。第一个量随 $m$ 变大趋零，第二个随 $n$ 变大趋零，故都在共同尾部趋零。三个条件均满足，得到 $c_P^b$ 上的正则性。

</div>

<div data-mb-solution="dm-01-one-strip-not-enough-answer" data-mb-for="dm-01-one-strip-not-enough">

**1.2** 每个输出行仅在 $(m,0)$ 处取一。只有当 $m=i_0$ 且 $j_0=0$ 才读到固定格子 $(i_0,j_0)$，它最终不再被读到；类似地，固定行 $i_0$ 的质量为 $\mathbf1_{\{m=i_0\}}$，最终为零。然而固定的第零输入列始终有全部质量一，列条件失败。取 $x_{i,0}=1$、其他位置为零，输入趋零而所有输出都是一。

</div>

<div data-mb-solution="dm-01-signed-stencil-answer" data-mb-for="dm-01-signed-stencil">

**1.3** 两个系数对应不同格子，和恒为一；固定行或列在共同尾部完全不含这两个格子。输出行范数为 $|1+\lambda_{mn}|+|\lambda_{mn}|$。当 $\lambda_{mn}$ 在共同尾部一致有界时，这一范数至多 $1+2|\lambda_{mn}|$，故定理 1.2 的所有条件成立。反过来，范数不小于 $|\lambda_{mn}|$，正则性给出行范数的尾部一致界，所以 $\lambda_{mn}$ 也有尾部一致界。

</div>

<div data-mb-solution="dm-01-positive-corner-mass-answer" data-mb-for="dm-01-positive-corner-mass">

**1.4** 非负性和归一使行和、行范数恒为一。若每条固定输入行列的质量趋零，则 $\min(i,j)<K$ 区域的质量至多是 $K$ 条输入行与 $K$ 条输入列的质量之和，趋零。反过来，每个固定 $i_0$ 行包含在 $\min(i,j)<i_0+1$ 内，所以该行的非负质量趋零；固定列同理。定理 1.2 给出等价性。对题设两点权重，当 $m,n\ge K$、$K\ge1$ 时，$x_{mn}$ 的格子不在边条区域，$(0,0)$ 在其中，区域质量恰为 $1-p_{mn}$。故正则当且仅当 $p_{mn}\to1$。

</div>

<div data-mb-solution="dm-01-translate-zero-sum-answer" data-mb-for="dm-01-translate-zero-sum">

**1.5** 当 $m\ge1$，第零输入行的质量恰为 $\sum_{h=0}^d|c_h|$，因为 $x_{mn}$ 不在该行、$n+h$ 互不相同。若正则，则该量必须为零，因此所有系数为零；反之是恒等变换，当然正则。若有非零系数，取 $n_s=s(d+1)$、$m_s=s$（$s\ge1$）。在第零行互不相交的区段 $n_s,\ldots,n_s+d$ 内令 $x_{0,n_s+h}=\operatorname{sgn}(c_h)$，其余格子取零。这个有界输入趋于零，而每个 $(Ax)_{m_s n_s}=\sum_h |c_h|>0$。由 $m_s,n_s\to\infty$ 可知正则性失败。

</div>

## 第二章　有限前缀和乘积

<div data-mb-solution="dm-02-half-trimmed-answer" data-mb-for="dm-02-half-trimmed">

**2.1** 这是非负且行和一的矩阵。固定输入行最终落在 $\lfloor m/2\rfloor$ 之前，质量为零；固定输入列只要仍在平均内，质量为 $1/(n+1)$，故趋零。有界输入的正则性由定理 1.2 得到。但第零列依然读取任意大的 $i$，不满足定理 2.1 的前缀条件。对给定输入，一次输出保留下来的第零列各值是从 $\lfloor m/2\rfloor$ 到 $m$ 的整数，故输出为
$$
\frac{\lfloor m/2\rfloor+m}{2(n+1)}.
$$
沿 $n=m$ 趋于 $3/4$，沿 $n=2m$ 趋于 $3/8$。输入的共同尾部恒零，所以正则性失败。

</div>

<div data-mb-solution="dm-02-small-coeff-large-answer" data-mb-for="dm-02-small-coeff-large">

**2.2** 对任意有界 $x$，附加项绝对值不超过 $2^{-m-n}\|x\|_\infty$，所以右下角极限与输入相同。取 $x_{0,j}=2^j$、$x_{i,j}=0$（$i>0$），则输入在共同尾部恒零，而对 $m\ge1$，输出恰是 $2^{-m-n}2^{m+n}=1$。这一行上越来越远的读值没有被精确截断，因而可以借增长的数值抵消趋零的权重。

</div>

<div data-mb-solution="dm-02-finite-exception-answer" data-mb-for="dm-02-finite-exception">

**2.3** 若 $\lambda_{mn}\to0$，对每个已固定的输入数表，$x_{2,3}$ 只是一个有限实数。因此附加项趋零，输出保持共同极限，无论原输入有没有全局界。必要性用只在 $(2,3)$ 处取一的数表；当 $m,n\ge4$ 时，首项 $x_{mn}$ 为零，输出就是 $\lambda_{mn}$，故必须趋零。定理 2.1 只要求靠近某条边缘时，可能被读取的坐标最后缩到一个有限集合；这额外的一格已经属于有限集合，因此只要它的权重趋零即可。

</div>

<div data-mb-solution="dm-02-product-two-atoms-answer" data-mb-for="dm-02-product-two-atoms">

**2.4** 一维变换 $(Uz)_m=(1-\alpha_m)z_m+\alpha_m z_0$ 正则当且仅当 $\alpha_m\to0$：必要性由测试 $e_0$（忽略初始一项）得到，充分性由收敛输入减去其原极限后逐项估计得到。$V$ 同理。所以在 $c_P^b$ 上正则恰当 $\alpha_m\to0$ 且 $\beta_n\to0$。若要在整个 $c_P$ 上正则，命题 2.2 还要求两单轴每个固定坐标的系数最终恰为零。所有正号坐标的系数除本号那行外已经是零，唯一需要再检验的是零号坐标，其在 $m>0$ 或 $n>0$ 时的系数即 $\alpha_m$ 或 $\beta_n$。因此充要条件是 $\alpha_m$、$\beta_n$ 各自最终恒为零。

</div>

<div data-mb-solution="dm-02-diagonal-not-enough-answer" data-mb-for="dm-02-diagonal-not-enough">

**2.5** 当 $m=n$ 时读出 $x_{m,n}$，当 $m\ne n$ 时读出 $x_{0,n}$。每个输出行只有一个系数一，故非负且归一。沿对角线，任何 Pringsheim 收敛输入的对角列都趋于原极限。取反例 $x_{0,j}=1$、其余行全零，则输入在共同尾部恒零。沿 $(m,n)=(r,r)$、$r\ge1$，输出为零；沿 $(m,n)=(r+1,r)$，输出为一。两条路径的两个指标都各自趋无穷，但输出极限不同。

</div>
