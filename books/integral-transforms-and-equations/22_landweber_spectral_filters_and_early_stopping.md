# 第二十二章　同一个迭代，为什么前几步在降噪，后几步却可能在追噪声

累计积分把快速变化压得很轻，直接反算就要把这些小读数重新放大。第七章用截断或惩罚，不允许细节一下子跑回来。另一种办法是不改变前向算子，只从零开始逐步修正；大奇异值方向先恢复，小奇异值方向还在等。什么时候停止于是成为正则化参数，而不是一次计算是否已经收敛的技术细节。

## 22.1 只调用前向算子与伴随，得到一个有界的谱滤波器

设 $A:X\to Y$ 是非零有界 Hilbert 空间算子，$y=Ax^\dagger$，其中 $x^\dagger\perp\ker A$（选最小范数解）。实测 $y^\delta$ 满足 $\|y^\delta-y\|\le\delta$。写 $B=A^*A$，选择
$$
 0<\omega\le\|A\|^{-2},\qquad Q=I-\omega B .
$$
谱落在 $[0,1]$，所以 $Q$ 是非负自伴收缩。Landweber 迭代为
$$
 x_0^\delta=0,\qquad
 x_{k+1}^\delta=x_k^\delta+\omega A^*(y^\delta-Ax_k^\delta).
 \tag{22.1}
$$
它是残差平方 $\frac12\|Ax-y^\delta\|^2$ 的显式梯度步。若用精确数据，则省去上标 $\delta$。经典积分方程起源见 [Landweber 的原文](https://doi.org/10.2307/2372313)。

**命题 22.1（滤波公式与精确数据的极限）。** 对 $k\ge1$，
$$
 x_k^\delta=g_k(B)A^*y^\delta,\qquad
 g_k(t)=\frac{1-(1-\omega t)^k}{t}\quad(t>0),\qquad g_k(0)=k\omega .
 \tag{22.2}
$$
并且 $x_k-x^\dagger=-Q^k x^\dagger\to0$。

**证明。** 把 (22.1) 展开得 $x_k^\delta=\omega\sum_{j=0}^{k-1}Q^j A^*y^\delta$，标量几何和就是 $g_k$，在零有给定的连续延拓。精确数据时迭代误差乘 $Q$，从 $-x^\dagger$ 开始。由谱定理，$Q^k$ 的强极限是 $B$ 在零点的谱投影，即到 $\ker A$ 的正交投影：在 $t>0$ 的谱点 $(1-\omega t)^k$ 趋零且绝对值至多一，在零点恒为一。最小范数解在零谱空间没有分量，故结论成立。$\square$

[第六章](06_first_kind_ranges_and_volterra_singular_system.md)的紧算子情形中，正奇异值 $\sigma_j$ 对应 $t=\sigma_j^2$。精确解的这一系数被乘上 $1-(1-\omega\sigma_j^2)^k$；相对于带噪数据的系数，增益是 $\sigma_j g_k(\sigma_j^2)$。前者最终趋于一，后者最终趋于 $1/\sigma_j$。因此不停止，就会逐步重现直接反演最难控制的放大。

## 22.2 两种误差以不同的速度变化

**定理 22.2（噪声与源条件偏差）。** 若 $x^\dagger=B^\nu w$、$\nu>0$、$\|w\|\le M$，则对 $k\ge1$，
$$
 \|x_k^\delta-x^\dagger\|
 \le M\left(\frac{\nu}{e\omega k}\right)^\nu
      +\delta\sqrt{\omega k}.
 \tag{22.3}
$$

**证明。** 精确数据偏差由 $Q^kB^\nu$ 控制。在 $0\le\omega t\le1$ 上，$(1-\omega t)^k\le e^{-\omega kt}$；在 $t\ge0$ 上最大化 $t^\nu e^{-\omega kt}$，最大值为 $(\nu/(e\omega k))^\nu$。所以偏差随迭代减少。

对数据误差，算子 $T=g_k(B)A^*$ 的范数平方是 $\|TT^*\|=\|g_k(B)^2 B\|$。而 $1-(1-\omega t)^k\le\min(k\omega t,1)$，故
$$
 \sqrt t\,g_k(t)\le\min(k\omega\sqrt t,t^{-1/2})
       \le\sqrt{\omega k}\qquad(t>0).
$$
零点的乘积是零，不影响上界。因此数据扰动的误差至多 $\delta\sqrt{\omega k}$。两项相加得到 (22.3)。$\square$

取 $\omega k$ 与 $(M/\delta)^{2/(2\nu+1)}$ 同阶，就把两项都压到常数倍的 $M^{1/(2\nu+1)}\delta^{2\nu/(2\nu+1)}$（当 $\delta$ 足够小，取整不改变阶）。这份估计适用于每个固定 $\nu>0$；并非只有达到某一固定光滑度以后，滤波器就不再利用更强源条件。它也不等于数值上一定划算：步长 $\omega$ 若很小或信号细节非常弱，等到相应尺度可能要很多次前向和伴随应用。

先验平衡要知道 $\nu$ 和 $M$，实际往往只知道噪声大约有多大。[下一章](23_morozov_discrepancy_and_landweber_source_rates.md)改用观测残差决定停步，并区分数据已经解释到噪声尺度与真解误差确实减少这两件事。

## 习题

<div data-mb-exercise="ch22-ex01">

**22.1　一个奇异方向到底恢复了多少。** 若 $Av=\sigma u$、$A^*u=\sigma v$、$\|u\|=\|v\|=1$，观察为 $y^\delta=(\sigma c+\eta)u$。写出第 $k$ 步的精确系数，分清真信号和误差的增益。

</div>

<div data-mb-exercise="ch22-ex02">

**22.2　只要停得够早，就不必假设任何幂次源条件。** 在只知 $x^\dagger\perp\ker A$ 的情形，证明若 $k(\delta)\to\infty$ 且 $\delta\sqrt{\omega k(\delta)}\to0$，则 $x_{k(\delta)}^\delta\to x^\dagger$。

</div>

<div data-mb-exercise="ch22-ex03">

**22.3　核上的数据和核上的解别混了。** 证明若向数据加了 $h\in\ker A^*$，迭代轨迹完全不变；若从非零初值 $x_0$ 开始，$\ker A$ 的分量如何变化？

</div>

<div data-mb-exercise="ch22-ex04">

**22.4　平方根噪声放大阶真的可能出现。** 取 $\ell^2$ 上的对角算子 $Av_j=j^{-1/2}v_j$，$\omega=1$，真解零、误差数据 $\delta v_k$。证明第 $k$ 步输出的范数至少为 $(1-e^{-1})\delta\sqrt{k}$。

</div>

<div data-mb-exercise="ch22-ex05">

**22.5　累计积分能逐步放回多少快速变化。** 对第六章的 Volterra 累计积分，$\sigma_j=1/(\pi(j-\tfrac12))$。设一个方向的恢复倍率 $1-(1-\omega\sigma_j^2)^k$ 至少为 $1/2$。给出 $j$ 的一个充分阈值和一个必要阈值，说明被恢复到这个程度的方向数按什么阶增长。

</div>
