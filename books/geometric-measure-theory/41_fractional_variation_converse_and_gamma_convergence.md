# 第四十一章　只有分数阶差分的界，能否反推出总变差并保住极小化下界

上一章是从已知的有限周长或总变差出发，求出一族非局部能量的极限。对变化中的图形，更常遇到的是相反情形：只知道这些差分能量没有爆掉，却不知道极限图形有没有有限周长。要得到下界，不能沿着一串同时变窄的尺度直接交换极限。把卷积半径先固定，是这一步真正有用的顺序；等非局部尺度已经处理完，再缩掉卷积。

## 41.1 先固定平滑化，就能反推 $BV$

记 $G_s(u)=(1-s)[u]_{s,1}$，允许取值 $+\infty$。取非负光滑紧支撑卷积核 $\rho_\delta$，其积分为一。卷积与平移可交换，且 $\|\Delta_{h}(u*\rho_\delta)\|_1\le\|\Delta_hu\|_1$，所以
$$
G_s(u*\rho_\delta)\le G_s(u).
\tag{41.1}
$$
这里仅要求 $u\in L^1$。固定 $\delta>0$，$u*\rho_\delta\in W^{1,1}$；由[上一章的端点公式](40_bv_translation_and_fractional_perimeter_limit.md)，
$$
\kappa_d\,|D(u*\rho_\delta)|(\mathbb R^d)
\le \liminf_{s\uparrow1} G_s(u).
$$
若右边有限，则所有这些光滑近似有同一个变差上界。因 $u*\rho_\delta\to u$ 于 $L^1$，总变差的下半连续性给 $u\in BV$ 以及同一不等式。反方向，上一章已经给 $BV$ 函数的精确极限。因此对固定 $L^1$ 函数，归一化差分能量的有限下极限，恰好判定了它是否为 $BV$。

## 41.2 函数也在变动时的下界

这次设 $s_j\uparrow1$，$u_j\to u$ 于 $L^1(\mathbb R^d)$。固定 $\delta>0$，写 $v_j=u_j*\rho_\delta$、$v=u*\rho_\delta$。它们在更强的范数里收敛，因为
$$
\|v_j-v\|_1\le\|u_j-u\|_1,\qquad
\|\nabla(v_j-v)\|_1\le\|\nabla\rho_\delta\|_1\,\|u_j-u\|_1.
\tag{41.2}
$$
另一方面，把上一章的差商上界积分而不取极限，可得对任意 $w\in BV$、
$$
G_s(w)\le \kappa_d |Dw|(\mathbb R^d)+
2|S^{d-1}|\frac{1-s}{s}\|w\|_1.
\tag{41.3}
$$
小平移区间产生首项，大平移区间产生第二项。用 (41.2)–(41.3) 于 $v_j-v$，可得 $G_{s_j}(v_j-v)\to0$；半范数满足三角不等式，所以 $G_{s_j}(v_j)$ 与 $G_{s_j}(v)$ 的差趋零。由 (41.1) 和固定 $v$ 的端点极限，
$$
\liminf_{j\to\infty} G_{s_j}(u_j)\ \ge\
\kappa_d\,|Dv|(\mathbb R^d).
$$
最后令 $\delta\downarrow0$，由变差下半连续性，
$$
\liminf_{j\to\infty}G_{s_j}(u_j)\ \ge\
\kappa_d\,|Du|(\mathbb R^d).
\tag{41.4}
$$
若 $u$ 不是 $BV$，右侧按惯例为无穷；若左侧有限，前面的固定平滑化估计已经排除了这种情形。

## 41.3 恢复序列和缺少紧性的情形

当 $u\in BV$ 时，取常值序列 $u_j=u$，由上一章有 $G_{s_j}(u)\to\kappa_d|Du|$，给出与 (41.4) 匹配的恢复序列。和下界合在一起，这意味着 $G_s$ 在强 $L^1$ 拓扑下 $\Gamma$ 收敛于总变差乘 $\kappa_d$（在 $BV$ 之外取 $+\infty$）。对集合的指示函数则用半因子，极限为 $\omega_{d-1}P(E)$，并具有相同的下界、恢复序列结构。

这里强 $L^1$ 收敛是下界的假设，不是从统一能量界自动得到的结论。在整个实线，固定长度的区间可以不断向无穷远平移：非局部周长保持原值，指示函数却没有强 $L^1$ 收敛子列。若问题还要求寻找极小化序列的极限，就必须另行获得适合其环境的紧性条件。

## 习题

<div data-mb-exercise="ch41-ex01">

**练习 41.1。** 由 (40.1) 和极坐标表达式逐项推出 (41.3)。指出对 $1/2\le s<1$ 时第二项为何一致有界。

</div>

<div data-mb-exercise="ch41-ex02">

**练习 41.2。** 设 $u_j\to u$ 于 $L^1$。固定卷积核后，不预设原函数具有有限总变差，证明 $G_{s_j}((u_j-u)*\rho_\delta)\to0$。

</div>

<div data-mb-exercise="ch41-ex03">

**练习 41.3。** 若 $\mathbf1_{E_j}\to\mathbf1_E$ 于 $L^1$，写出分数周长的 $\Gamma$ 下界和有限周长时的恢复序列；哪一步必须去掉因子二？

</div>

<div data-mb-exercise="ch41-ex04">

**练习 41.4。** 令 $E_j=(j,j+1)\subset\mathbb R$、$s_j\uparrow1$。计算其归一化分数周长极限，并证明指示函数没有强 $L^1$ 收敛子列。

</div>

<div data-mb-exercise="ch41-ex05">

**练习 41.5。** 令 $E=\bigcup_{k\ge1}(2^{-k},(5/4)2^{-k})$。证明它具有有限测度但不具有有限周长，并用 §41.1 判定 $G_s(\mathbf1_E)$ 在 $s\uparrow1$ 时的极限。

</div>

[查看本章题解](SOLUTIONS.md#第四十一章)
