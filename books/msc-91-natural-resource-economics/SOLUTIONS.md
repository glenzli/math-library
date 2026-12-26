# 习题解答

## 第一章　有限库存的跨期分配

<div data-mb-solution="solution-resource-finite-four-units" data-mb-for="resource-finite-four-units">

**练习 1.1 解答。** 试取用完库存且两期都在内部。解 $4-q_0=(4-q_1)/2$ 和 $q_0+q_1=4$，得到 $q_0=8/3$、$q_1=4/3$。两值都在 $(0,5)$ 内，且两期的折现边际共同为 $\lambda=4/3>0$。因而满足式 (1.1)，是唯一最优解。最后库存为 $4-8/3-4/3=0$。

</div>

<div data-mb-solution="solution-resource-finite-first-cap" data-mb-for="resource-finite-first-cap">

**练习 1.2 解答。** 取 $q_0=1$、$q_1=2$，用完总库存。第二期在内部，有 $D_1(2)=1$，取 $\lambda=1$。第一期触及容量，其边际为 $D_0(1)=3\ge\lambda$，恰满足式 (1.1) 的容量条件。因此该分配唯一最优，只有第一期的容量起作用。

</div>

<div data-mb-solution="solution-resource-finite-slack-stock" data-mb-for="resource-finite-slack-stock">

**练习 1.3 解答。** 每期收益独自在 $q_t=4$ 达到唯一最大值，总量为 $8<9$，故两期的独立最大值可同时达到。最优收益为 $B(4)+B(4)/2=8+4=12$。库存松弛迫使 $\lambda=0$，也符合两期的零边际。库存增到 $10$ 只扩大了已经包含独立最大点的可行域，最优收益保持 $12$。

</div>

<div data-mb-solution="solution-resource-finite-shadow-kink" data-mb-for="resource-finite-shadow-kink">

**练习 1.4 解答。** $B_0'(x)=3-x>0$，所以给定 $U$ 时唯一最优量为 $m=\min(U,1)$，$V(U)=3m-m^2/2$。在 $S=1$，库存刚好用完，同时容量约束取等。式 (1.1) 要求 $\lambda\ge0$、$D_0(1)=2\ge\lambda$，两者足够，故所有影子价格构成 $[0,2]$。左侧差商趋于 $B_0'(1)=2$，右侧差商为零。这个区间给出了折点处所有的支撑斜率。

</div>

<div data-mb-solution="solution-resource-finite-nonconcave-counterexample" data-mb-for="resource-finite-nonconcave-counterexample">

**练习 1.5 解答。** 在 $q=(1,1)$，两个坐标都在内部，且 $D_0(1)=D_1(1)=2$，可取 $\lambda=2$，总量也等于库存，故式 (1.1) 成立。它只得到收益 $2$。对任一可行向量，$q_0^2+q_1^2\le(q_0+q_1)^2\le 4$，并且 $(2,0)$ 和 $(0,2)$ 都达到 $4$。$x^2$ 违背严格凹性，切线不能给出定理证明所需的上界。

</div>

## 第二章　稀缺租和退出时间

<div data-mb-solution="solution-resource-hotelling-solve-exit" data-mb-for="resource-hotelling-solve-exit">

**练习 2.1 解答。** 代入 $T=1$，式 (2.1) 的右边为 $2(1-(1-1/2)/\log2)=2-1/\log2$，与库存一致。由于 $T$ 唯一，$\lambda=a e^{-\delta T}=1$，$q^*(0)=a-\lambda=1$。时刻 $1/2$ 的当期租为 $e^{(\log2)/2}\lambda=\sqrt2$。式 (2.2) 给出 $V(S)=4(1-1/2)^2/(2\log2)=1/(2\log2)$。

</div>

<div data-mb-solution="solution-resource-hotelling-value-curvature" data-mb-for="resource-hotelling-value-curvature">

**练习 2.2 解答。** 式 (2.1) 对 $T$ 的导数为 $(a/b)(1-e^{-\delta T})>0$，故

$$
\frac{dT}{dS}=\frac{b}{a(1-e^{-\delta T})}>0,\qquad
V''(S)=-\frac{b\delta e^{-\delta T}}{1-e^{-\delta T}}<0.
$$

第二式由 $V'(S)=a e^{-\delta T(S)}$ 和链式法则得到。于是更多的初始库存推迟退出，同时使额外一单位库存的折现价值降低。

</div>

<div data-mb-solution="solution-resource-hotelling-no-discount-fixed-horizon" data-mb-for="resource-hotelling-no-discount-fixed-horizon">

**练习 2.3 解答。** 设 $\bar q=S/L$，有 $0<\bar q<a/b$。对任何可行 $q$，二次收益恒等式给出

$$
J(q)-J(\bar q)
=(a-b\bar q)\Big(\int_0^L q(t)\,dt-S\Big)
-\frac b2\int_0^L(q(t)-\bar q)^2\,dt\le0.
$$

这里 $a-b\bar q>0$，而可行总量不超过 $S$。如欲取等，平方积分须为零，所以最优率几乎处处与 $\bar q$ 相等。最优值是 $L B(\bar q)=aS-bS^2/(2L)$。

</div>

<div data-mb-solution="solution-resource-hotelling-positive-terminal-rate" data-mb-for="resource-hotelling-positive-terminal-rate">

**练习 2.4 解答。** 候选率在允许的时间段中有 $1/2\le q(t)\le3/4$。其总量为 $\int_0^L(1-e^t/4)\,dt=L-(e^L-1)/4=L-1/4=S$。它的折现边际 $e^{-t}(1-q(t))$ 恒为 $1/4$。对任一可行率，在 $[0,L)$ 内用定理 2.1 的二次差值恒等式，收益差至多为 $(1/4)(\int_0^L q_{\rm alt}(t)\,dt-S)\le0$，且不同的率有严格负的平方项。故候选唯一最优。截止日左极限是 $1-e^L/4=1/2$。若让退出日期自由，式 (2.1) 在 $T=L$ 给出的库存只为 $L-1/2<S$。由该式右端严格递增，自由退出的日期大于 $L$。

</div>

<div data-mb-solution="solution-resource-hotelling-replenishment-restart" data-mb-for="resource-hotelling-replenishment-restart">

**练习 2.5 解答。** 候选 $q^*=(1,0,1)$ 可行，且两个库存约束均取等。三个折现边际依次为 $3,2,3/4$。对任一可行 $z$，凹切线估计及 $z_1\ge0$ 给出

$$
\begin{aligned}
F(z)-F(q^*)&\le 3(z_0-1)+2z_1+\tfrac34(z_2-1)\\
&\le \tfrac94(z_0+z_1-1)+\tfrac34(z_0+z_1+z_2-2)\le0.
\end{aligned}
$$

目标严格凹，故解唯一。补给前只能使用一单位，第 $0$ 期用完它后第 $1$ 期没有存量。第 $2$ 期额外供给的一单位只能到达后再使用，故出现零开采之后的恢复。若没有补给，约束为三期总量至多一，$(1,0,0)$ 以 $\lambda=3$ 满足式 (1.1)，不存在后段的开采。

</div>

## 第三章　可更新库存的采收

<div data-mb-solution="solution-resource-renewable-two-roots" data-mb-for="resource-renewable-two-roots">

**练习 3.1 解答。** 有 $h_{\max}=rK/4=5$。在定理 3.1 的根式中，$\sqrt{1-4h/(rK)}=\sqrt{1-16/25}=3/5$，故 $x_-=2$、$x_+=8$。从 $1$ 出发在有限时间耗尽，从 $2$ 出发保持在下平衡，从 $3$ 出发向上趋于 $8$，从 $9$ 出发向下趋于 $8$。

</div>

<div data-mb-solution="solution-resource-renewable-exhaustion-time" data-mb-for="resource-renewable-exhaustion-time">

**练习 3.2 解答。** 在 $[0,1]$ 上 $G$ 递增，故 $x'\le G(1)-3/2=-5/8$，耗尽时间至多为 $1/(5/8)=8/5$。又有 $x'=-(x-2)(x-6)/8$，在轨迹从 $1$ 到零的区间中严格为负。分离变量后，

$$
\tau=\int_0^1\frac{8}{(2-x)(6-x)}\,dx
=\left[2\log\!\frac{6-x}{2-x}\right]_{0}^{1}
=2\log(5/3).
$$

</div>

<div data-mb-solution="solution-resource-renewable-critical-two-sides" data-mb-for="resource-renewable-critical-two-sides">

**练习 3.3 解答。** 式 (3.2) 给 $y'=-y^2/8$。对本题的非零初值，取 $y(t)=y(0)/(1+y(0)t/8)$，直接求导可验证，使用到耗尽前为止。从 $x_0=6$ 出发，$y(t)=2/(1+t/4)$，故 $x(t)$ 从上方趋于 $4$。从 $x_0=3$ 出发，$y(t)=-1/(1-t/8)$，在到达任何奇点之前，先于 $t=6$ 到达 $-4$，即库存为零。此后执行停止约定。

</div>

<div data-mb-solution="solution-resource-renewable-supercritical-bound" data-mb-for="resource-renewable-supercritical-bound">

**练习 3.4 解答。** 此时 $h_{\max}=2$，导数至多为 $-1/2$，从 $4$ 到零至多用 $8$ 个时间单位。更确切地，停止前 $x'=-1/2-(x-4)^2/8$。由于轨迹严格递减，正时间上的平方项严格为正。对耗尽时刻 $\tau>0$ 积分给出

$$
0=4-\tfrac12\tau-\int_0^\tau (x(t)-4)^2/8\,dt<4-\tfrac12\tau.
$$

所以 $\tau<8$。

</div>

<div data-mb-solution="solution-resource-renewable-same-yield-rules" data-mb-for="resource-renewable-same-yield-rules">

**练习 3.5 解答。** 比例规则的正平衡产量为 $10k(1-k/2)$，等于 $16/5$ 时，$25k^2-50k+16=0$。两根为 $2/5$ 和 $8/5$，都小于 $r=2$。对应的库存为 $10(1-k/2)$，依次是 $8$ 与 $2$。从 $x_0=1$ 启动时，按这两种比例规则，库存都上升并分别趋于各自的正平衡。恒量规则的下阈值 $x_-=2$，同一个初值低于它，会有限时间耗尽。

</div>
