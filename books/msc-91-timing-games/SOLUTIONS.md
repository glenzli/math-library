# 习题解答

## 第一章　支付规则与纯均衡

<div data-mb-solution="solution-timing-pure-payoff" data-mb-for="timing-pure-payoff">

**练习 1.1 解答。** 对 $(1,2)$，实际等待一单位，两方各付二，第二方独得六，因此收益是 $(-2,4)$。对 $(2,2)$，各付四且各得三，收益是 $(-1,-1)$。对 $(4,5)$，实际等待四单位，两方各付八，收益为 $(-8,-2)$。若对方时刻为二，所有 $t>2$ 的收益均为 $6-2\cdot2=2$，与对方同时退出只有 $-1$，提前退出最多得零，故全部最佳应对是 $(2,\infty)$。

</div>

<div data-mb-solution="solution-timing-threshold-responses" data-mb-for="timing-threshold-responses">

**练习 1.2 解答。** 分界为 $\theta=5/2$。由式 (1.2)，对零的最佳应对是 $(0,\infty)$。对 $5/2$ 的最佳应对是 $\{0\}\cup(5/2,\infty)$，因为获奖所得五正好抵销五的成本。对三的最佳应对只有零，获奖仍须付六，净收益为负。

</div>

<div data-mb-solution="solution-timing-nash-pure-cases" data-mb-for="timing-nash-pure-cases">

**练习 1.3 解答。** 分界是四，故只有 $(0,4)$ 对应一方立即退出、另一方的时刻不低于分界。对 $(0,3)$，第一方若改为四，收益由零升到 $4-3=1$。对 $(2,5)$，第一方若改为零，收益由 $-2$ 升到零。对 $(4,4)$，任一方改为五，都能从平分改成独得，成本仍是四，收益由 $-2$ 升到零。

</div>

<div data-mb-solution="solution-timing-commitment-versus-realized" data-mb-for="timing-commitment-versus-realized">

**练习 1.4 解答。** 分界 $8/2=4$，而六大于四，故预计对方等六时第一方立即退出最优。面对立即退出，选择任一正时刻都能无成本获得奖品，故六是第二方的最佳应对之一。实际时长为零，收益分别为零与八。第一方改选六会分得四且支付十二，收益为 $-8$。改选七时得到八且仍支付十二，收益为 $-4$。

</div>

<div data-mb-solution="solution-timing-unit-rescaling" data-mb-for="timing-unit-rescaling">

**练习 1.5 解答。** 因为 $c\theta=V$，除以 $V$ 后的三段收益分别是 $-x$（$x<y$）、$1/2-y$（$x=y$）和 $1-y$（$x>y$）。无量纲的纯均衡中，后一方时刻最低为一，所以用原单位时最低为 $\theta=V/c$。若成本率减半而奖品不变，此最低时刻加倍。

</div>

## 第二章　连续混合均衡

<div data-mb-solution="solution-timing-continuous-exponential-deviations" data-mb-for="timing-continuous-exponential-deviations">

**练习 2.1 解答。** 对指数生存函数 $G(t)=e^{-\mu t}$，式 (2.2) 给出

$$
U_F(t)=\left(V-\frac{c}{\mu}\right)(1-e^{-\mu t}).
$$

当 $\mu=1/4$，系数为 $6-12=-6$，所以零是唯一的最佳纯应对。当 $\mu=1$，系数为三，收益随有限时刻严格增加并趋于三。上确界为三，但任何有限时刻都达不到，因此没有最佳纯应对。随机化只能平均这些严格低于三的收益，也不会达到该上确界。

</div>

<div data-mb-solution="solution-timing-continuous-minimum" data-mb-for="timing-continuous-minimum">

**练习 2.2 解答。** 均衡风险率为 $c/V=1/4$，故一方的计划时刻均值为四。实际持续时间是两份独立指数时刻的最小值，生存函数为 $e^{-t/2}$，均值为二，超过二的概率为 $e^{-1}$。每方都为实际持续时间付费，故每方期望成本为 $2\cdot2=4$。

</div>

<div data-mb-solution="solution-timing-continuous-finite-support" data-mb-for="timing-continuous-finite-support">

**练习 2.3 解答。** 在 $[0,L]$ 上有 $G(t)=1-t/L$。代入式 (2.2)，

$$
U_F(t)=\frac VL t-c\left(t-\frac{t^2}{2L}\right).
$$

二次项系数 $c/(2L)$ 严格为正。对每个 $t\in(0,L)$，$U_F(t)$ 严格低于两端收益的线性插值。均匀平均后，其收益严格低于 $(U_F(0)+U_F(L))/2$，当然也低于较高的端点收益。因此至少一个端点是严格获益的纯偏离。

</div>

<div data-mb-solution="solution-timing-continuous-power-cost" data-mb-for="timing-continuous-power-cost">

**练习 2.4 解答。** 变换 $z=t^2$ 在半轴上是递增双射，保留退出的先后和平局，且共同成本变为 $c\min(z,w)$，其中 $w$ 是对方的变换时刻。二阶矩条件正好成为 $\mathbb E Z<\infty$，无原子与全支持也都保留。由定理 2.1，$Z$ 采用参数为 $c/V$ 的指数分布。故回到原时刻，

$$
\Pr(T>t)=\Pr(Z>t^2)=e^{-(c/V)t^2},\qquad h(t)=2ct/V.
$$

该分布的 $\mathbb E T^2=\mathbb E Z=V/c$，计划等待成本的期望为 $V$，实际成本期望也有限。

</div>

<div data-mb-solution="solution-timing-continuous-atom-jump" data-mb-for="timing-continuous-atom-jump">

**练习 2.5 解答。** 记 $a=\Pr(S<s)$，$C=c\,\mathbb E\min(s,S)$。期望成本对自己的时刻连续，因为 $\min(t,S)$ 关于 $t$ 的变化量不超过时刻的变化量。对奖品项，左极限只计 $S<s$，右极限把 $S=s$ 的原子也计入。趋近 $s$ 而异于 $s$ 的平局质量趋于零，因为它不超过相应的收缩单侧区间的概率。故

$$
U_F(s^-)=Va-C,\quad U_F(s)=V(a+m/2)-C,\quad
U_F(s^+)=V(a+m)-C.
$$

右极限比在 $s$ 的收益高 $Vm/2>0$，因此选一个足够靠近 $s$ 的较晚时刻便能严格改进。

</div>

## 第三章　离散几何均衡

<div data-mb-solution="solution-timing-lattice-payoff-difference" data-mb-for="timing-lattice-payoff-difference">

**练习 3.1 解答。** 当 $q=1/2$，对方在零、一、二退出的概率依次为 $1/2,1/4,1/8$，而 $R_1=1/2,\ R_2=1/4$。选零的奖品期望为 $4(1/2)/2=1$，没有成本。选一的奖品期望为 $4(1/2+1/8)=5/2$，成本为 $3/2$，收益为一。选二的奖品期望为 $4(3/4+1/16)=13/4$，成本为 $3(1/2+1/4)=9/4$，收益也为一。

</div>

<div data-mb-solution="solution-timing-lattice-tie-duration" data-mb-for="timing-lattice-tie-duration">

**练习 3.2 解答。** $d=c\Delta=4$，所以 $x=4/3$、$q=5/3-4/3=1/3$。平局概率是 $(1-q)/(1+q)=1/2$。实际持续时间均值由尾和给出

$$
\mathbb E[\Delta\min(K_1,K_2)]
=2\sum_{\ell=1}^{\infty}q^{2\ell}
=2\,\frac{1/9}{1-1/9}=\frac14 .
$$

每方获奖的期望值为 $V/2=3/2$，因为非平局的两种先后等概率，平局各得一半。等待成本均值为 $2\cdot1/4=1/2$，期望收益为一，等于定理 3.1 的 $3(1-1/3)/2$。

</div>

<div data-mb-solution="solution-timing-lattice-rounding-fails" data-mb-for="timing-lattice-rounding-fails">

**练习 3.3 解答。** 对候选 $r=1/4$，有 $\pi_0+\pi_1=1-r^2=15/16$，$R_1=r=1/4$。式 (3.1) 给

$$
U(1)-U(0)=2(15/16)-3(1/4)=9/8>0.
$$

这份几何分布给退出零赋有正概率 $3/4$。若把原本放在零的概率移到一、其余概率保持，面对同一对手分布时的平均收益增加。因此两方都用该分布无法构成均衡。

</div>

<div data-mb-solution="solution-timing-lattice-step-limit" data-mb-for="timing-lattice-step-limit">

**练习 3.4 解答。** 非负整数等待编号的均值为 $\sum_{\ell\ge1}R_\ell=q/(1-q)$，故计划时刻的均值是 $\Delta q/(1-q)$。使用 $1-q^2=2(c\Delta/V)q$，得到

$$
\mathbb E(\Delta K)=\frac{V(1+q)}{2c}.
$$

当 $\Delta\downarrow0$，式 (3.2) 使 $q\to1$，所以该均值趋于 $V/c$，等于连续均衡的计划时长。利用平局概率 $(1-q)/(1+q)$，其极限为零。

</div>

<div data-mb-solution="solution-timing-lattice-pure-threshold" data-mb-for="timing-lattice-pure-threshold">

**练习 3.5 解答。** 两方同格退出时，任一方多等一格可按同样成本独得奖品，因此没有同格均衡。在不同格点中，先退出的一方若选的是正格，改为零会严格减少成本，且仍是先退出，所以均衡中较早一方必为零。给定对方选 $k>0$，选零的收益为零，晚于 $k$ 的收益为 $V-kd$，而同格收益低于后一数值。于是选零最优当且仅当 $kd\ge V$。另一方面，给定对手为零，任何正格都独得奖品且成本为零。两条件合并就是所述均衡集合。$V=4,d=3$ 时最小 $k=2$，在 $(0,1)$ 中第一方改为二可得 $4-3=1>0$。

</div>
