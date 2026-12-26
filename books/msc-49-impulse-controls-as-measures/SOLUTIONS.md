# 习题解答

## 测度控制和最优解

<div data-mb-solution="impulse-separated-signed-jumps-answer" data-mb-for="impulse-separated-signed-jumps">

**1.1** 对 $0\le t<1/2$，只累积了第一个脉冲，故 $x_\nu(t)=t+2$。对 $1/2\le t<1$，净量为 $2-3=-1$，故 $x_\nu(t)=t-1$。到终点把最后的一份也计入，$x_\nu(1)=1+2-3+1=1$。三个脉冲的净调拨为零，但支撑点不同，全变差是 $|2|+|-3|+|1|=6$。

</div>

<div data-mb-solution="impulse-dipole-weak-star-answer" data-mb-for="impulse-dipole-weak-star">

**1.2** 对连续测试函数 $\phi$，$\int\phi\,d\nu_n=\phi(1/2-1/n)-\phi(1/2+1/n)\to0$。$F_{\nu_n}$ 在半开区间 $[1/2-1/n,1/2+1/n)$ 上为一，其他地方为零。所以 $F_{\nu_n}(1/2)=1$ 并不趋于零，但 $\|F_{\nu_n}\|_1=2/n$ 趋零。

</div>

<div data-mb-solution="impulse-price-cost-cancellation-answer" data-mb-for="impulse-price-cost-cancellation">

**1.3** 两个脉冲的时刻不同，故 $|\rho_n|=\delta_{1/n}+\delta_0$，费用为 $(1+1/n)+1\to2$。然而连续测试给出 $\int\phi\,d\rho_n=\phi(1/n)-\phi(0)\to0$，所以弱星极限是零测度，其费用为零。严格不等式说明，即便价格固定连续、全变差统一有界，按绝对数量计费也不会普遍在弱星收敛下连续。

</div>

<div data-mb-solution="impulse-terminal-atom-minimum-answer" data-mb-for="impulse-terminal-atom-minimum">

**1.4** 可行时 $\|\nu\|_{\mathrm{TV}}\ge|\nu(I)|=1$，且跟踪项非负。$\nu=\delta_1$ 的轨迹在 $[0,1)$ 上为零，终点为一，故跟踪项的积分为零，总费用为一。若其他测度也取得一，跟踪积分必为零，即 $F_\nu=0$ 几乎处处。在 $[0,1)$ 上右连续，因而 $F_\nu(t)=0$ 对每个 $t<1$ 成立，否则某段正长度区间内会远离零。从 $F_\nu$ 的区间差可知测度限制到 $[0,1)$ 为零。终点净量只能来自 $\{1\}$，所以唯一最优测度是 $\delta_1$。积分不受单一时刻影响，终点约束则受这个时刻影响。

</div>

<div data-mb-solution="impulse-strictly-convex-tracking-uniqueness-answer" data-mb-for="impulse-strictly-convex-tracking-uniqueness">

**1.5** 假设两可行测度 $\nu,\eta$ 的轨迹几乎处处相等。右连续性使它们在 $[0,T)$ 的每一点都相等，且可行性使终点也相等。因此 $\nu$ 与 $\eta$ 对所有 $[0,t]$ 给出同一值，也对生成 Borel 集的各半开区间以及 $\{0\}$ 给相同值，由有限测度的唯一性得 $\nu=\eta$。若两测度不同，它们的轨迹便在一个正测集合上不同。

两测度的均值可行，而且轨迹正好是原两条轨迹的均值。跟踪项严格凸所给的点态严格不等式在上述正测集合中几乎处处成立，所以对积分仍严格。加权全变差是范数，提供凸但未必严格的估计。若 $\nu,\eta$ 都最优，两项相加使均值成本严格小于最优值，矛盾。存在性由定理 1.2 给出。

</div>

## 时间网格、最优值与稳定性

<div data-mb-solution="impulse-grid-signed-example-answer" data-mb-for="impulse-grid-signed-example">

**2.1** 第一半两笔的净量是 $2-1=1$，后半两笔的净量是 $3-2=1$，故 $P_{\mathcal G}\nu=\delta_{1/2}+\delta_1$。全变差从 $8$ 降到 $2$。轨迹差在 $[1/8,3/8)$ 为 $2$、在 $[3/8,1/2)$ 为 $1$、在 $[3/4,1)$ 为 $3$，其他时段为零。$L^1$ 差为 $2(1/4)+1(1/8)+3(1/4)=11/8$。

</div>

<div data-mb-solution="impulse-grid-linear-price-sharp-answer" data-mb-for="impulse-grid-linear-price-sharp">

**2.2** $P_{\mathcal G}\nu=\delta_h$，前后成本为 $1+\epsilon$ 和 $1+h$，增量 $h-\epsilon$。由于 $L_\kappa=1$ 且 $\|\nu\|_{\mathrm{TV}}=1$，其与命题中的价格上界 $h$ 的比值为 $1-\epsilon/h$。固定 $h$，令 $\epsilon\downarrow0$，比值趋于一；任何较小的统一系数都会被足够小的 $\epsilon$ 推翻。

</div>

<div data-mb-solution="impulse-grid-off-grid-exact-rate-answer" data-mb-for="impulse-grid-off-grid-exact-rate">

**2.3** 按跨越目标跳点的单格下界，最优值等于 $1+\min_j|j/N-1/3|$，把单位脉冲放在最近点即可实现。若 $N=3k$，最近点为 $k/N$，最优值为 $1$。若 $N=3k+1$，$N/3=k+1/3$，最近点还是 $k/N$；若 $N=3k+2$，$N/3=k+2/3$，最近点为 $(k+1)/N$。后两种最优值均为 $1+1/(3N)$。

</div>

<div data-mb-solution="impulse-grid-minimum-price-only-answer" data-mb-for="impulse-grid-minimum-price-only">

**2.4** 写 $\kappa_{\min}=\min_{t\in I}\kappa(t)>0$。每个可行测度都满足
$$
\int_I\kappa\,d|\nu|\ge \kappa_{\min}\|\nu\|_{\mathrm{TV}}\ge \kappa_{\min}|m|.
$$
在最便宜的时刻取单个脉冲 $m\delta_s$ 即可达到这个值。若 $m=0$，只有零测度能得到零成本；若 $m\ne0$，第一个等号等价于全变差集中于 $\{\kappa=\kappa_{\min}\}$，第二个等号等价于 $\nu$ 跟 $m$ 同号（Jordan 正负两部分中只有相应一部分可非零）。因此所有最优解恰是这一最便宜时刻集合上与 $m$ 同号、质量总和为 $m$ 的测度。把同一论证限制在 $\mathcal G$ 上，网格最优值差为 $|m|(\min_{t_j\in\mathcal G}\kappa(t_j)-\kappa_{\min})$。

</div>

<div data-mb-solution="impulse-value-stability-cost-perturbations-answer" data-mb-for="impulse-value-stability-cost-perturbations">

**2.5** 对任何可行测度 $\nu$，由于轨迹相同，两成本之差的绝对值至多 $T\epsilon+\eta\|\nu\|_{\mathrm{TV}}$。将第一个问题的最优解 $\nu_*$ 用于第二个问题，得到 $\widetilde V-V\le T\epsilon+\eta C_0/\kappa_*$，其中用了定理 1.2 的范数界。交换两个问题，得到 $V-\widetilde V\le T\epsilon+\eta\widetilde C_0/\kappa_*$。取这两个界的最大值即可。

</div>
