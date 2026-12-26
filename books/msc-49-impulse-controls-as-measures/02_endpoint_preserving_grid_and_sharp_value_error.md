# 第二章　把脉冲挪到网格，终点不变而代价怎样变

如果只能每隔十分钟调拨一次，把一笔调拨顺延到最近的下一次操作，最终调拨的总数没有改变，期间却会有一小段时间库存不对。很多笔调拨时，不能只对照每个时间点，因为脉冲附近的错位可能和原来的一样高。比较整段错位持续的时间，再按调拨量累加，才能得到统一误差界。这个估计即使存在正负调拨，或把许多脉冲合在一个网格点，也仍然成立。

## 只移动时刻，不动终点的净量

沿用第一章的 $T,b,\nu,\ell,\kappa,L_\ell$ 和 $\kappa_*$。再假定 $\kappa$ 是 Lipschitz 函数，记其常数为 $L_\kappa$。取一个网格 $\mathcal G=\{0=t_0<t_1<\cdots<t_N=T\}$，最大步长为 $h=\max_{1\le j\le N}(t_j-t_{j-1})$。定义 $B_0=\{0\}$，$B_j=(t_{j-1},t_j]$ 对 $j\ge1$，把每格的净量移到右端：
$$
P_{\mathcal G}\nu=\sum_{j=0}^N \nu(B_j)\delta_{t_j}.
$$
仍记试探成本为 $C_0=J(m\delta_T)$。

**命题 2.1（端点和误差界）。** $P_{\mathcal G}\nu(I)=\nu(I)$，且 $\|P_{\mathcal G}\nu\|_{\mathrm{TV}}\le\|\nu\|_{\mathrm{TV}}$。进一步，
$$
\|x_\nu-x_{P_{\mathcal G}\nu}\|_1\le h\|\nu\|_{\mathrm{TV}},
\qquad
J(P_{\mathcal G}\nu)-J(\nu)
\le (L_\ell+L_\kappa)h\|\nu\|_{\mathrm{TV}} .
$$

**证明。** 各格两两不交并覆盖 $I$，故原测度与网格测度总质量相同。以 $|\nu(B_j)|\le|\nu|(B_j)$ 逐项估计并求和，即得全变差界。在 $t\in[t_{j-1},t_j)$，前面各格已贡献完全相同的净量，故
$$
x_\nu(t)-x_{P_{\mathcal G}\nu}(t)=\nu((t_{j-1},t]).
$$
其绝对值至多 $|\nu|(B_j)$。对每段积分并相加，所得 $\sum_j(t_j-t_{j-1})|\nu|(B_j)$ 不超过 $h\|\nu\|_{\mathrm{TV}}$。由跟踪代价的 Lipschitz 界，跟踪项之差不超过 $L_\ell h\|\nu\|_{\mathrm{TV}}$。

任一 $s\in B_j$ 都满足 $\kappa(t_j)\le \kappa(s)+L_\kappa h$；此式对 $B_0$ 也成立。因 $\kappa$ 非负，
$$
\int_I\kappa\,d|P_{\mathcal G}\nu|
=\sum_j\kappa(t_j)|\nu(B_j)|
\le\sum_j\int_{B_j}[\kappa(s)+L_\kappa h]\,d|\nu|(s).
$$
最后的和就是原调拨费用加 $L_\kappa h\|\nu\|_{\mathrm{TV}}$。与跟踪项相加得结论。$\square$

成本估计只有上界，不是绝对值界。即使 $\kappa$ 恒定且每格很短，同一格发生的正负调拨仍可在网格上完全抵消，从而大幅降低全变差成本。证明最小值收敛不需要阻止这种降低：任意网格方案本来就属于连续时间模型的可行类。

## 最优值误差与不能普遍改进的例子

设 $V_{\mathcal G}$ 为仅许在 $\mathcal G$ 上调拨，同时满足终点目标 $x_T$ 时的最优值。

**定理 2.2（网格最优值至多误差一阶）。** 网格问题取到最小值，并且
$$
0\le V_{\mathcal G}-V
\le (L_\ell+L_\kappa)h\,C_0/\kappa_* .
$$

**证明。** 网格上仍有试探测度 $m\delta_T$。将所有网格测度写成 $a_j\delta_{t_j}$ 之和，近似最优列的系数满足 $\sum_j a_j=m$ 且 $\sum_j|a_j|\le(C_0+1)/\kappa_*$。这一有限维闭有界集紧。调拨费用对各系数连续，跟踪费用也连续，因为两条网格路径的一致差不超过系数差的 $\ell^1$ 范数。故网格极小值达到。把网格测度看作普通测度得到 $V\le V_{\mathcal G}$。另一方面，对定理 1.2 的最优解 $\nu_*$ 使用命题 2.1，将它变成可行网格测度，于是
$$
V_{\mathcal G}\le J(P_{\mathcal G}\nu_*)\le V+(L_\ell+L_\kappa)h\|\nu_*\|_{\mathrm{TV}} .
$$
用定理 1.2 的全变差上界完成证明。$\square$

考虑无自然漂移、终点需恰好有一个单位库存的情形，令 $T=1,b=0,x_T=1,\kappa=1$。取给定时刻 $\tau\in(0,1)$ 和 $\ell(t,x)=|x-1_{[\tau,1]}(t)|$，即库存应在 $\tau$ 跳到一。此时连续时间最优值是 $1$，因为 $\delta_\tau$ 不产生跟踪损失，而且全部可行测度的全变差都至少为一。

若 $\tau\notin\mathcal G$，设 $\tau\in(t_i,t_{i+1})$，任意网格方案在跨过 $\tau$ 的这一格内只有一个库存常值 $c$。单就这一格的跟踪代价下界，
$$
(\tau-t_i)|c|+(t_{i+1}-\tau)|c-1|
\ge\min\{\tau-t_i,t_{i+1}-\tau\},
$$
因为 $|c|+|c-1|\ge1$。取邻近 $\tau$ 的两个端点中距离较近的一点，把单位调拨全放在那里，就实现此下界，而且在这一格之外不产生跟踪损失。由此
$$
V_{\mathcal G}=1+\min_{t_j\in\mathcal G}|t_j-\tau|.
$$
$\tau$ 恰好是网格点时，$\delta_\tau$ 本来可用，等式也成立。特别地，均匀 $N$ 分网格与 $\tau=1/2$ 时，奇数 $N$ 的误差是 $h/2$，偶数 $N$ 则为零。这说明一般估计中不能将 $h$ 一律换成 $o(h)$，也不能由两个不嵌套网格的步长较小就推出其最优值必更小。

## 习题

<div data-mb-exercise="impulse-grid-signed-example">

**2.1** 网格为 $\{0,1/2,1\}$，$\nu=2\delta_{1/8}-\delta_{3/8}+3\delta_{3/4}-2\delta_1$。计算 $P_{\mathcal G}\nu$、投影前后的全变差与轨迹 $L^1$ 差。背景 $b$ 可以任意，只要两条轨迹使用同一个 $b$。

</div>

<div data-mb-exercise="impulse-grid-linear-price-sharp">

**2.2** 在 $I=[0,h]$ 只取 $\{0,h\}$ 两个网格点，价格 $\kappa(t)=1+t$，跟踪代价为零。对 $\nu=\delta_\epsilon$、$0<\epsilon<h$，计算投影造成的成本增量，并说明命题 2.1 中价格项的系数一不能统一缩小。

</div>

<div data-mb-exercise="impulse-grid-off-grid-exact-rate">

**2.3** 在本章的跳跃跟踪例子中取 $\tau=1/3$，均匀分成 $N$ 格。求不同 $N$ 下的精确最优值，并给出每种情形的一个网格最优调拨。

</div>

<div data-mb-exercise="impulse-grid-minimum-price-only">

**2.4** 令 $\ell=0$，仍要求 $\nu(I)=m$。连续时间中求出最优值并刻画所有最优测度。然后给出网格最优值与连续最优值的差。

</div>

<div data-mb-exercise="impulse-value-stability-cost-perturbations">

**2.5** 保持同一可行类，将 $\ell,\kappa$ 改为满足第一章假设的 $\widetilde\ell,\widetilde\kappa$，两种价格共有正下界 $\kappa_*$。设 $|\ell(t,x)-\widetilde\ell(t,x)|\le\epsilon$ 对所有 $t,x$ 成立，且 $\|\kappa-\widetilde\kappa\|_\infty\le\eta$。记两个试探成本分别为 $C_0$、$\widetilde C_0$。证明两最优值之差的绝对值不超过 $T\epsilon+\eta\max(C_0,\widetilde C_0)/\kappa_*$。

</div>
