# 第一章　允许瞬时调拨后，为什么最小值可取到

一份货刚开门就该到库。如果一开始库存是零，终点必须有一份货，而一天内每一刻都想把库存保持在一，那么越早补充越好。允许任意大的入库速率，可以把这份货逐步集中到更短的开门时段；但只要速率仍是可积函数，库存就不能在开门时从零跳到一。把这次变化记录成时刻零的一个测度原子，便得到原来缺失的最优方案。下面要证明，这种扩充在一整类代价下都会给出实际的最小值。

## 把什么时候调拨写成测度

设 $T>0$，$I=[0,T]$。连续函数 $b:I\to\mathbb R$ 表示没有调拨时的库存轨迹，约定刚开门、尚未执行任何调拨时库存为 $b(0)$。控制为 $I$ 上的有限实有符号 Radon 测度 $\nu$；瞬时增加 $a$ 记为 $a\delta_s$，其中 $\delta_s$ 是时刻 $s$ 的单位点质量；若调拨具有可积速率 $v$，则写成 $v(t)\,dt$。执行完截至 $t$ 的全部调拨后，库存为
$$
x_\nu(t)=b(t)+F_\nu(t),\qquad F_\nu(t)=\nu([0,t]).
$$
这个约定使 $x_\nu(0)=b(0)+\nu(\{0\})$，且终点包含时刻 $T$ 发生的调拨。对 $t<T$，当 $r\downarrow t$ 时，$(t,r]$ 递减为无点集，有限全变差的连续性给出 $F_\nu(r)\to F_\nu(t)$。故 $x_\nu$ 右连续，并不要求左极限等于右侧值。

设终点目标 $x_T$，记 $m=x_T-b(T)$。可行性等价于 $\nu(I)=m$。给定可测跟踪代价 $\ell:I\times\mathbb R\to[0,\infty)$，假定 $\ell(\cdot,0)$ 可积且对一切 $t$，$\ell(t,\cdot)$ 是同一个常数 $L_\ell$ 下的 Lipschitz 函数。时间价格 $\kappa:I\to\mathbb R$ 连续，并满足 $\kappa(t)\ge\kappa_*>0$。定义
$$
J(\nu)=\int_0^T \ell(t,x_\nu(t))\,dt
              +\int_I \kappa(t)\,d|\nu|(t).
$$
此处 $|\nu|$ 是全变差测度，$\|\nu\|_{\mathrm{TV}}=|\nu|(I)$。用绝对数量计价，是因为向外调拨也要付出费用；例如先补一份再调走一份，净量为零却不是零成本。轨迹的上界 $\|b\|_\infty+\|\nu\|_{\mathrm{TV}}$ 保证第一项有限；第二项因 $\kappa$ 在紧区间有界也有限。

## 累积轨迹在哪种意义下收敛

测度弱星收敛 $\nu_j\rightharpoonup^*\nu$ 指对每个实连续函数 $\phi$，都有 $\int_I\phi\,d\nu_j\to\int_I\phi\,d\nu$。累积函数所用的 $1_{[0,t]}$ 不连续，所以不能直接把它当作测试函数。两个相反脉冲从 $t$ 的两侧靠过去，它们在连续测试下会抵消，但累积函数在一个窄时段内仍会变化整整一份。求整个时段的跟踪代价，恰好不需要那个单点极限。

**命题 1.1（累积路径在 $L^1$ 中连续）。** 若 $\nu_j\rightharpoonup^*\nu$，且 $\sup_j\|\nu_j\|_{\mathrm{TV}}\le B<\infty$，则 $\|F_{\nu_j}-F_\nu\|_{L^1(I)}\to0$。

**证明。** 对 $t,s\in I$、$\epsilon>0$，令
$$
k_\epsilon(t,s)=\min\{1,\max\{0,1+(t-s)/\epsilon\}\},\qquad
F_\nu^\epsilon(t)=\int_I k_\epsilon(t,s)\,d\nu(s).
$$
$k_\epsilon(t,\cdot)$ 连续，等于一当 $s\le t$，等于零当 $s\ge t+\epsilon$，取值介于零与一。因而
$$
\begin{aligned}
\|F_\nu^\epsilon-F_\nu\|_1
&\le \int_0^T|\nu|((t,t+\epsilon)\cap I)\,dt\\
&\le \epsilon\|\nu\|_{\mathrm{TV}} .
\end{aligned}
$$
第二行用 Tonelli 把顺序交换：对固定 $s$，容许的 $t$ 至多占长度 $\epsilon$。对每个 $t$，弱星收敛给出 $F_{\nu_j}^\epsilon(t)\to F_\nu^\epsilon(t)$；这些函数在 $t$ 上分别由 $B$ 与 $\|\nu\|_{\mathrm{TV}}$ 控制，故支配收敛给出 $L^1$ 收敛。原路径差的上极限遂不超过 $\epsilon(B+\|\nu\|_{\mathrm{TV}})$，再令 $\epsilon\downarrow0$。$\square$

**定理 1.2（带终点约束的最优测度存在）。** 在上述假设下，$V=\inf_{\nu(I)=m}J(\nu)$ 是有限的，且可达到。每个最优 $\nu_*$ 满足 $\|\nu_*\|_{\mathrm{TV}}\le C_0/\kappa_*$，其中 $C_0=J(m\delta_T)$。

**证明。** 试探测度 $m\delta_T$ 可行，所以 $0\le V\le C_0<\infty$。取一列可行测度 $\nu_j$ 使 $J(\nu_j)\to V$ 并且 $J(\nu_j)\le C_0+1$。两项代价非负且第二项不小于 $\kappa_*\|\nu_j\|_{\mathrm{TV}}$，故全变差有界。这里使用紧区间上的 Riesz–Markov 定理：有限实有符号 Radon 测度与 $C(I)^*$ 等距对应。由 Banach–Alaoglu 定理，这个有界序列有弱星收敛子列；这里可取子列而不只是子网，因为 $C(I)$ 可分，故每个对偶有界球的弱星拓扑可度量。其极限记 $\nu_*$。取 $\phi=1$ 得 $\nu_*(I)=m$。

命题 1.1 与 Lipschitz 界说明跟踪代价沿子列收敛到 $\nu_*$ 的跟踪代价。对调拨费用，因 $\kappa$ 连续且正，Riesz–Markov 的范数公式给出
$$
\int_I \kappa\,d|\nu_*|
=\|\kappa\nu_*\|_{\mathrm{TV}}
=\sup_{\|\phi\|_\infty\le1,\ \phi\in C(I)}
\left|\int_I \kappa\phi\,d\nu_*\right|
\le \liminf_j \int_I \kappa\,d|\nu_j| .
$$
最后一步对每个 $\phi$ 先在弱星收敛中取极限，再取上确界。于是 $\nu_*$ 可行且 $J(\nu_*)\le V$，只可能取等。由 $\kappa_*\|\nu_*\|_{\mathrm{TV}}\le V\le C_0$ 得范数界。$\square$

开头的例子取 $T=1,b=0,x_T=1,\kappa=1,\ell(t,x)=|x-1|$。任何可行调拨的全变差至少为一，$\delta_0$ 恰使跟踪项处处为零，所以总成本为一。绝对连续的控制若也要达到一，就必须使连续轨迹在几乎处处等于一，从而在整个区间等于一；这和其初值仍为零冲突。不过在 $[0,\epsilon]$ 以恒速 $1/\epsilon$ 调拨，费用刚好为一，跟踪误差为 $\epsilon/2$。两种控制类别的下确界相同，区别就在是否达到。

## 习题

<div data-mb-exercise="impulse-separated-signed-jumps">

**1.1** 设 $I=[0,1]$、$b(t)=t$、$\nu=2\delta_0-3\delta_{1/2}+\delta_1$。写出全部半开区间上的库存轨迹和终点库存，并算出净调拨与全变差。

</div>

<div data-mb-exercise="impulse-dipole-weak-star">

**1.2** 令 $n\ge3$，$\nu_n=\delta_{1/2-1/n}-\delta_{1/2+1/n}$。证明 $\nu_n$ 弱星趋于零，求 $F_{\nu_n}(1/2)$ 和 $\|F_{\nu_n}\|_1$。

</div>

<div data-mb-exercise="impulse-price-cost-cancellation">

**1.3** 令 $\rho_n=\delta_{1/n}-\delta_0$，价格 $\kappa(t)=1+t$。计算调拨费用的极限与极限测度的费用，说明为什么定理 1.2 中只能保证下半连续。

</div>

<div data-mb-exercise="impulse-terminal-atom-minimum">

**1.4** 取 $T=1,b=0,x_T=1,\kappa=1,\ell(t,x)=|x|$。求最优值与全部最优测度。特别说明为什么只在最后一刻做的调拨能改变终点却不付出跟踪代价。

</div>

<div data-mb-exercise="impulse-strictly-convex-tracking-uniqueness">

**1.5** 若 $\ell(t,\cdot)$ 对几乎每个 $t$ 都严格凸，证明定理 1.2 的最优测度唯一。需要解释：为什么可行的两个测度只要不同，它们的跟踪轨迹就必在一个正测集合上不同。

</div>
