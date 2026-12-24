# 第二十二章　每一步都能重新混匀时，中间模型怎么摆才省方差

如果相邻模型只差一点，单个权重一般更稳定。但把中间模型放得很多，只在每步真的换到了该模型的独立样本时，才能直接把局部方差乘起来。在这一理想条件下，参数刻度并不适合到处均匀切割：同样一小格，某些位置会使分布变得更明显，某些位置则几乎不动。本章为有限状态的指数桥算出精确方差，再证明沿一个可积分的尺度等距摆放，能在步数趋多时获得最小首项。

## 22.1 独立刷新时，二阶矩可以乘起来

沿用[上一章](21_annealed_importance_weights_and_reverse_paths.md)的权重。现在额外假设每个 $P_j$ 的所有行都等于 $\pi_j$，即在每级做精确独立刷新。记 $R_m=E W_m^2/(EW_m)^2$，它是 $1$ 加相对方差。因为 $X_{j-1}$ 独立且服从 $\pi_{j-1}$，
$$
 R_m=\prod_{j=1}^m\sum_x\frac{\pi_j(x)^2}{\pi_{j-1}(x)}
     =\prod_{j=1}^m[1+\chi^2(\pi_j\|\pi_{j-1})].
 \tag{22.1}
$$
对其中一项，用 $E_{\pi_{j-1}}w_j=Z_j/Z_{j-1}$，将 $w_j/(Z_j/Z_{j-1})$ 识别为概率密度比；再由独立性把各步的二阶矩和均值相乘。只满足不变性、或只使边缘看起来近似 $\pi_j$，均不足以推出这个等式。

如果反过来用 $P_j=I$，这同样保持 $\pi_j$，但所有 $X_j=X_0$。权重完全望远镜消掉，$W_m=\gamma_m(X_0)/\gamma_0(X_0)$，其二阶矩不随中间层数改变。这两个极端使用同样的中间目标，方差却不同；差别在于沿途样本不是相互独立的。

## 22.2 指数桥上的精确差分

令 $\gamma_\beta(x)=\gamma_0(x)e^{\beta H(x)}$，$0\le\beta\le1$，其中 $\gamma_0>0$、$H$ 是有限状态空间上的实函数。用 $A(\beta)=\log\sum_x\gamma_\beta(x)$。为在右端做二阶差分，仍用同一式将 $A$ 定义到所有实 $\beta$；这并不要求在区间外抽样。直接微分有
$$
 A'(\beta)=E_{\pi_\beta}H,\qquad
 v(\beta):=A''(\beta)=\operatorname{Var}_{\pi_\beta}H.
$$
若 $0=\beta_0<\cdots<\beta_m=1$，$\delta_j=\beta_j-\beta_{j-1}$，将（22.1）的密度比代入得
$$
 \log R_m=\sum_{j=1}^m\left[
 A(\beta_{j-1}+2\delta_j)-2A(\beta_{j-1}+\delta_j)+A(\beta_{j-1})
 \right].
 \tag{22.2}
$$
单步也可写成 $\int_0^{\delta_j}\int_0^{\delta_j}v(\beta_{j-1}+s+t)\,ds\,dt$。因此当网格细时，局部代价近似为 $v(\beta_{j-1})\delta_j^2$，$H$ 波动大处，同样的参数步长会交更多方差。

## 22.3 等分热力学长度，而不是等分参数

定义长度 $\mathcal L=\int_0^1\sqrt{v(\beta)}\,d\beta$，及每段长度 $\ell_j=\int_{\beta_{j-1}}^{\beta_j}\sqrt{v(\beta)}\,d\beta$。它把参数中分布变化大的地方拉长，方差小的地方缩短。这个尺度称为[热力学长度](https://journals.aps.org/prl/abstract/10.1103/PhysRevLett.99.100602)；以下结论是关于独立刷新假设下的方差，不是对任意混合不足的链都成立的温度设计公式。

**定理 22.1（最佳的首项与网格）。** 若 $H$ 不恒定，则在所有 $m$ 步温度网格中，
$$
 \lim_{m\to\infty} m\,\inf_{\{\beta_j\}}\log R_m=\mathcal L^2 .
 \tag{22.3}
$$
取每段 $\ell_j=\mathcal L/m$ 的网格便达到此极限。取均匀参数网格时，$m\log R_m\to\int_0^1v(\beta)\,d\beta$，不小于 $\mathcal L^2$。

**证明。** 因为全支撑且 $H$ 不恒定，$v$ 在紧区间 $[0,2]$ 上有正常数下界 $v_{\min}$；$v$ 及其平方根也有有界导数。故每步的二阶差分为 $v(\beta_{j-1})\delta_j^2+O(\delta_j^3)$，而 $\ell_j^2$ 有同样的展开。两者的差绝对值不超过 $C\delta_j^3$，且二阶差分至少为 $v_{\min}\delta_j^2$。若挑选的某串网格使 $m\log R_m$ 一致有界，则 $m\sum_j\delta_j^2$ 一致有界，尤其最大步长趋零。于是
$$
 m\log R_m=m\sum_j\ell_j^2+o(1)\ge
          \left(\sum_j\ell_j\right)^2+o(1)=\mathcal L^2+o(1),
$$
其中误差由 $m\sum_j\delta_j^3\le(\max_j\delta_j)m\sum_j\delta_j^2$ 控制，最后用 Cauchy–Schwarz。对一串不满足有界性但想取下极限的候选网格，只需保留可能得到有限下极限的子列；所以该下界不需要预先要求“所有网格都够细”。等分长度的网格存在且最大步长为 $O(1/m)$，于是同一展开给 $m\log R_m\to\mathcal L^2$。对均匀参数网格，应用 $v$ 的 Riemann 和，得所列极限。若 $H$ 恒定，则全部权重确定、方差为零、$\mathcal L=0$，此时没有必要再用长度选网格。

因为 $\mathcal L^2/m$ 很小时，$\log R_m$ 与 $R_m-1$ 同阶，这也是理想刷新下相对方差的首项。现实成本还要看每步刷新需要多少次转移，是否存在罕见的横跨状态变化。证明没有将这笔成本置为零以后再声称给出计算量下界。

## 习题

[查看本章题解](SOLUTIONS.md#第二十二章)

<div data-mb-exercise="ch22-ex01">

**练习 22.1。** 两状态 $\gamma_\beta=(1,3^\beta)$。取 $\beta=(0,1/2,1)$ 且精确独立刷新，求 $R_2$；与只有一段的直接重要性抽样比较。

</div>

<div data-mb-exercise="ch22-ex02">

**练习 22.2。** 若 $H(x)\equiv c$，直接算任一网格下的所有单步权重、总权重及方差。为什么等长度切分在这个例子里不提供唯一的网格？

</div>

<div data-mb-exercise="ch22-ex03">

**练习 22.3。** 对 $\gamma_\beta=(1,3^\beta)$，求长度 $\mathcal L$ 和 $m$ 步等长度网格的状态一概率序列。比较等长网格与均匀参数网格的理论方差首项。

</div>

<div data-mb-exercise="ch22-ex04">

**练习 22.4。** 在练习 22.1 的两段例子，第一步转移以概率 $h$ 保持原状态，以概率 $1-h$ 独立刷新到 $\pi_{1/2}$。末态转移任取合法的 $P_2$。算 $R_2$ 如何随 $h$ 改变，解释为什么调温度不能替代实际移动。

</div>

<div data-mb-exercise="ch22-ex05">

**练习 22.5。** 若已知 $v(\beta)\ge v_{\min}>0$ 在 $[0,2]$ 成立，证明对所有严格递增的 $m$ 步网格有 $\log R_m\ge v_{\min}/m$。若目标相对方差不超过 $\varepsilon>0$，这给出什么必要的步数界？

</div>
