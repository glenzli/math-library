# 第二章　圆周上的似然与均匀性检验

把一段时间内的风向都画在圆周上，有些天的读数围在同一个方向附近，有些天却铺得很开。上一章的合成向量能给出一个中心方位，它的长度也会随样本的集中程度变化。现在给每个角度指定一个概率密度，检验这两个读数是否恰好提供了极大似然估计所需的信息。若不同风向完全抵消，还要判断风险或似然能报告什么。

## 2.1　一个围绕中心方向的圆周分布

**定义 2.1（von Mises 分布）。** 设 $\mu$ 是模 $2\pi$ 的方向，$\kappa\ge0$ 是集中参数。对一个周期内的角度 $\theta$，取关于角度 Lebesgue 测度的概率密度
$$
f_{\mu,\kappa}(\theta)=\frac{\exp(\kappa\cos(\theta-\mu))}{Z(\kappa)},\qquad
Z(\kappa)=\int_{-\pi}^{\pi}\exp(\kappa\cos t)\,\mathrm dt.
$$
由于积分按整周进行，平移方向不改变归一化常数。当 $\kappa=0$ 时，密度为 $1/(2\pi)$，与 $\mu$ 无关。当 $\kappa>0$ 时，密度在 $\theta=\mu$ 最大，同样偏离中心角度的两个位置密度相等。

**引理 2.2（集中参数和平均向量长度）。** 令 $A(\kappa)=Z'(\kappa)/Z(\kappa)$。若 $\Theta$ 服从定义 2.1 的分布，则
$$
\mathbb E e^{\mathrm i\Theta}=A(\kappa)e^{\mathrm i\mu}.
$$
函数 $A$ 连续且严格递增，$A(0)=0$，并且 $\lim_{\kappa\to\infty}A(\kappa)=1$。

**证明。** 在任一有界的 $\kappa$ 区间，$e^{\kappa\cos t}$ 及它对 $\kappa$ 的前两阶导数都被同一常数控制。在有限长度的积分区间上可用控制收敛在积分号内求导。把角度平移 $\mu$ 后，$\sin t$ 的积分因奇对称性为零，$\cos t$ 的期望是 $Z'(\kappa)/Z(\kappa)$。再求导并用商法则，得到
$$
A'(\kappa)=\mathbb E_{0,\kappa}(\cos^2\Theta)-\bigl(\mathbb E_{0,\kappa}\cos\Theta\bigr)^2
=\operatorname{Var}_{0,\kappa}(\cos\Theta)>0.
$$
方差严格为正，因为每个有限参数的密度处处为正，而 $\cos\Theta$ 在不同正概率区间取不同值。均匀分布下余弦均值为零。

为得到另一端的极限，固定 $\delta\in(0,1)$，令 $c_\delta>0$ 为集合 $\{t\in[-\pi,\pi]:\cos t\ge1-\delta/2\}$ 的长度。事件 $\{\cos\Theta\le1-\delta\}$ 的分子积分至多为 $2\pi e^{\kappa(1-\delta)}$，分母积分至少为 $c_\delta e^{\kappa(1-\delta/2)}$。因此该事件概率趋于零，而且
$$
0\le 1-A(\kappa)\le \delta+2\mathbb P_{0,\kappa}(\cos\Theta\le 1-\delta).
$$
先令 $\kappa\to\infty$，再令 $\delta\downarrow0$，得到极限 $1$。因此有限的非负集中参数与 $[0,1)$ 上的合成长建立严格单调的对应。

## 2.2　从样本合成向量读取参数

设 $\Theta_1,\ldots,\Theta_n$ 为独立同分布观测，$n\ge1$，记 $m_n=n^{-1}\sum_i e^{\mathrm i\Theta_i}$、$R_n=|m_n|$。若 $R_n>0$，取 $\widehat\mu$ 使 $m_n=R_n e^{\mathrm i\widehat\mu}$。对数似然满足
$$
\ell(\mu,\kappa)=\kappa\sum_i\cos(\Theta_i-\mu)-n\log Z(\kappa).
$$
对 $R_n>0$ 且 $\kappa>0$，角度和等于 $n R_n\cos(\mu-\widehat\mu)$，所以在 $\mu=\widehat\mu$ 最大。对 $R_n=0$，它恒等于零。固定 $\kappa$ 后，最大对数似然因此总是 $n(\kappa R_n-\log Z(\kappa))$，其关于 $\kappa$ 的导数是 $n(R_n-A(\kappa))$。

**命题 2.3（极大似然及其边界）。** 当 $0<R_n<1$，唯一极大似然解是 $\widehat\mu$ 与 $\widehat\kappa=A^{-1}(R_n)>0$。当 $R_n=0$，极大值在 $\kappa=0$，所有 $\mu$ 给出同一个密度。当 $R_n=1$，不存在有限极大似然解。

**证明。** 在第一种情形，$A$ 从 $0$ 严格增至 $1$，故导数在唯一的内部根之前为正、之后为负，再用上面的角度最大化即可。第二种情形，$\kappa>0$ 时导数为负，于是最优参数为 $0$。最后，当 $R_n=1$ 时，导数始终为正。进一步有
$$
\exp\!\left(-\tfrac1n\max_\mu\ell(\mu,\kappa)\right)
=e^{-\kappa}Z(\kappa)=\int_{-\pi}^{\pi}e^{-\kappa(1-\cos t)}\,\mathrm dt\longrightarrow0.
$$
被积函数在除零点外逐点趋于零，且由 $1$ 控制，所以可用控制收敛。这表明最大对数似然沿 $\kappa\to\infty$ 趋于 $+\infty$。由第一章的集中长度判据，$R_n=1$ 恰对应所有样本方向相同。

例如观测角度为 $0,0,\pi/2$。合成向量是 $(2+\mathrm i)/3$，所以 $R_n=\sqrt5/3$，中心估计为 $\arctan(1/2)$。集中度由 $A(\widehat\kappa)=\sqrt5/3$ 唯一决定。可逐步扩大一个试算上界，直到 $A$ 超过目标，再在该区间按单调性二分求解。

若真实模型参数满足 $0<\kappa<\infty$，则可用[有界观测的标量强大数律](https://github.com/glenzli/math-library/blob/e69a9ade6e2e063fe84e0c6da1f3728bf6aed549/books/probability-and-statistics/46_integrable_iid_strong_law_by_truncation_and_maximal_control.md)分别处理正弦和余弦。两项同时收敛，给出 $m_n\to A(\kappa)e^{\mathrm i\mu}$ 几乎必然。极限的长度严格介于 $0$ 和 $1$，所以最终样本落在有唯一有限解的情形，由标准化向量及严格单调连续函数的反函数都连续，得到 $e^{\mathrm i\widehat\mu}\to e^{\mathrm i\mu}$、$\widehat\kappa\to\kappa$。若真实 $\kappa=0$，则 $R_n\to0$ 且集中度估计趋于零，均匀密度本身无法识别中心方向。

## 2.3　用第一谐波检查均匀性

统计量 $R_n$ 是平均余弦与平均正弦组成的向量长度，因此只用到第一谐波。考虑零假设 $\Theta_i$ 独立且在圆周上均匀。令 $V_i=(\cos\Theta_i,\sin\Theta_i)^\top$。由整周积分，$\mathbb E V_i=0$、$\operatorname{Cov}(V_i)=I_2/2$。长度平方中的交叉项期望为零，所以
$$
\mathbb E_0 R_n^2=\frac{1}{n^2}\sum_i\mathbb E_0\|V_i\|^2=\frac1n.
$$
这给出有限样本的上界 $\mathbb P_0(R_n\ge r)\le1/(nr^2)$，适用于 $r>0$。例如用 $r=(n\alpha)^{-1/2}$ 作拒绝阈值，水平至多为 $\alpha$。当阈值超出 $[0,1]$，这个规则不会拒绝。

若使用[固定维数中心极限定理](https://github.com/glenzli/math-library/blob/e69a9ade6e2e063fe84e0c6da1f3728bf6aed549/books/probability-and-statistics/52_vector_limits_and_delta_method.md)，可得到更直接的渐近校准。归一化项 $V_i/\sqrt n$ 有统一递减的范数上界，满足 Lindeberg 条件。于是 $\sqrt{2n}\,n^{-1}\sum_i V_i$ 弱收敛到协方差为 $I_2$ 的标准正态。由连续映射，$2nR_n^2$ 弱收敛到其平方范数，分布为 $\chi^2_2$。因此可以用该分布的连续分位数作渐近阈值。这个卡方结论基于样本大小趋于无穷。

对有非零平均向量的固定备择，$R_n$ 几乎必然趋于正数，$2nR_n^2$ 遂趋于无穷。第一谐波相消的非均匀分布同样可能存在。例如在 $0,\pi/2,\pi,3\pi/2$ 四个等间隔方位上的等权分布有相同的零均值和协方差 $I_2/2$，用同样的中心极限定理仍得到同一个卡方极限，无法由这个极限区分零假设与该备择。此时可另看对称性允许的更高次谐波。

## 习题

<div data-mb-exercise="direction-02-01">

**2.1　等距分布在中心两边。** 两份读数为 $\phi\pm\delta$，其中 $0<\delta<\pi/2$。求样本合成向量、中心估计以及集中度所满足的方程。再分别讨论 $\delta=0$ 和 $\delta=\pi/2$。

</div>

<div data-mb-exercise="direction-02-02">

**2.2　分布是否识别中心及集中度。** 证明两个 von Mises 密度给出同一分布，当且仅当它们的集中度相同，且共同集中度为正时中心方向也相同。可用第一谐波的总体期望。

</div>

<div data-mb-exercise="direction-02-03">

**2.3　很短的合成向量。** 在 $\kappa\downarrow0$ 时证明 $A(\kappa)=\kappa/2+O(\kappa^3)$。用正弦、余弦的整周积分或奇偶对称性控制 Taylor 展开中的项。求 $R\downarrow0$ 时 $A^{-1}(R)$ 的最低阶及误差阶。

</div>

<div data-mb-exercise="direction-02-04">

**2.4　绕圆周旋转时的检验阈值。** 证明将全体读数旋转任一共同角度时，$2nR_n^2$ 不变。对均匀零假设，若 $n=100$、$\alpha=1/20$，算出题中有限样本拒绝阈值 $r$ 的确切值。若 $n=10$ 而 $\alpha$ 不变，该阈值会产生拒绝吗？

</div>

<div data-mb-exercise="direction-02-05">

**2.5　四个方向的反例。** 从 $0,\pi/2,\pi,3\pi/2$ 中等概率独立抽样。直接计算 $\mathbb E e^{\mathrm i\Theta}$ 以及 $\mathbb E e^{4\mathrm i\Theta}$。再证明对均匀分布后者等于零。在这两个模型之间，说明基于样本第四谐波的绝对值如何给出一致区分。

</div>
