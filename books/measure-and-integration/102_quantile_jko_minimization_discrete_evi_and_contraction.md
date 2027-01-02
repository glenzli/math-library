# 第一百零二章　JKO 变分离散化、离散 EVI 与相对熵衰减

上一章已将相对熵扩展到紧区间上的整个概率空间，并严格证明它的弱下半连续与分位位移凸性。现在可以在不要求初值密度光滑的情况下，通过每一步的变分最小化构造一个离散扩散轨道：每次既要减少熵，又要限制与上一概率的运输距离。这是 Jordan–Kinderlehrer–Otto（JKO）型时离散方法。本章建立一步最小化的存在唯一性、离散演化变分不等式与明确收敛率；连续时间弱解的构造及辨识将是进一步的研究内容。

## 102.1 Hilbert 分位几何中的离散变分问题

沿用 $I=[a,b]$、参考概率 $\gamma$、$V''\ge\kappa$。定义时间步长 $\tau>0$，假设 $1+\kappa\tau>0$。对给定当前概率 $\mu$，定义下一步
$$
\mu^+=\arg\min_{\nu\in\mathcal P(I)}
\left\{H(\nu\mid\gamma)+\frac1{2\tau}W_2^2(\nu,\mu)\right\}.
$$
惩罚项使最小化不只是立即转移到平衡 $\gamma$，而是经有限代价逐步靠近。由于分位函数均非减且值域位于紧区间，Helly 选择定理给任意序列一个在极限单调函数的连续点逐点收敛的子列，极限的间断点至多可数，由支配收敛该子列在分位 L² 中收敛到一个合法分位函数。因此区间概率在 W₂ 中紧致；上一章熵下半连续，且 $W_2$ 在此弱收敛拓扑连续，最小化序列有收敛子列并由下半连续性得到最小值。比较 $\nu=\gamma$ 使目标有限，所以 $\mu^+$ 具有有限相对熵，即使 $\mu$ 原先为奇异概率也不影响存在性。

为得到唯一性，使用分位等距，将所有概率嵌到 $\mathcal H=L^2(0,1)$ 的闭凸集 $\mathcal K$（几乎处处非减、值于 $I$ 的分位函数，参见第82章）。用 $H(Q)$ 简记对应熵，当前分位为 $x$，下一步为 $u=J_\tau x$。上一章的凸性给
$$
H((1-\lambda)Q+\lambda R)\le(1-\lambda)H(Q)+\lambda H(R)-\frac\kappa2\lambda(1-\lambda)\|Q-R\|^2.
$$
又平方距离满足
$$
\|(1-\lambda)Q+\lambda R-x\|^2
=(1-\lambda)\|Q-x\|^2+\lambda\|R-x\|^2-\lambda(1-\lambda)\|Q-R\|^2 .
$$
故最小化目标具有强凸系数 $\kappa+1/\tau>0$。若存在两个不同最小点，中点目标严格低于最小值，矛盾。因此下一步唯一。这里把 $J_\tau$ 看成分位空间上的近端映射。

## 102.2 强凸切线支撑与离散 EVI

给定 $x\in\mathcal K$，令 $u=J_\tau x$。对任意 $v\in\mathcal K$ 且 $H(v)<\infty$，令 $u_\lambda=(1-\lambda)u+\lambda v$，最小化性质给
$$
0\le H(u_\lambda)-H(u)+\frac1{2\tau}(\|u_\lambda-x\|^2-\|u-x\|^2).
$$
用强凸上界及平方展开，除以 $\lambda>0$ 并令 $\lambda\downarrow0$，得到
$$
\boxed{
H(v)\ge H(u)+\frac1\tau\langle x-u,v-u\rangle+\frac\kappa2\|v-u\|^2 .
}
$$
对 $H(v)=+\infty$ 右边有限，自动成立。注意这里没有假设熵可微或最小点落在凸集的内部；从单侧插值的最小化直接得到支撑不等式。

在任意 Hilbert 空间中有
$$
2\langle u-x,u-v\rangle=\|u-v\|^2-\|x-v\|^2+\|u-x\|^2 .
$$
将支撑式移项并用上述恒等式，得到离散演化变分不等式（EVI）
$$
\boxed{
\frac{\|u-v\|^2-\|x-v\|^2+\|u-x\|^2}{2\tau}
+\frac\kappa2\|u-v\|^2+H(u)\le H(v).
}
$$
利用分位等距，这也就是概率空间上下一步距离、上一时刻距离与步长的 Wasserstein 形式。它与第100章连续时间 EVI 相似，但多出一个非负的步长平方项；不能在未取极限时把离散差商直接写成时间导数。

## 102.3 JKO 映射的收缩与距离趋平衡

设 $u=J_\tau x,\widetilde u=J_\tau\widetilde x$，两者的熵都有限。支撑不等式分别取 $v=\widetilde u$、$v=u$，求和消去熵项：
$$
\begin{aligned}
0&\ge \frac1\tau\langle x-u,\widetilde u-u\rangle+
\frac1\tau\langle\widetilde x-\widetilde u,u-\widetilde u\rangle
+\kappa\|u-\widetilde u\|^2\\
&=\frac1\tau\langle\widetilde x-x,u-\widetilde u\rangle
+(1/\tau+\kappa)\|u-\widetilde u\|^2 .
\end{aligned}
$$
因此 $\langle x-\widetilde x,u-\widetilde u\rangle\ge(1+\kappa\tau)\|u-\widetilde u\|^2$。由 Cauchy–Schwarz（输出差为零时显然），
$$
\boxed{\|J_\tau x-J_\tau\widetilde x\|\le\frac1{1+\kappa\tau}\|x-\widetilde x\|.}
$$
在概率空间上对应 $W_2$ 的同样 Lipschitz 性。若 $\kappa>0$ 收缩因子严格小于一，若 $\kappa=0$ 非扩张；当 $\kappa<0$ 但 $1+\kappa\tau>0$ 时只是一个扩张上界。

由于 $H(\gamma\mid\gamma)=0$ 且所有熵非负，以 $Q_\gamma$ 为当前分位时目标函数在它自身为零，故 $J_\tau Q_\gamma=Q_\gamma$。从任意初值 $x^0$ 迭代 $x^{k+1}=J_\tau x^k$，当 $\kappa>0$，
$$
W_2(\mu^k,\gamma)=\|x^k-Q_\gamma\|
\le(1+\kappa\tau)^{-k}W_2(\mu^0,\gamma).
$$
第一步后熵有限，但距离收缩从初值就成立。以固定物理时间 $t=k\tau$，上述因子在 $\tau\downarrow0$ 时趋向 $e^{-\kappa t}$，与连续时间收缩相符；这种因子核对并不独立证明离散轨道已经收敛到某个连续解。

## 102.4 熵衰减及后验误差

设 $\kappa>0$，当前 $x$ 熵有限，$u=J_\tau x$。令 $v=x$ 代入离散 EVI，
$$
H(x)-H(u)\ge(1/\tau+\kappa/2)\|u-x\|^2 .
$$
再以 $v=Q_\gamma$ 代入支撑式，利用 $H(Q_\gamma)=0$，
$$
H(u)\le\frac1\tau\langle x-u,u-Q_\gamma\rangle-\frac\kappa2\|u-Q_\gamma\|^2
\le\frac{\|x-u\|^2}{2\kappa\tau^2},
$$
最后是 Cauchy–Schwarz 与标量配方（将 $d\|x-u\|/\tau-\kappa d^2/2$ 对 $d\ge0$ 取最大值）。由此两式合并，
$$
H(x)\ge H(u)+(1/\tau+\kappa/2)2\kappa\tau^2H(u)
=(1+\kappa\tau)^2 H(u).
$$
所以有限熵初值的迭代有
$$
H(\mu^k\mid\gamma)\le(1+\kappa\tau)^{-2k}H(\mu^0\mid\gamma).
$$
同时，每一步 $W_2(\mu^{k+1},\mu^k)$ 提供一个后验熵上界（已知 $\kappa$ 与 $\tau$），$\|u-Q_\gamma\|$ 亦可用收缩性质直接估计：由三角不等式与 $J_\tau Q_\gamma=Q_\gamma$，
$$
\|u-Q_\gamma\|\le\frac{\|x-u\|+\|u-Q_\gamma\|}{1+\kappa\tau},
\qquad
\|u-Q_\gamma\|\le\frac{\|x-u\|}{\kappa\tau}.
$$
这和上一章的运输-熵下界结合所得距离量级一致。上述是数学上的精确最小化步证书；若实际程序只近似解变分优化问题，应另计入误差，不能未经分析使用精确步差的后验保证。

## 102.5 累积步长预算与时间紧性

无论 $\kappa$ 符号如何，只要步存在，直接比较最小化目标在 $x^{k+1}$ 与 $x^k$ 的值，且初始熵有限，则
$$
H(x^{k+1})+\frac1{2\tau}\|x^{k+1}-x^k\|^2\le H(x^k).
$$
求和与非负熵给任意 $m>n\ge0$ 的预算
$$
\sum_{k=n}^{m-1}\|x^{k+1}-x^k\|^2\le2\tau H(x^n)\le 2\tau H(x^0).
$$
Cauchy–Schwarz 化为距离时间估计
$$
\|x^m-x^n\|^2\le(m-n)\sum_{k=n}^{m-1}\|x^{k+1}-x^k\|^2
\le2(m-n)\tau H(x^0).
$$
若在每两个离散时刻间用分位线性插值 $X_\tau(t)$，它绝对连续且速度在网格段上为 $(x^{k+1}-x^k)/\tau$。对所有网格段相加得整体 $\int_0^\infty\|\partial_t X_\tau\|^2dt\le2H(x^0)$；从而任意 $0\le s<t$（包括部分网格段）都有
$$
\|X_\tau(t)-X_\tau(s)\|\le\sqrt{2H(x^0)}\,|t-s|^{1/2}.
$$
若固定有限时间区间且令 $\tau_j\downarrow0$，$\mathcal K$ 是紧区间概率通过分位等距形成的紧度量集，因而 $\{X_{\tau_j}\}$ 的值域相对紧。由上述一致连续模与紧值域的 Arzelà–Ascoli，可提取一致收敛子列；例如先在有理时间上对紧集进行对角抽取，再以连续模提升到全时段一致收敛。分段常值插值与线性插值在同段的距离不超过 $\sqrt{2\tau H(x^0)}$，也趋零。这提供了离散变分法趋向连续时间概率曲线的严格紧性步骤；进一步辨识极限的连续 EVI、证明耗散的极限等式及其偏微分方程意义，还需要不等式传递与正则性论证，本章不预先宣称完成。

## 习题

<div data-mb-exercise="ch102-ex01">

利用概率紧性、下半连续和分位强凸性证明 JKO 步存在唯一，包括当前概率熵无穷的情形。

</div>
<div data-mb-exercise="ch102-ex02">

从单侧线性分位插值推导强凸支撑式及离散 EVI，不假设熵可微。

</div>
<div data-mb-exercise="ch102-ex03">

证明 JKO 映射的 Lipschitz 因子以及迭代到平衡的距离率。

</div>
<div data-mb-exercise="ch102-ex04">

当 $\kappa>0$ 时推导后验熵证书、后验距离证书及熵的 $(1+\kappa\tau)^{-2k}$ 衰减率。

</div>
<div data-mb-exercise="ch102-ex05">

证明任意有限熵初值的累积步长预算、线性插值的统一时间连续模及在紧时间区间上的子列一致收敛。

</div>

[本章习题解答](SOLUTIONS.md#第一百零二章)
