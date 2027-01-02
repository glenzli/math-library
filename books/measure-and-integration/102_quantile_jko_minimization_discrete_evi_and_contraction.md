# 第一百零二章　JKO 变分离散化、离散 EVI 与相对熵衰减

上一章已证明紧区间上扩展值相对熵的下半连续性及位移凸性。本章利用 Jordan–Kinderlehrer–Otto（JKO）变分时间离散方法定义相对熵的离散梯度流，无须假定初始概率测度具有密度。首先证明单步变分问题的存在唯一性及离散演化变分不等式，再建立离散轨道的稳定性、正曲率情形下的熵指数衰减及时间紧性。连续时间弱解的存在与辨识需进一步论证。

## 102.1 分位数 Hilbert 空间中的 JKO 最小化问题

沿用 $I=[a,b]$、参考概率测度 $\gamma$、$V''\ge\kappa$。定义时间步长 $\tau>0$，假设 $1+\kappa\tau>0$。对给定当前概率测度 $\mu$，定义下一步
$$
\mu^+=\arg\min_{\nu\in\mathcal P(I)}
\left\{H(\nu\mid\gamma)+\frac1{2\tau}W_2^2(\nu,\mu)\right\}.
$$
平方距离惩罚项限制下一步与当前测度之间的移动距离。由于各分位数函数均非减且值域位于紧区间，Helly 选择定理给出任意序列的一个在极限单调函数的连续点逐点收敛的子列，极限函数非减、取值于 $I$，其间断点至多可数；将单位区间 Lebesgue 测度通过该函数推前所得测度的分位数函数与之几乎处处相同，故由支配收敛定理，该子列在 $L^2$ 中收敛到一个容许的分位数函数。因此紧区间概率测度空间关于 W₂ 距离为紧空间；上一章熵下半连续，且 $W_2$ 在此弱收敛拓扑连续，最小化序列有收敛子列并由下半连续性得到最小值。比较 $\nu=\gamma$ 使目标有限，故 $\mu^+$ 具有有限相对熵，即使 $\mu$ 不具有有限相对熵，存在性仍成立。

为证明唯一性，利用分位数等距表示，将区间上的概率测度空间等距嵌入 $\mathcal H=L^2(0,1)$ 的闭凸集 $\mathcal K$（存在非减代表、且几乎处处值于 $I$ 的分位数函数，参见第82章）。用 $H(Q)$ 简记对应熵，当前分位数函数为 $x$，下一步的分位数函数为 $u=J_\tau x$。上一章的凸性给
$$
H((1-\lambda)Q+\lambda R)\le(1-\lambda)H(Q)+\lambda H(R)-\frac\kappa2\lambda(1-\lambda)\|Q-R\|^2.
$$
又平方距离满足
$$
\|(1-\lambda)Q+\lambda R-x\|^2
=(1-\lambda)\|Q-x\|^2+\lambda\|R-x\|^2-\lambda(1-\lambda)\|Q-R\|^2 .
$$
故最小化目标具有强凸参数 $\kappa+1/\tau>0$。若存在两个不同的极小点，中点目标严格低于最小值，矛盾。因此下一步唯一。记 $J_\tau$ 为分位数空间上的近端映射。

## 102.2 变分支撑不等式与离散 EVI

给定 $x\in\mathcal K$，令 $u=J_\tau x$。对任意 $v\in\mathcal K$ 且 $H(v)<\infty$，令 $u_\lambda=(1-\lambda)u+\lambda v$，最小化性质给
$$
0\le H(u_\lambda)-H(u)+\frac1{2\tau}(\|u_\lambda-x\|^2-\|u-x\|^2).
$$
对 $0<\lambda\le1$ 应用位移凸性及平方范数的展开公式，除以 $\lambda>0$ 并令 $\lambda\downarrow0$，得到
$$
\boxed{
H(v)\ge H(u)+\frac1\tau\langle x-u,v-u\rangle+\frac\kappa2\|v-u\|^2 .
}
$$
对 $H(v)=+\infty$ 右端有限，故不等式自动成立。注意该证明不要求熵可微或最小点落在凸集的内部；由单侧线性插值与极小性质直接得到支撑不等式。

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
利用分位数等距表示，这也就是在概率测度空间上的 Wasserstein 形式。它与第100章连续时间 EVI 相似，但多出单步距离平方对应的非负项；在未证明极限时，离散差商不能替换为时间导数。

## 102.3 JKO 映射的稳定性及距平衡测度的衰减

设 $u=J_\tau x,\widetilde u=J_\tau\widetilde x$，两个输出点均有有限熵。支撑不等式分别取 $v=\widetilde u$、$v=u$，相加消去熵差：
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
在概率测度空间上对应 $W_2$ 的同样 Lipschitz 性。若 $\kappa>0$ 收缩因子严格小于一，若 $\kappa=0$ 非扩张；当 $\kappa<0$ 但 $1+\kappa\tau>0$ 时得到可能扩张时的稳定性上界。

由于 $H(\gamma\mid\gamma)=0$ 且所有熵非负，以 $Q_\gamma$ 为当前分位数函数时目标函数在该点取零，故 $J_\tau Q_\gamma=Q_\gamma$。从任意初值 $x^0$ 迭代 $x^{k+1}=J_\tau x^k$，当 $\kappa>0$，
$$
W_2(\mu^k,\gamma)=\|x^k-Q_\gamma\|
\le(1+\kappa\tau)^{-k}W_2(\mu^0,\gamma).
$$
第一步后即具有有限相对熵，但距离稳定性自初值起成立。若 $\tau\downarrow0$ 且整数步数满足 $k\tau\to t$，上述因子趋向 $e^{-\kappa t}$，与连续时间估计一致，但不能仅据此断定离散轨道收敛至连续时间解。

## 102.4 相对熵的衰减与单步后验误差估计

设 $\kappa>0$，当前 $x$ 熵有限，$u=J_\tau x$。令 $v=x$ 代入离散 EVI，
$$
H(x)-H(u)\ge(1/\tau+\kappa/2)\|u-x\|^2 .
$$
再以 $v=Q_\gamma$ 代入支撑式，利用 $H(Q_\gamma)=0$，
$$
H(u)\le\frac1\tau\langle x-u,u-Q_\gamma\rangle-\frac\kappa2\|u-Q_\gamma\|^2
\le\frac{\|x-u\|^2}{2\kappa\tau^2},
$$
最后一步由 Cauchy–Schwarz 不等式及配方得到（将 $d\|x-u\|/\tau-\kappa d^2/2$ 对 $d\ge0$ 取最大值）。由此两式合并，
$$
H(x)\ge H(u)+(1/\tau+\kappa/2)2\kappa\tau^2H(u)
=(1+\kappa\tau)^2 H(u).
$$
所以有限熵初值的迭代有
$$
H(\mu^k\mid\gamma)\le(1+\kappa\tau)^{-2k}H(\mu^0\mid\gamma).
$$
同时，单步距离 $W_2(\mu^{k+1},\mu^k)$ 给出相应后验熵上界（已知 $\kappa$ 与 $\tau$），$\|u-Q_\gamma\|$ 亦可由 JKO 映射的收缩性估计：由三角不等式与 $J_\tau Q_\gamma=Q_\gamma$，
$$
\|u-Q_\gamma\|\le\frac{\|x-u\|+\|u-Q_\gamma\|}{1+\kappa\tau},
\qquad
\|u-Q_\gamma\|\le\frac{\|x-u\|}{\kappa\tau}.
$$
该后验距离上界也可由上一章运输-熵不等式与后验熵界推出。上述后验误差估计适用于精确变分最小化步；若仅近似求解变分问题，须另外估计近似最小化误差，不能直接应用精确步骤的后验界。

## 102.5 离散运动能量的累积估计与时间紧性

对满足上述单步存在条件的任意 $\kappa$，在初始熵有限条件下比较变分目标函数在 $x^{k+1}$ 与 $x^k$ 的值，可得
$$
H(x^{k+1})+\frac1{2\tau}\|x^{k+1}-x^k\|^2\le H(x^k).
$$
求和并利用熵非负性，得任意整数指标 $m>n\ge0$ 的累积单步距离平方界
$$
\sum_{k=n}^{m-1}\|x^{k+1}-x^k\|^2\le2\tau H(x^n)\le 2\tau H(x^0).
$$
由 Cauchy–Schwarz 不等式得到离散时间距离估计
$$
\|x^m-x^n\|^2\le(m-n)\sum_{k=n}^{m-1}\|x^{k+1}-x^k\|^2
\le2(m-n)\tau H(x^0).
$$
若在相邻离散时刻间作分位数线性插值 $X_\tau(t)$，它在每个有限时间区间上绝对连续，且速度在网格段上为 $(x^{k+1}-x^k)/\tau$。累加各时间网格区间的速度平方积分，得到全时间估计 $\int_0^\infty\|\partial_t X_\tau\|^2dt\le2H(x^0)$；从而任意 $0\le s<t$（包括部分网格段）都有
$$
\|X_\tau(t)-X_\tau(s)\|\le\sqrt{2H(x^0)}\,|t-s|^{1/2}.
$$
固定有限时间区间，取满足单步存在条件 $1+\kappa\tau_j>0$ 的步长序列 $\tau_j\downarrow0$；$\mathcal K$ 是由紧区间概率测度的分位数等距表示得到的紧度量集，因而 $\{X_{\tau_j}\}$ 的值域相对紧。由上述一致连续模与共同紧值域上的 Arzelà–Ascoli 定理，可提取一致收敛子列；例如先在有理时间上对紧集进行对角抽取，再利用统一连续模把有理时间上的收敛延拓为整个时间区间上的一致收敛。分段常值插值与线性插值在同段的距离不超过 $\sqrt{2\tau H(x^0)}$，也趋零。由此建立离散变分轨道的子列紧性；进一步辨识极限的连续 EVI、证明耗散的极限等式及其偏微分方程意义，还需要不等式传递与正则性论证，该辨识不属于本章的结论。

## 102.6 习题

<div data-mb-exercise="ch102-ex01">

利用概率紧性、下半连续和分位强凸性证明 JKO 步存在唯一，包括当前概率测度具有无穷相对熵的情形。

</div>
<div data-mb-exercise="ch102-ex02">

从单侧线性分位插值推导变分支撑不等式及离散 EVI，不假设熵可微。

</div>
<div data-mb-exercise="ch102-ex03">

证明 JKO 映射的 Lipschitz 常数上界以及迭代到平衡的距离衰减上界。

</div>
<div data-mb-exercise="ch102-ex04">

当 $\kappa>0$ 时推导后验熵误差界、后验距离误差界及熵的 $(1+\kappa\tau)^{-2k}$ 衰减率。

</div>
<div data-mb-exercise="ch102-ex05">

证明任意有限熵初值的离散运动能量的累积估计、线性插值的一致时间连续模及在紧时间区间上的子列一致收敛。

</div>

[本章习题解答](SOLUTIONS.md#第一百零二章)
