# 第十一章　只做随机选中的一层，怎样估计无限层的总和

模拟精度越高，单次计算越慢。按[第八章](08_multilevel_cost_allocation.md)把各层差加起来，可以用许多便宜的粗层样本和少量细层样本，但只做到固定的最后一层仍会留下一点离散化偏差。这里改问：能否每次只实际计算有限一层，却让估计量的期望精确等于无限层的目标？关键是决定怎样抽层，以及这一决定对方差和计算量各收取多少代价。

## 11.1 一次抽层，保留完整的期望

令 $\Delta_0=Y_0$，对 $\ell\ge1$，在第 $\ell$ 层模拟一对有正确边缘分布的 $(Y_\ell,Y_{\ell-1})$，并令 $\Delta_\ell=Y_\ell-Y_{\ell-1}$。同一对之间可相关；这是耦合降低差值方差的地方。假设
$$
\mu=\lim_{m\to\infty}\mathbb EY_m,\qquad
\sum_{\ell\ge0}\mathbb E|\Delta_\ell|<\infty .
$$
选择整数随机层 $L$，$\Pr(L=\ell)=p_\ell>0$、$\sum_\ell p_\ell=1$。给定抽到的层，用不依赖抽层选择的随机源模拟正确的 $\Delta_L$；不必生成其他层。记 $v_\ell=\mathbb E\Delta_\ell^2$，$c_\ell$ 是此层差值的条件平均成本。

**定理 11.1（随机单层估计）。** 令 $Z=\Delta_L/p_L$，则 $\mathbb EZ=\mu$，且
$$
\mathbb EZ^2=\sum_{\ell\ge0}\frac{v_\ell}{p_\ell},\qquad
\mathbb E[\text{成本}]=\sum_{\ell\ge0}p_\ell c_\ell.
$$
两个非负级数允许分别为无穷。

**证明。** 对绝对值条件求期望，得到 $\mathbb E|Z|=\sum_\ell\mathbb E|\Delta_\ell|<\infty$，因此可按层加总带符号的期望。每层的 $p_\ell$ 正好消去，剩下 $\sum_\ell\mathbb E\Delta_\ell$；前 $m+1$ 项依边缘相减恰为 $\mathbb EY_m$，所以它的和等于 $\mu$。对平方和成本按层取期望，因非负可将级数直接相加。 $\square$

注意 $v_\ell$ 是第二矩，不是方差。带偏移的差值即使每层没有模拟噪声，随机抽取不同层仍可引入误差。无偏也不自动表示估计量稳定，必须另行看两条级数是否收敛。

## 11.2 平衡一层不常抽与这一层太昂贵

对所有活跃层假设 $v_\ell>0$、$c_\ell\ge c_*>0$；恒为零的层可以预先删除。Cauchy–Schwarz 给
$$
\Big(\sum_\ell v_\ell/p_\ell\Big)\Big(\sum_\ell c_\ell p_\ell\Big)
\ge\Big(\sum_\ell\sqrt{v_\ell c_\ell}\Big)^2.
$$
若右边的和有限，则 $p_\ell\propto\sqrt{v_\ell/c_\ell}$ 可归一化（归一化的和至多 $\sum_\ell\sqrt{v_\ell c_\ell}/c_*$），并且让两列等比例，故两条级数都有限而且取等。这个结论优化的是**第二矩乘平均成本**，不是方差乘平均成本；后二者相差 $\mu^2$ 乘平均成本，若目标均值不为零，最优方案不必一样。

若 $v_\ell\le C_1 2^{-\beta\ell}$、$c_\ell\le C_2 2^{\gamma\ell}$，且 $\beta>\gamma\ge0$，可用 $p_\ell\propto 2^{-r\ell}$，其中 $\gamma<r<\beta$。第二矩总和按 $2^{-(\beta-r)\ell}$ 受控，成本按 $2^{-(r-\gamma)\ell}$ 受控，且 $\sum\mathbb E|\Delta_\ell|\le\sum\sqrt{v_\ell}<\infty$。若同时有同阶的正下界而 $\beta\le\gamma$，每层 $\sqrt{v_\ell c_\ell}$ 不会快到可和，前一个乘积界就排除两项同时有限。只有各层的上界，不足以推出这一不可能结论。

随机化层来去偏的经典结果见 [Rhee 与 Glynn](https://doi.org/10.1287/opre.2015.1404)。本章用的是抽单层差，不是每次算完一条共同路径后忘掉尾部；后者有不同的二阶交叉项。

## 习题

[查看本章题解](SOLUTIONS.md#第十一章)

<div data-mb-exercise="ch11-ex01">

**练习 11.1。** 只有两层非零，$\Delta_0=\Delta_1=1$ 是确定值，成本分别为 $1,9$。求最小化第二矩乘平均成本的抽层概率，计算相应乘积。若改为两层各以一半概率抽取，实际方差如何？比较两个目标。

</div>

<div data-mb-exercise="ch11-ex02">

**练习 11.2。** 若 $v_\ell=2^{-3\ell}$、$c_\ell=2^\ell$，取 $p_\ell=(1-2^{-2})2^{-2\ell}$。求第二矩、平均成本及乘积，并核对平方根分配给出相同概率。

</div>

<div data-mb-exercise="ch11-ex03">

**练习 11.3。** 若 $\Delta_\ell=(-1)^\ell 2^{-\ell}$ 确定，取 $p_\ell=(1/2)2^{-\ell}$，求随机单层输出的两个可能值、均值和第二矩。为什么估计值可以为负？

</div>

<div data-mb-exercise="ch11-ex04">

**练习 11.4。** 若 $v_\ell=2^{-\ell}$、$c_\ell=2^\ell$，严格证明不存在使第二矩和成本都有限的正抽层概率。为何只知道 $v_\ell\le 2^{-\ell}$、$c_\ell\le 2^\ell$ 时不能原样断言不可能？

</div>

<div data-mb-exercise="ch11-ex05">

**练习 11.5。** 若某层 $\Delta_\ell$ 以各半概率取 $-2,2$，另一设计把它换成恒为零的差值，二者的平均层差相同。在其他层和抽层概率都不变时，原输出和新输出的总体方差差多少？是否可以只用层差的平均值估量去偏方案的稳定性？

</div>
