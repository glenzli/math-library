# 第一百章 SARAH 递归梯度、条件鞅差误差与周期收敛

SVRG 和 SAGA 都使用控制变量构造条件无偏梯度。另一条重要路线是递归更新梯度估计：每一步计算当前位置与上一位置的同一个分量梯度之差，累积到旧估计之上。这种 SARAH 估计通常不再条件无偏，但其误差过程具有可控的鞅差增量。本章证明递归误差的精确平方恒等式、梯度估计的能量预算以及强凸有限和优化的周期梯度范数收敛。

## 100.1 周期递归与条件偏差

仍设 $F(x)=n^{-1}\sum_i f_i(x)$，所有 $f_i$ 凸且梯度统一 $L$-Lipschitz，$F$ 为 $\mu>0$ 强凸，最小点 $x_*$。从一个周期快照 $y$ 出发，设
$$
x_0=y,\quad v_0=\nabla F(x_0),\quad x_1=x_0-\eta v_0 .
$$
对 $k=1,\dots,m-1$，给定此前历史，$x_{k-1},x_k,v_{k-1}$ 已知，抽取条件均匀的索引 $i_k$，计算
$$
v_k=v_{k-1}+\nabla f_{i_k}(x_k)-\nabla f_{i_k}(x_{k-1}),\qquad
x_{k+1}=x_k-\eta v_k.
$$
写 $g_k=\nabla F(x_k)$、误差 $e_k=v_k-g_k$，令 $\mathcal F_{k-1}$ 是抽取 $i_k$ 前的历史（包括 $x_k$），则
$$
\mathbb E[v_k\mid\mathcal F_{k-1}]
=v_{k-1}+g_k-g_{k-1}=g_k+e_{k-1}.
$$
所以条件偏差恰为此前的估计误差，而非普遍为零。若用独立样本重新计算两个差分梯度，将失去本章使用的同一分量的 Lipschitz 差控制；这里必须同一个 $i_k$ 用于两个位置。

## 100.2 误差二阶矩的鞅差恒等式

令 $\delta_k=v_k-v_{k-1}$、$\Delta g_k=g_k-g_{k-1}$。由算法 $\mathbb E[\delta_k\mid\mathcal F_{k-1}]=\Delta g_k$，且
$$
e_k=e_{k-1}+\delta_k-\Delta g_k.
$$
$e_{k-1}$ 在条件下固定，交叉项条件期望为零；于是
$$
\mathbb E\big[\|e_k\|^2\mid\mathcal F_{k-1}\big]
=\|e_{k-1}\|^2+\mathbb E[\|\delta_k\|^2\mid\mathcal F_{k-1}]-\|\Delta g_k\|^2.
$$
从 $e_0=0$ 出发，依次取期望并累加，得
$$
\boxed{
\mathbb E\|e_k\|^2
=\sum_{j=1}^k\big(\mathbb E\|\delta_j\|^2-\mathbb E\|\Delta g_j\|^2\big).
}
$$
这里可以把所有期望理解为给定周期起点 $y$ 的条件期望。每个差的期望非负（条件 Jensen），所以本周期中误差平方期望通常不断累积。我们不能从误差均值为零推出更新本身是无偏梯度步；真正需要的是对这个累积量的精确上界。

## 100.3 梯度估计能量的递减预算

对于凸、$L$ 光滑的 $f_i$，第98章梯度差界分别以 $(x,z)$ 和 $(z,x)$ 应用、相加并除二得到
$$
\|\nabla f_i(x)-\nabla f_i(z)\|^2
\le L\langle\nabla f_i(x)-\nabla f_i(z),x-z\rangle.
$$
这常称为梯度的余强单调性。应用于 $x=x_k,z=x_{k-1}$，由 $x_k-x_{k-1}=-\eta v_{k-1}$，得
$$
\|\delta_k\|^2\le-\eta L\langle\delta_k,v_{k-1}\rangle .
$$
展开更新后的估计范数，
$$
\|v_k\|^2=\|v_{k-1}\|^2+2\langle v_{k-1},\delta_k\rangle+\|\delta_k\|^2
\le\|v_{k-1}\|^2-\left(\frac2{\eta L}-1\right)\|\delta_k\|^2 .
$$
这是对实际每一步成立的非增估计范数界（若 $0<\eta<2/L$），而不是对条件均值的替代；它由分量的凸与光滑性质直接得到。

从 $j=1$ 到 $k$ 求和后取期望，
$$
\sum_{j=1}^k\mathbb E\|\delta_j\|^2\le
\frac{\eta L}{2-\eta L}\left(\|v_0\|^2-\mathbb E\|v_k\|^2\right).
$$
结合上一节精确误差恒等式并舍去非负的 $\sum\mathbb E\|\Delta g_j\|^2$，得到
$$
\boxed{
\mathbb E\|e_k\|^2\le
\frac{\eta L}{2-\eta L}\left(\|g_0\|^2-\mathbb E\|v_k\|^2\right)
\le\frac{\eta L}{2-\eta L}\|g_0\|^2.
}
$$
所以误差虽在单个周期中随递推累积，却被初始完整梯度能量所控制。随着周期初值优化，初始完整梯度变小，相应误差预算也缩小。

## 100.4 周期梯度平方收敛率

总目标为 $L$ 光滑，沿 $x_{k+1}=x_k-\eta v_k$ 有
$$
F(x_{k+1})\le F(x_k)-\eta\langle g_k,v_k\rangle+\frac{L\eta^2}2\|v_k\|^2.
$$
代入 $2\langle g,v\rangle=\|g\|^2+\|v\|^2-\|v-g\|^2$，得
$$
F(x_{k+1})\le F(x_k)-\tfrac\eta2\|g_k\|^2
-\tfrac\eta2(1-L\eta)\|v_k\|^2+\tfrac\eta2\|e_k\|^2 .
$$
这里完全没有使用条件无偏性。设 $0<\eta\le1/L$，丢去非正估计范数项，从 $k=0$ 到 $m-1$ 求和、取期望并以 $F_*$ 下界最终目标，得到
$$
\frac1m\sum_{k=0}^{m-1}\mathbb E\|g_k\|^2
\le\frac{2}{\eta m}(F(y)-F_*)+\frac1m\sum_{k=0}^{m-1}\mathbb E\|e_k\|^2 .
$$
将 100.3 的界用于第二项，并由强凸梯度误差界 $F(y)-F_*\le\|\nabla F(y)\|^2/(2\mu)$，可得
$$
\frac1m\sum_{k=0}^{m-1}\mathbb E\|\nabla F(x_k)\|^2
\le \rho\|\nabla F(y)\|^2,\qquad
\rho=\frac1{\mu\eta m}+\frac{\eta L}{2-\eta L}.
$$

若在周期结束之后，独立于内部迭代的索引随机性、均匀抽取 $j\in\{0,\dots,m-1\}$，令下一快照 $y^+=x_j$，则上式正给
$$
\mathbb E[\|\nabla F(y^+)\|^2\mid y]\le\rho\|\nabla F(y)\|^2 .
$$
这里新快照随机取一项，而不是对位置取平均；一般非线性 $F$ 的 $\|\nabla F\|^2$ 不一定凸，所以不能直接利用 Jensen 换成平均位置。同样不能直接选择最后迭代，除非有额外最后点的保证。

取 $\eta=1/(2L)$，$m\ge6L/\mu$，则第一项不超过 $1/3$，第二项恰为 $1/3$，故 $\rho\le2/3$。反复周期，得到
$$
\mathbb E\|\nabla F(y_s)\|^2\le (2/3)^s\|\nabla F(y_0)\|^2.
$$
由强凸梯度误差界 $\mathbb E[F(y_s)-F_*]\le\mathbb E\|\nabla F(y_s)\|^2/(2\mu)$，得到相同几何阶。还由强凸性 $\|\nabla F(y_s)\|\ge\mu\|y_s-x_*\|$（对最小点与当前点的两条强凸不等式相加），可对距离平方同时控制。通过 Markov 和 Borel–Cantelli 对梯度平方非负序列的可和期望，证明 $\nabla F(y_s)\to0$ 从而 $y_s\to x_*$ 几乎处处。

## 100.5 计算成本及三种方法的不同保证

每周期 $v_0$ 需要 $n$ 次分量梯度评价；之后 $m-1$ 次递归梯度更新各需同一个分量在两个位置的梯度，共 $2(m-1)$ 次。选 $m=\lceil6L/\mu\rceil$，若要求快照梯度平方的期望降到 $\epsilon\in(0,\|\nabla F(y_0)\|^2)$，足够周期数
$$
s\ge\left\lceil\frac{\log(\|\nabla F(y_0)\|^2/\epsilon)}{\log(3/2)}\right\rceil .
$$
所以评价复杂度为 $O((n+L/\mu)(1+\log(\|\nabla F(y_0)\|^2/\epsilon)))$。快照完整梯度在算法中实际计算得到，因此理论初始量可直接获得。若误差要求针对目标函数值，则用 $\epsilon=2\mu\epsilon_H$ 转成目标差阈值。

SAGA（第99章）在每步维护整个梯度表，以表误差参与联合势函数；SVRG（第98章）在一个周期内固定快照，用控制变量保持每步条件无偏；SARAH 则递归累积差分，其条件偏差一般不零，本章证明周期梯度范数率。三个方法的评价数阶类似，但其状态、内存和收敛证明不同，不能把 SVRG 的目标平均或 SAGA 的每步势函数结论直接贴到 SARAH 上。尤其本章的收敛保证对应明确的周期随机快照方案；针对更复杂的可变步长、重要性抽样和末次更新变体，需要重新核对误差累计。

## 习题

<div data-mb-exercise="ch100-ex01">

证明 SARAH 估计量的条件偏差公式及鞅差误差的精确二阶矩累计式。

</div>
<div data-mb-exercise="ch100-ex02">

从凸光滑梯度差界证明余强单调性，再推导每步估计范数下降及周期误差预算。

</div>
<div data-mb-exercise="ch100-ex03">

从总目标光滑上界严格推出梯度平方和估计，说明其中为何不需要估计量无偏。

</div>
<div data-mb-exercise="ch100-ex04">

证明随机快照的几何梯度平方率、具体参数 $2/3$ 因子、目标收敛及快照几乎处处收敛。

</div>
<div data-mb-exercise="ch100-ex05">

计算单周期与总梯度评价预算，解释为何该证明不能直接把随机快照替换成平均位置或末次位置。

</div>

[本章习题解答](SOLUTIONS.md#第一百章)
