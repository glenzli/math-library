# 第九十九章 SAGA 梯度表的条件方差、联合势函数与线性收敛

第98章的 SVRG 在每个周期重新计算完整梯度，以快照作为随机差分的控制变量。另一种办法是保存每个分量最近一次计算的梯度，每步只更新被抽中的一项，而让其他梯度保持旧值。这就是 SAGA 的基本结构。本章分析这种持续更新的梯度表：现有迭代误差和表中的陈旧信息必须同时受控。我们构造一个明确的联合势函数，使收敛不需要在每个周期支付重新计算全梯度的成本。

## 99.1 算法、梯度表与条件无偏性

与第98章使用相同的有限和模型
$$
F(x)=\frac1n\sum_{i=1}^n f_i(x),
$$
假设分量 $f_i$ 凸、可微且梯度统一 $L$-Lipschitz，$L>0$；总目标 $F$ 为 $\mu$ 强凸（$\mu>0$），最小点为 $x_*$，$\nabla F(x_*)=0$。设初始 $x_0$ 已给，梯度表中的第 $i$ 项记为 $a_i^0=\nabla f_i(\phi_i^0)$，其中 $\phi_i^0$ 可全部取 $x_0$，也可取其他已知有限点。算法维护其平均 $\bar a^k=n^{-1}\sum_i a_i^k$。

在第 $k$ 步，给定历史 $\mathcal F_k$，当前位置 $x_k$、全部旧梯度表确定，随机索引 $i_k$ 的条件分布均匀于 $\{1,\ldots,n\}$。计算
$$
v_k=\nabla f_{i_k}(x_k)-a_{i_k}^k+\bar a^k,\qquad
x_{k+1}=x_k-\eta v_k.
$$
在使用旧表构造 $v_k$ 之后，将选中的一项换成当前位置的梯度，
$$
a_{i_k}^{k+1}=\nabla f_{i_k}(x_k),\quad
\phi_{i_k}^{k+1}=x_k,
$$
其余保留。平均量可通过
$$
\bar a^{k+1}=\bar a^k+\frac1n(\nabla f_{i_k}(x_k)-a_{i_k}^k)
$$
更新，所以每步只需一个新分量梯度。注意估计量必须使用更新前的表与平均，否则下面的条件无偏性不一定成立。

给定历史求和，
$$
\mathbb E[v_k\mid\mathcal F_k]
=\frac1n\sum_i(\nabla f_i(x_k)-a_i^k)+\bar a^k
=\nabla F(x_k).
$$
实际程序只需存梯度表，不必保存所有 $\phi_i$；那些采样点在证明中用来追踪表的质量。

## 99.2 表误差及二阶矩估计

记总目标差 $H(x)=F(x)-F_*$，对每个分量设
$$
D_i(z)=f_i(z)-f_i(x_*)-\langle\nabla f_i(x_*),z-x_*\rangle\ge0.
$$
如第98章所证，平均余量 $n^{-1}\sum_iD_i(x)=H(x)$，且
$$
\|\nabla f_i(z)-\nabla f_i(x_*)\|^2\le2L D_i(z).
$$
定义梯度表的势函数
$$
B_k=\frac1n\sum_i D_i(\phi_i^k)\ge0 .
$$
更新一个均匀坐标的表项（即用 $x_k$ 替换 $\phi_{i_k}^k$）使其条件期望满足精确式
$$
\mathbb E[B_{k+1}\mid\mathcal F_k]
=B_k+\frac1{n^2}\sum_i[D_i(x_k)-D_i(\phi_i^k)]
=(1-1/n)B_k+H(x_k)/n .
$$
旧信息逐步以 $1-1/n$ 的因子遗忘，不会像固定快照那样永久不变。

为控制当前估计量，令 $A_i=\nabla f_i(x_k)-\nabla f_i(x_*)$、$C_i=a_i^k-\nabla f_i(x_*)$，由于 $\frac1n\sum_i\nabla f_i(x_*)=0$，有 $\bar C=\bar a^k$，故 $v_k=A_i-(C_i-\bar C)$。条件二阶矩满足
$$
\begin{aligned}
\mathbb E_k\|v_k\|^2
&\le2\mathbb E_k\|A_i\|^2+2\mathbb E_k\|C_i-\bar C\|^2\\
&\le2\mathbb E_k\|A_i\|^2+2\mathbb E_k\|C_i\|^2\\
&\le4L[H(x_k)+B_k].
\end{aligned}
$$
第一步是二项平方的上界，第二步利用方差恒等式，最后才使用分量梯度差界。于是估计量的误差随着真实目标差和表误差共同消失；单独看当前迭代是否靠近最小点不够，因为表中可能仍保留很旧的梯度。

## 99.3 联合 Lyapunov 势函数与明确线性率

对距离平方展开，利用条件无偏和凸性，
$$
\mathbb E_k\|x_{k+1}-x_*\|^2
\le\|x_k-x_*\|^2-2\eta H(x_k)+4L\eta^2[H(x_k)+B_k].
$$

**定理。** 取 $0<\eta\le1/(12L)$，令 $c=8Ln\eta^2$、$\Psi_k=\|x_k-x_*\|^2+c B_k$，则
$$
\mathbb E_k\Psi_{k+1}\le (1-\rho)\Psi_k,\qquad
\rho=\min(\mu\eta/2,1/(2n)).
$$
从而 $\mathbb E\Psi_k\le(1-\rho)^k\Psi_0$，且 $x_k\to x_*$、$B_k\to0$ 几乎处处。

证明：将距离递推与 $c$ 倍表误差递推相加，
$$
\mathbb E_k\Psi_{k+1}\le\Psi_k-(2\eta-4L\eta^2-c/n)H(x_k)
-(c/n-4L\eta^2)B_k.
$$
代 $c=8Ln\eta^2$，第一个下降系数为 $2\eta-12L\eta^2\ge\eta$；第二个为 $4L\eta^2=c/(2n)$。故
$$
\mathbb E_k\Psi_{k+1}\le\Psi_k-\eta H(x_k)-\frac{c}{2n}B_k
\le(1-\rho)\Psi_k,
$$
其中最后一步用 $\eta H(x_k)\ge(\mu\eta/2)\|x_k-x_*\|^2$。取期望迭代得到几何上界。由 Markov，对任意 $\delta>0$，
$$
\sum_k\mathbb P(\Psi_k>\delta)
\le\delta^{-1}\Psi_0\sum_k(1-\rho)^k<\infty.
$$
Borel–Cantelli 应用于可数正阈值，给 $\Psi_k\to0$ 几乎处处；因其两部分均非负、$c>0$，两者分别趋零。证毕。这里每步 $\Psi_k$ 未必单调，但条件期望收缩已足够推出上述轨迹结论。

由于总目标也为 $L$ 光滑，且 $\nabla F(x_*)=0$，有 $H(x_k)\le L\|x_k-x_*\|^2/2$。所以
$$
\mathbb E H(x_k)\le \frac L2(1-\rho)^k\Psi_0 .
$$

## 99.4 评价成本和初始表

若初始化所有表项在 $x_0$，则 $B_0=H(x_0)$，并且需 $n$ 次分量梯度评价，同时计算平均。每一步需 $1$ 次新评价以及一次向量表项和平均的更新。取 $\eta=1/(12L)$，则 $\rho^{-1}=\max(24L/\mu,2n)$。若 $0<\epsilon<(L/2)\Psi_0$，由 $(1-\rho)^k\le e^{-\rho k}$，足够迭代
$$
k\ge \left\lceil\rho^{-1}\log\frac{L\Psi_0}{2\epsilon}\right\rceil .
$$
因此包含初始化的评价数为 $O(n+(n+L/\mu)\log^+(L\Psi_0/\epsilon))$（计整数上取整及明确常数）。其特点是不需周期性再算全梯度，但存储所有梯度向量需要 $O(nd)$ 个标量；相比之下第98章的 SVRG 可以不保存全部快照梯度，以换取每步两次而非一次分量评价。实践选择应同时考虑 $n,d$ 和每次梯度的代价、存储限制，而不是只比较收敛指数。

## 99.5 小例子：最优点仍可能移动

令 $f_1(x)=(x-1)^2/2$、$f_2(x)=(x+1)^2/2$，则总目标最小点为 $0$。如果当前位置为 $x=0$，而梯度表来自 $\phi_1=1,\phi_2=0$，旧表为 $a_1=0,a_2=1$，平均 $1/2$。两种抽样的估计分别为 $-1/2,1/2$，所以均值为零但方差为 $1/4$。下一步可能离开总目标最小点，虽然误差只来自旧表。若两条表项都已在 $x_*$ 计算，则 $a_1=-1,a_2=1,\bar a=0$，此时两种抽样的估计均为零。这说明联合势函数中的表误差不是为了让证明看起来复杂，而是算法状态中真实存在的误差分量。

## 习题

<div data-mb-exercise="ch99-ex01">

写出 SAGA 更新前后的平均梯度表公式，严格证明条件无偏性，并说明为什么估计量使用旧表。

</div>
<div data-mb-exercise="ch99-ex02">

证明分量余量定义下表误差的精确条件递推及估计量二阶矩上界。

</div>
<div data-mb-exercise="ch99-ex03">

构造 $c=8Ln\eta^2$ 的联合势函数并证明线性率，再证明几乎处处迭代和表误差收敛。

</div>
<div data-mb-exercise="ch99-ex04">

当所有初始表项在 $x_0$ 计算时，求 $\Psi_0$ 与初始梯度评价数，再推出 $O(n+(n+L/\mu)\log^+(L\Psi_0/\epsilon))$ 的总评价上界。

</div>
<div data-mb-exercise="ch99-ex05">

对第99.5节的两个二次分量核对估计量方差及更新后的表；说明为什么当前位置最优并不能单独断言算法状态达到不动点。

</div>

[本章习题解答](SOLUTIONS.md#第九十九章)
