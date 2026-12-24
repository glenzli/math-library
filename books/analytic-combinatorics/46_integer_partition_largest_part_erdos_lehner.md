# 第四十六章　整数分拆的最大部件：从独立删尾到 Erdős–Lehner 极限

在 Boltzmann 模型中，各种大小出现与否相互独立，所以「最大部件不超过某个阈值」只是一个无穷乘积。若转到真正的均匀 $n$ 分拆，独立性不再成立，不能直接把乘积当答案。好在临界阈值以上的部件虽决定极值，却只消耗比总和标准差小得多的质量。删除这一截尾部，低频特征函数只受很小影响，而负责压制远频率的一整段部件还完好无损。于是截尾前后恰好命中 $n$ 的概率几乎相同，可以把这个独立乘积传给均匀分拆。

## 46.1 极值的独立乘积

沿用[几何占位模型](40_integer_partition_boltzmann_geometric_occupancies.md)，$q=\mathrm e^{-t}$，令 $X_j$ 是大小 $j$ 的重数，$S=\sum jX_j$，最大部件记为 $L$。令

$$
 R_t=\log(1/t),\qquad m=m_t(y)=\left\lfloor\frac{R_t+y}{t}\right\rfloor
$$

其中 $y$ 是固定实数。无条件下，$\Pr_t(L\le m)=\prod_{j>m}(1-q^j)$。此时 $q^{m+1}=t\mathrm e^{-y}(1+O(t))$，因此

$$
 \sum_{j>m}q^j=\frac{q^{m+1}}{1-q}\longrightarrow\mathrm e^{-y},
 \qquad
 \sum_{j>m}q^{2j}=O(t).
$$

由于最大的 $q^j$ 也是 $O(t)$，取对数后一次项给 $-\mathrm e^{-y}$，余项被二次和控制而趋零。故无条件分布趋于 $\exp(-\mathrm e^{-y})$。这个中心产生于把「预期超过门槛的部件数」保持在一阶量级，而非来自典型部件本身有这么大。

## 46.2 截尾不会改写局部首项

分解 $S=S_{\le m}+T_m$，其中 $S_{\le m}=\sum_{j\le m}jX_j$、$T_m=\sum_{j>m}jX_j$，二者独立。几何均值给

$$
 \mathbb E_t T_m=\sum_{j>m}\frac{j q^j}{1-q^j}
       =O(t^{-1}R_t).
$$

这是因为 $1-q^j$ 在尾部统一大于某个正数，而 $\sum_{j>m}j q^j=\frac{q^{m+1}}{1-q}(m+1+\frac{q}{1-q})$。于是对固定 $z$，在 $u=z t^{3/2}$ 处，$|\mathbb E\exp(iuT_m)-1|\le |u|\mathbb E T_m\to0$。由独立性，截尾前后的特征函数在这个中央尺度有相同极限（比较时可用同一个中心 $\mu(t)=\mathbb E S$）。

[前面的局部极限](43_partition_local_limit_and_hardy_ramanujan_asymptotic.md)在远频率的估计只需使用 $[1/t,2/t]$ 内的一段连续部件大小。由于 $m t=R_t+y+O(t)\to\infty$，这些因子都还在 $S_{\le m}$ 中。因此原来的小角高斯支配和远频率指数衰减完全保留。重复 Fourier 反演可得：

**引理（截尾局部极限）。** 固定 $y$，若整数 $k=k_t$ 满足 $(k-\mu(t))t^{3/2}\to z_0$，则

$$
 t^{-3/2}\Pr_t(S_{\le m_t(y)}=k)
 \longrightarrow \frac1{2\sqrt{\pi A}}\exp(-z_0^2/(4A)),
 \qquad A=\pi^2/6.
$$

同一个模长界还给 $\sup_k\Pr_t(S_{\le m_t(y)}=k)=O(t^{3/2})$：反演时取绝对值，中心的高斯积分是这个量级，外部指数小。此引理特意仍以完整总和的 $\mu(t)$ 为中心；丢掉尾部造成的偏差已经吸收进 $t^{3/2}\mathbb E T_m\to0$，无需重新找鞍点。

## 46.3 条件化后的极值

**定理（Erdős–Lehner 极限）。** 令 $L_n$ 为均匀 $n$ 分拆的最大部件，取 $t=\sqrt{A/n}$。则

$$
 \Pr(tL_n-\log(1/t)\le y)\longrightarrow\exp(-\mathrm e^{-y})
 \qquad(y\in\mathbb R).
$$

同一结论也适用于总部件数。

**证明。** 对 $m=m_t(y)$，无条件事件 $L\le m$ 恰为 $T_m=0$。由独立性，

$$
 \Pr_t(L\le m\mid S=n)
 =\Pr_t(T_m=0)\,
    \frac{\Pr_t(S_{\le m}=n)}{\Pr_t(S=n)}.
$$

因 $\mu(t)=A/t^2+O(t^{-1})$，$(n-\mu(t))t^{3/2}\to0$；两个局部极限便给出比值趋一。第一因子已算出 Gumbel 函数，而给定总和的分拆均匀，故得 $L_n$ 的结论。对 Ferrers 图作转置，会互换最长一行长度和行数，因而最大部件和部件数在均匀分拆下有完全相同的边际分布。

这也解释为何这里没有[集合分拆最大块](39_partition_largest_block_lattice_extremes.md)的固定晶格相位：整数分拆的极值尺度是 $1/t$，移动一个整数在归一化后只动了 $t\to0$，不足以产生离散相位。

## 习题

<div data-mb-exercise="ch46-ex01">

在 $m=m_t(y)$ 时，由几何级数求 $\sum_{j>m}q^j$ 与 $\sum_{j>m}q^{2j}$，并用它们直接控制 $\log\Pr_t(L\le m)$ 的误差。

</div>

<div data-mb-exercise="ch46-ex02">

将 $j$ 写成 $m+1+\ell$，推导 $\sum_{j>m}j q^j$ 的公式，并证明 $t^{3/2}\mathbb E_t T_m\to0$。

</div>

<div data-mb-exercise="ch46-ex03">

证明同一个门槛下 $\operatorname{Var}_t T_m=O(t^{-2}(\log(1/t))^2)$。与完整总和的方差 $v(t)\sim2A/t^3$ 比较。

</div>

<div data-mb-exercise="ch46-ex04">

用 Gumbel 极限证明 $L_n/(\sqrt n\log n)$ 依概率收敛，求其常数。

</div>

<div data-mb-exercise="ch46-ex05">

把分拆 $(4,3,1)$ 的 Ferrers 图作转置，写出转置后的分拆，用此例解释最长部件与总部件数的分布为何相同，却没有说二者在同一分拆中独立。

</div>
