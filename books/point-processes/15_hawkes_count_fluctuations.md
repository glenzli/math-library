# 第十五章　读数窗口拉长后，计数还能按平方根计算吗

把一个计数窗口延长一倍，平均到达数会延长一倍，标准差却不必按同一个倍数增长。对成串到达，短窗口常把一串的中间切开，让同一簇的两部分跑进两个格子。若窗口越来越长，这些边界损失究竟何时可忽略？本章不要求等待很久的后继具有有限平均延迟，而是沿时间轴平移整簇，精确计算一对簇内点能同时落进窗口的长度。这条长度公式给出方差，也能用于检查长窗口的正态近似。

## 15.1 把每一对簇内点沿时间轴滑过窗口

继续沿用[第十三章](13_subcritical_hawkes_clusters.md)的参数 $\nu,m,\bar\lambda$ 与簇 $\mathcal C$，记 $J=|\mathcal C|$、$N_T=N((0,T])$。根在 $s$ 的一簇对该窗口贡献
$$
M_T(s,\mathcal C)=\sum_{u\in\mathcal C}\mathbf1_{\{s+u\in(0,T]\}}.
$$

**命题 15.1（长窗方差）。** $\mathbb E N_T=\bar\lambda T$，且
$$
\operatorname{Var}(N_T)
=\nu\,\mathbb E\sum_{u,v\in\mathcal C}(T-|u-v|)_+,\qquad
\frac{\operatorname{Var}(N_T)}{T}
\longrightarrow \sigma^2=\frac{\nu}{(1-m)^3}.
\tag{15.1}
$$

**证明。** 对一个簇，每个点贡献的根位置集合长度为 $T$，所以 $\int M_T\,ds=TJ$。用泊松标记的期望求和得第一式。补偿泊松积分的方差为 $\nu\int\mathbb E M_T^2ds$。展开平方，固定簇内有序点对 $(u,v)$，两个允许的根区间相交长度为 $(T-|u-v|)_+$，得到方差式。除以 $T$ 后，每对的系数趋向 $1$ 且不超过 $1$，总和由可积的 $J^2$ 支配，所以极限为 $\nu\mathbb E J^2=\nu/(1-m)^3$。 $\square$

每个点对终究会被包含在足够长的窗口中，不需要要求 $|u-v|$ 本身的期望有限。相对 Poisson 模型的长窗方差膨胀因子是 $\sigma^2/\bar\lambda=(1-m)^{-2}$；它可以很大，即使把两个模型的平均到达率调到完全一样。

## 15.2 补偿泊松积分的二阶展开

**定理 15.2（长窗计数的中心极限定理）。**
$$
\frac{N_T-\bar\lambda T}{\sqrt T}\ \Rightarrow\ N(0,\sigma^2)
\qquad (T\to\infty),
\quad \sigma^2=\frac{\nu}{(1-m)^3}.
\tag{15.2}
$$

**证明。** 令 $\Pi(ds,dC)$ 是标记泊松根过程，其强度为 $\nu\,ds\,\mathbb P_{\mathcal C}(dC)$。对一个确定窗口，可能产生非零贡献的标记根集合的强度不超过 $\nu\int\mathbb E M_T\,ds=\bar\lambda T$。在这个集合上用[泊松指数公式](06_poisson_laplace_functional_and_integrals.md)的特征函数形式（对有限强度可先按泊松个数条件化），可写中心化变量的特征函数为
$$
\exp\!\left[\nu\int_\mathbb R\mathbb E\left(
e^{i\theta M_T/\sqrt T}-1-\frac{i\theta M_T}{\sqrt T}\right)ds\right].
$$
对实 $y$，$|e^{iy}-1-iy+y^2/2|\le C y^2\min(|y|,1)$，分别在 $|y|\le1$ 用 Taylor 余项、其余用三角不等式。又 $0\le M_T\le J$，$\int M_T^2ds\le TJ^2$。故固定 $\theta$ 时，指数中的余项绝对值至多
$$
C\nu\theta^2\,\mathbb E\!\left[J^2\min\left(\frac{|\theta|J}{\sqrt T},1\right)\right]\longrightarrow0.
$$
最后一步使用支配收敛，只需要 $\mathbb E J^2<\infty$。主二阶项是 $-\theta^2\operatorname{Var}(N_T)/(2T)$，由命题 15.1 取极限得 $-\theta^2\sigma^2/2$。特征函数的连续性定理给出式（15.2）。 $\square$

## 15.3 两个相邻长窗为什么在极限中不再一起抖动

**推论 15.3（有限个长窗的联合正态极限）。** 对有限个两两不相交的有界区间 $I_j=(a_j,b_j]$（允许相邻），计数 $N(TI_j)$ 各自减去 $\bar\lambda T|I_j|$ 后除以 $\sqrt T$，其联合弱极限为相互独立的零均值正态，方差分别为 $\sigma^2|I_j|$。

**证明。** 固定一簇，为窗口 $TI_j$ 定义贡献 $M_{T,j}$。除以 $T$ 后，两个窗口的交叠积分可以逐点对写为
$$
\frac1T\int M_{T,j}(s,C)M_{T,k}(s,C)\,ds
=\sum_{u,v\in C}\big|(I_j-u/T)\cap(I_k-v/T)\big|.
$$
固定簇内时刻，交叠长度趋向 $|I_j\cap I_k|$，以 $J^2\min(|I_j|,|I_k|)$ 控制。故中心化块计数的协方差除以 $T$ 趋于 $\sigma^2|I_j|$ 当 $j=k$，否则为零。再对任意实系数的线性组合使用定理 15.2 的特征函数论证：如 $A$ 是系数绝对值的最大值，则 $|\sum_j c_jM_{T,j}|\le A J$，其平方的积分至多 $A^2TJ^2\sum_j|I_j|$，所以已有的余项支配不变。Cramér–Wold 判据得联合正态；极限协方差矩阵对角，故极限各项独立。 $\square$

这并不说原始相邻窗口独立，也不直接证明任何插值过程的整条路径收敛；它只处理指定的有限个窗口。小的有限窗仍可能因同簇点对跨越边界而显著相关。

## 习题

<div data-mb-exercise="ch15-ex01">

**练习 15.1。** 若 $\nu=2,m=1/2$，求 $N_T$ 的平均、长窗方差除以 $T$ 的极限，以及相对等均值 Poisson 计数的方差膨胀。

</div>

<div data-mb-exercise="ch15-ex02">

**练习 15.2。** 借指数核的协方差测度（式 14.3），对于任意 $T$ 计算 $\operatorname{Var}(N_T)$ 的显式值。取 $T\to\infty$ 核对式（15.1），并写出方差相对于线性主项的常数差。

</div>

<div data-mb-exercise="ch15-ex03">

**练习 15.3。** 令 $g(t)=m\alpha(1+t)^{-1-\alpha}$ 对 $t>0$ 成立，$0<m<1,0<\alpha<1$。证明直接后继的条件延迟分布无有限均值，仍能给出式（15.2）的中心和方差极限。指出哪一步避开了对延迟取一阶矩的要求。

</div>

<div data-mb-exercise="ch15-ex04">

**练习 15.4。** 用方差式证明 $N_T/T\to\bar\lambda$ 依 $L^2$。再对每个固定 $r>1$ 考察 $T=r^n$，并用计数的单调性和一列 $r\downarrow1$ 把结论推广为任意实数 $T\to\infty$ 的几乎必然收敛。

</div>

<div data-mb-exercise="ch15-ex05">

**练习 15.5。** 从相邻的两个窗口 $(0,T]$、$(T,2T]$ 中读到的计数分别为 $N_1,N_2$。用推论 15.3 求 $(N_2-N_1)/\sqrt T$ 的弱极限，再由同一簇的根位置交叠公式解释为什么不应把有限 $T$ 下的两个读数当成独立。

</div>
