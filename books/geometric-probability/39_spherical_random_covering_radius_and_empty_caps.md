# 第三十九章　整张单位球面最大的空帽，为什么比固定中心的最近距离多出一个对数

固定一个中心寻找最近的随机点，距离在 $N^{-1/d}$ 尺度；从所有样本点中挑最近的一对，尺度变成 $N^{-2/d}$。还有第三个几何问题：如果中心允许任意选择，在球面上找一个离已有样本最远的位置，它离最近样本会有多远？这个量是样本覆盖整个球面的最小半径，也就是最大空球冠的半径。我们用有限几何网控制所有可能中心，再用不相交球冠处理空事件的依赖，得到精确的对数主项。

## 39.1 覆盖半径与有限分离网

令 $S^d$ 为单位球面（固定 $d\ge1$），以测地距离 $d_S$ 为度量、归一化面积 $\sigma_d$ 为测度。取同一无限独立均匀样本序列 $X_1,X_2,\ldots$。前 $N$ 个点的覆盖半径定义为

$$
R_N=\max_{p\in S^d}\min_{1\le i\le N}d_S(p,X_i).
$$

由于距离连续且球面紧，最大值能达到。它也是以样本为中心的闭球冠能覆盖球面所需的最小半径。若存在一个中心的开半径 $r$ 球冠没有样本，则 $R_N\ge r$；若 $R_N>r$，必有一个这样的空冠。对固定中心及半径，闭球冠和开球冠面积相同，所以固定有限网点上的空冠事件概率不受端点约定影响。

沿用[第三十七章](37_spherical_cap_measures_and_short_chords.md)的球冠质量 $Q_d(r)$ 和常数 $a_d=\operatorname{Vol}(B_{\mathbb R^d}(1))/\operatorname{Area}(S^d)>0$，有 $Q_d(r)=a_d r^d(1+O(r^2))$。任取足够小的尺度 $\eta>0$，选球面上的极大 $\eta$ 分离集 $P_\eta$（两不同点间距至少 $\eta$，且不能再添加点）。它是 $\eta$ 网，也就是每个球面点离某网点小于 $\eta$；否则可再添加该点。半径 $\eta/2$ 的开球冠彼此不交，而半径 $\eta$ 的冠覆盖全球面。记网点数 $K_\eta$，由面积估计，

$$
\frac1{Q_d(\eta)}\le K_\eta\le\frac1{Q_d(\eta/2)}.
\tag{39.1}
$$

这种有限集确实存在：贪心依次添满足分离的点，开小冠互不相交给有限个数上界，故有限次后停止。特别 $K_\eta\asymp \eta^{-d}$，其中常数只依赖固定维数。这里同一个网既提供覆盖，也提供分离，并非将连续多个中心当成独立随机试验。

## 39.2 上界：用足够细的网发现任何大空帽

取任意 $\epsilon\in(0,1)$，设

$$
r_N^+=\left(\frac{(1+\epsilon)\log N}{a_dN}\right)^{1/d}.
$$

选固定 $\delta\in(0,1)$ 足够小，使 $(1-\delta)^d(1+\epsilon)>1$。在球面取 $\delta r_N^+$ 网。如果 $R_N>r_N^+$，有某中心 $p$ 的半径 $r_N^+$ 冠为空；最近的网点 $q$ 与 $p$ 的距离小于 $\delta r_N^+$。由三角不等式，以 $q$ 为中心、半径 $(1-\delta)r_N^+$ 的冠包含于原空冠，也为空。

对于任何固定网点，这个空冠的概率为 $(1-Q_d((1-\delta)r_N^+))^N$。由并集上界和 (39.1)，

$$
\begin{aligned}
\mathbb P(R_N>r_N^+)
&\le K_{\delta r_N^+}
\exp[-NQ_d((1-\delta)r_N^+)]\\
&\le C\frac{N}{\log N}
\exp[-((1-\delta)^d(1+\epsilon)+o(1))\log N].
\end{aligned}
$$

由于括号内的常数严格大于一，存在 $\gamma>0$，充分大 $N$ 时右边至多 $C N^{-\gamma}/\log N$。所以

$$
\mathbb P(R_N>r_N^+)\longrightarrow0.
\tag{39.2}
$$

网尺度必须比待检测空冠半径小一个可控相对量；若粗略地直接取同半径网，就不能确保被选网点附近还有一个正半径的空冠，也无法得到正确的领先常数。

## 39.3 下界：不相交空帽的负相关足够使用

同样取

$$
r_N^-=\left(\frac{(1-\epsilon)\log N}{a_dN}\right)^{1/d}.
$$

选择一个极大 $2r_N^-$ 分离集，则对应半径 $r_N^-$ 的开冠两两不交，个数 $K\ge1/Q_d(2r_N^-)\ge cN/\log N$。令 $q=Q_d(r_N^-)$，每个冠的空事件指示为 $I_j$，空冠总数 $Z=\sum_j I_j$。其期望是

$$
\mathbb EZ=K(1-q)^N.
$$

这里 $Nq=(1-\epsilon+o(1))\log N$ 且 $N q^2\to0$，所以 $(1-q)^N=N^{-(1-\epsilon)+o(1)}$。故 $\mathbb EZ\ge cN^{\epsilon+o(1)}/\log N\to\infty$。

空冠事件不是独立的，因为同一个样本不能同时落入两个不交冠中。精确地，对不同 $i,j$，由冠不相交，

$$
\mathbb E I_i I_j=(1-2q)^N\le(1-q)^{2N}=\mathbb E I_i\,\mathbb E I_j,
$$

最后不等式使用 $1-2q\le(1-q)^2$ 且 $2q\le1$。所以两两协方差非正，得到

$$
\operatorname{Var} Z\le\sum_j\operatorname{Var} I_j
\le\mathbb EZ.
$$

Chebyshev 不等式于是给 $\mathbb P(Z=0)\le1/\mathbb EZ$。若 $R_N<r_N^-$，上述所有冠必非空，故

$$
\mathbb P(R_N<r_N^-)\le\mathbb P(Z=0)
\le C(\log N)N^{-\epsilon/2}\longrightarrow0
\tag{39.3}
$$

（最后一界对充分大 $N$ 成立）。这里没有要证明多冠空事件联合独立；仅需成对协方差的准确符号，就足以证明至少一个空冠存在。

综合上下界，

$$
\boxed{\frac{Na_d R_N^d}{\log N}\ \longrightarrow\ 1\quad\text{依概率}.}
\tag{39.4}
$$

对数因子来自同时检查约 $r^{-d}$ 个几何位置，而空概率大致为 $\exp(-N a_d r^d)$。使二者在首个指数尺度互相平衡就得到 $N a_d r^d\approx\log N$；上下界的严格证明则处理网中心的连续性与空冠事件依赖。

## 39.4 利用半径单调性得到几乎处处收敛

上述上下尾界以某个正幂率趋零，未必对所有整数 $N$ 求和可收敛。不过在几何子序列 $N_k=\lfloor b^k\rfloor$（固定 $b>1$）上，(39.2)、(39.3) 的失败概率总和有限。用 Borel–Cantelli 第一引理，不需要事件间独立，可知对固定 $\epsilon$，
$r_{N_k}^-\le R_{N_k}\le r_{N_k}^+$ 最终几乎处处成立。对可数有理 $\epsilon$ 交集，得

$$
\frac{a_dN_k R_{N_k}^d}{\log N_k}\longrightarrow1
\quad\text{几乎处处}.
$$

因为来自同一无限样本序列，$R_N$ 随 $N$ 非增。若 $N_k\le N\le N_{k+1}$，则 $R_{N_{k+1}}\le R_N\le R_{N_k}$。写 $g(N)=N/\log N$，对 $N$ 充分大该函数递增，且 $g(N_{k+1})/g(N_k)\to b$，故在上述概率一事件上

$$
\limsup_N a_dg(N)R_N^d\le b,\qquad
\liminf_N a_dg(N)R_N^d\ge 1/b.
$$

再取可数 $b_j>1$ 趋于一（例如 $1+1/j$），交集仍有概率一。由此强化为

$$
\boxed{\frac{N a_dR_N^d}{\log N}\longrightarrow1\quad\text{几乎处处}.}
\tag{39.5}
$$

这里同一无限样本序列的约定至关重要；若对每个 $N$ 重抽独立的一批，依概率结论仍成立，但这个利用样本增加使半径单调的证明就不再直接适用。

## 39.5 矩收敛与三种几何尺度

为了把随机覆盖半径的主项转换为平均误差，也可加强为任意固定正阶矩的收敛。对所有 $0<r\le\pi$，由球冠公式及连续性，存在常数 $c,C>0$ 使 $c r^d\le Q_d(r)\le C r^d$。取 $r/2$ 网，沿 39.2 节同样的论证给

$$
\mathbb P(R_N>r)\le C_1r^{-d}e^{-c_1Nr^d}
$$

（$0<r\le\pi$），而 $r>\pi$ 的概率为零。令 $Z_N=a_dNR_N^d/\log N$（$N\ge2$），则对所有 $t>0$，

$$
\mathbb P(Z_N>t)\le \min\left(1,\frac{C_2N}{t\log N}N^{-c_2t}\right).
$$

当 $t$ 足够大使 $c_2t\ge2$，右边至多 $\frac{C_2}{t\log2}\,2^{-c_2t/2}$，是指数衰减的可积统一尾界。因此对任意 $q>0$，使用尾积分 $\mathbb E Z_N^q=\int_0^\infty q t^{q-1}\mathbb P(Z_N>t)\,dt$ 以及依概率收敛，得到 $\mathbb E Z_N^q\to1$。特别 $\mathbb E R_N^q\sim(\log N/(a_d N))^{q/d}$。

在单位圆 $d=1$ 时 $a_1=1/\pi$，覆盖半径恰是排序后最大圆周空弧的一半，(39.5) 即最大空弧长度约 $2\pi\log N/N$，与[第七章](07_exponential_circle_spacings_and_covering_limits.md)的间隔尺度一致。对 $S^2$，$a_2=1/4$，覆盖半径约 $2\sqrt{\log N/N}$。若改用 Euclidean 弦长 $R_N^{\rm chord}=2\sin(R_N/2)$，由于 $R_N\to0$，两者比值趋一，所以领先常数并不变化。

综上固定中心最近点为 $N^{-1/d}$、全样本最近一对为 $N^{-2/d}$、整球面覆盖则为 $(\log N/N)^{1/d}$。三者涉及不同的几何极值，不能用最近点的一条期望公式相互替代。

## 习题

<div data-mb-exercise="ch39-ex01">

**练习 39.1。** 在 $S^2$ 上用球冠精确公式求一个小 $r$ 的极大 $r$ 分离集上下数目界，并写出在 $r\to0$ 时的领先倍数界。

</div>

<div data-mb-exercise="ch39-ex02">

**练习 39.2。** 设 $A,B$ 是两个不相交的固定集合，关于采样概率测度的质量为 $p,q$。计算两个空事件的协方差，并证明它非正，即便 $p\ne q$。

</div>

<div data-mb-exercise="ch39-ex03">

**练习 39.3。** 在 $S^2$ 上取 $r_N=2\sqrt{(1-\epsilon)\log N/N}$。证明存在一个固定数量级常数 $c>0$，在半径为 $r_N$ 的不交球冠网中，空冠数期望至少为 $c N^{\epsilon/2}/\log N$（充分大 $N$）。

</div>

<div data-mb-exercise="ch39-ex04">

**练习 39.4。** 独立解释从几何子序列 $N_k=\lfloor b^k\rfloor$ 上的 almost surely 收敛，如何通过同一个样本序列的半径单调性得到全序列的上下界 $1/b,b$。

</div>

<div data-mb-exercise="ch39-ex05">

**练习 39.5。** 在 $S^3$ 上求 $a_3$，并用 (39.5) 写出覆盖半径的归一化极限及平均半径的主项。

</div>

[查看本章题解](SOLUTIONS.md#第三十九章)
