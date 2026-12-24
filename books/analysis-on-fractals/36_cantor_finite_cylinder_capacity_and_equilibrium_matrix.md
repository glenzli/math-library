# 第三十六章　同时把好几个小柱固定为一，容量为何需要一整张相互作用矩阵

一个柱集的容量由它自身的 Haar 评价范数决定。但若要同时让函数在几个互不重叠的柱集上取值一，不能把各柱容量简单相加；它们的粗层波形可能互相帮忙或抵消。我们将通过一张由共同前缀决定的正定矩阵严格求出容量，同时得到最优的非负平衡权重以及概率测度能量的对偶表达。这为处理无限个点组成的紧集做好准备。

## 36.1 柱平均评价的 Gram 矩阵

沿用[第三十四章](34_cantor_point_capacity_and_resistance_threshold.md)的二元超度量 Cantor 空间、等权测度及 $\mathcal E_1$ 范数。给定有限个非空两两不交的柱 $C_i=C_{N_i}(x_i)$，设 $F=\bigcup_{i=1}^r C_i$。记

$$
k_i(z)=1+\sum_{n<N_i}
\frac{h_{x_i|n}(x_i)h_{x_i|n}(z)}{1+\lambda_n},
\qquad
K_N=1+\sum_{n<N}\frac{2^n}{1+\lambda_n},
$$

那么内积 $\langle f,k_i\rangle_{\mathcal E_1}$ 等于 $C_i$ 中的归一平均。定义 $r\times r$ 矩阵

$$
G_{ij}=\langle k_i,k_j\rangle_{\mathcal E_1}.
$$

对角元为 $K_{N_i}$。对不同柱，第一个不同符号以前的 Haar 波形贡献相同，第一次分叉处贡献负，其后的波形支撑分离、没有共同的非零内积。若共同前缀长度 $m_{ij}<\min(N_i,N_j)$，就有

$$
\boxed{
G_{ij}=
1+\sum_{n<m_{ij}}\frac{2^n}{1+\lambda_n}
-\frac{2^{m_{ij}}}{1+\lambda_{m_{ij}}}
\quad(i\ne j).}
\tag{36.1}
$$

因此相互作用只由共同前缀决定，不要求诸柱同样大。特别，由 $\lambda_n$ 递增，

$$
G_{ij}\ge
1+\frac{2^{m_{ij}}-1}{1+\lambda_{m_{ij}}}
-\frac{2^{m_{ij}}}{1+\lambda_{m_{ij}}}
=\frac{\lambda_{m_{ij}}}{1+\lambda_{m_{ij}}}>0.
$$

矩阵 $G$ 为对称正定：若 $\sum_i c_i k_i=0$，分别取能量内积与柱指示函数 $\mathbf1_{C_j}$（为柱函数），利用诸柱两两不交，得到 $c_j=0$。故这些评价代表线性独立，Gram 矩阵严格正定。

## 36.2 同时满足取一约束的真正最小者

容量的定义仍为

$$
\operatorname{cap}_1(F)=
\inf\{\|f\|_{\mathcal E_1}^2:f\ge1
\text{ 在 } F\text{ 上几乎处处}\}.
$$

先将条件换成线性平均约束 $\langle f,k_i\rangle_{\mathcal E_1}=1$。对最小范数解，只保留朝 $\operatorname{span}\{k_i\}$ 的投影，其余能量正交分量会增加范数而不改这些约束。设 $\mathbf1$ 为 $r$ 维全一列，取

$$
\boldsymbol c=G^{-1}\mathbf1,\qquad
f_*=\sum_i c_i k_i.
$$

它是唯一最小范数解，范数平方为 $\boldsymbol c^{\mathsf T}G\boldsymbol c=\mathbf1^{\mathsf T}G^{-1}\mathbf1$。每个 $k_i$ 在所有 $C_j$ 上恒定：若 $j=i$，这是单柱评价的性质；若 $j\ne i$，与该柱的公共前缀已经在 $N_i,N_j$ 之前分叉，所以核值 (36.1) 对整个目标柱都相同。因此 $f_*$ 在每个 $C_j$ 上恒等于其平均值一，确实满足原容量约束。

反过来，任何满足原条件的函数 $f$ 可作截断 $T(f)=\min(1,\max(0,f))$。由 $|T(f)|\le|f|$ 和 $|T(s)-T(t)|\le|s-t|$ 以及[跳跃能量的双重积分表达](32_binary_cantor_jump_energy_and_haar_spectra.md)，截断不增加 $\mathcal E_1$ 范数，且在 $F$ 上几乎处处等于一。所以其范数至少是上述线性约束最小值。两边合在一起得到

$$
\boxed{\operatorname{cap}_1(F)=\mathbf1^{\mathsf T}G^{-1}\mathbf1.}
\tag{36.2}
$$

还有一条并非从正定矩阵单独推出的性质：所有 $c_i\ge0$。对 $f_*$ 添加 $\eta\mathbf1_{C_i}$（$\eta\ge0$），仍满足容量约束，因此范数平方在 $\eta=0$ 的右导数必须非负。该导数为 $2\langle f_*,\mathbf1_{C_i}\rangle_{\mathcal E_1}=2c_i$。这说明最优柱约束的电荷权重非负；一般正定矩阵的逆乘全一向量并不自动有这种性质，关键是这里的截断和可行方向。

## 36.3 概率权重的对偶问题

把概率权重 $\boldsymbol p$ 放在 $F$ 的这些柱上，各柱内部取归一限制测度，称其混合为概率测度 $\nu$。对任意这样的权重定义

$$
\mathcal I(\boldsymbol p)=\left\|\sum_i p_i k_i\right\|_{\mathcal E_1}^2
=\boldsymbol p^{\mathsf T}G\boldsymbol p.
$$

因 $\boldsymbol p^{\mathsf T}\mathbf1=1$，由正定矩阵的加权 Cauchy–Schwarz，

$$
1=(\boldsymbol p^{\mathsf T}G\boldsymbol c)^2
\le(\boldsymbol p^{\mathsf T}G\boldsymbol p)
(\boldsymbol c^{\mathsf T}G\boldsymbol c).
$$

等号由 $\boldsymbol p_*=\boldsymbol c/\operatorname{cap}_1(F)$ 实现：其非负性已证，分量之和正好为一。因此

$$
\boxed{
\operatorname{cap}_1(F)^{-1}
=\min_{\boldsymbol p\ge0,\ \sum p_i=1}\boldsymbol p^{\mathsf T}G\boldsymbol p.}
\tag{36.3}
$$

概率最优者唯一，且可从容量极小者的评价代表系数归一得到。这里的概率问题不是在原跳跃能量中让测度充当函数，而是在评价代表的 Hilbert 空间中对其能量作对偶化。

## 36.4 两个等深柱以及有限点集合

若两个柱具有相同长度 $N$，共享前缀长度 $m<N$，记 (36.1) 的非对角元为 $g_m$。因为两对角元都为 $K_N$，式 (36.2) 立即化为

$$
c_1=c_2=\frac1{K_N+g_m},
\qquad
\operatorname{cap}_1(C_1\cup C_2)=\frac2{K_N+g_m}.
$$

由于 $g_m>0$，联合容量小于两个单独容量之和 $2/K_N$。当 $m=N-1$，两柱正好组成父柱，$K_N+g_{N-1}=2K_{N-1}$，也就得到父柱容量 $1/K_{N-1}$，与第三十四章吻合。

再取有限个互异点 $x_1,\ldots,x_r$，在统一深度 $N$ 充分大后它们柱邻域互不相交。以这些邻域并的容量下降极限定义有限点集容量（这等价于在所有开邻域取下确界，因为有限点集紧且柱为开闭基）。矩阵形如 $G_N=K_N I_r+B$，其中 $B$ 不依赖充分大的 $N$，且对角元为零。若 $\alpha\le1$，则 $K_N\to\infty$，从 $G_N^{-1}=K_N^{-1}(I_r+B/K_N)^{-1}$ 得

$$
\operatorname{cap}_1\!\left(\bigcup_iC_N(x_i)\right)
=\frac r{K_N}+O(K_N^{-2}).
$$

故有限点集容量为零。若 $\alpha>1$，单点评价代表在能量空间中收敛，极限 Gram 矩阵仍正定：对任意一个点可取足够细的柱指示函数使其取值一而其他点取值零，从而有限个点评价独立。此时容量趋向 $\mathbf1^{\mathsf T}(K_\infty I_r+B)^{-1}\mathbf1>0$。无限点的紧集不能从这些有限点容量的零值就断言容量为零，需观察分叉规模和能量共同增长的速度。

## 习题

<div data-mb-exercise="ch36-ex01">

**练习 36.1。** 在 $\alpha=1$ 时求两个长度二柱 $00,01$ 的合并容量，再求两个长度二柱 $00,10$ 的合并容量。比较相邻兄弟柱与远离柱的联合代价。

</div>

<div data-mb-exercise="ch36-ex02">

**练习 36.2。** 取 $\alpha=1$、三个长度二柱 $00,01,10$。写出矩阵 $G$，解出三个平衡权重 $c_i$ 及容量。

</div>

<div data-mb-exercise="ch36-ex03">

**练习 36.3。** 取全部 $2^N$ 个长度 $N$ 柱。证明矩阵 $G$ 的每行和为 $2^N$，从而用 (36.2) 再次证明整个空间容量为一。

</div>

<div data-mb-exercise="ch36-ex04">

**练习 36.4。** 对 $\alpha>0$，选择柱 $0$ 与柱 $10$。写出联合平均评价矩阵，显式求合并容量。解释为什么不等深也可以使用同一公式。

</div>

<div data-mb-exercise="ch36-ex05">

**练习 36.5。** 设 $\alpha\le1$，固定四个互异点。证明其深度 $N$ 柱邻域之并的容量与任意一个深度 $N$ 单柱容量的比值趋向四，并解释这不表示任意固定的有限深度下两份容量恰好相差四倍。

</div>

[查看本章题解](SOLUTIONS.md#第三十六章)
