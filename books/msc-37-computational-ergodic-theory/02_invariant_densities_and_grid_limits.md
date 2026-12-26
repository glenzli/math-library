# 第二章　网格变细后怎样辨认不变密度

给定一份初始密度，网格变细时，分箱平均造成的误差会趋于零，连续搬运有限次时也可以逐次控制这些误差。计算长期分布时还要多问一步，因为每张网格都可以各自求出一份平稳密度，这些密度可能随网格改变。先把这两种极限的结论写清楚，再看一个会把更多质量送进左半边的三分支系统。在这个系统中，越搬运区间内的细节就越少，最后两块区域的质量完全由一个小矩阵控制。

## 2.1 每次分箱引入的误差怎样传下去

沿用[第一章](01_transfer_operators_and_ulam_matrices.md)关于 $X$、$L^1(X)$、分段仿射映射 $T$ 与 $P$ 的假设。令 $(\mathcal I_j)_{j\ge1}$ 为有限区间分割序列，网格宽度 $\delta_j=\max_{I\in\mathcal I_j}|I|$ 趋于零，分割可以互不嵌套。记 $\widetilde Q_j=Q_{\mathcal I_j}$、$\widetilde F_j=\widetilde Q_j P\widetilde Q_j$。二进分割仍用第一章的 $V_m,Q_m$ 表示。

<a id="interval-cell-averaging-l1-convergence"></a>

**引理 2.1（区间分箱的强收敛）。** 对每个固定 $f\in L^1(X)$，有 $\|\widetilde Q_jf-f\|_1\to0$。

**证明。** 先设 $g$ 有界且仅在有限个分点处可能改变常数值。若某个箱内部没有分点，平均不改变 $g$ 在该箱内的值。若有分点，每个这样的箱贡献的误差至多 $2\|g\|_\infty$ 乘该箱长度。箱子内部互不相交，所以有误差的箱数至多为分点个数 $b$。因此 $\|\widetilde Q_j g-g\|_1\le2\|g\|_\infty b\delta_j\to0$。

这类 $g$ 在 $L^1(X)$ 中稠密。首先对 $f$ 截断到一个有界值域，再对取值以固定步长分层，就能用有限简单函数逼近 $f$。对其每个可测水平集 $E\subset X$，由 Lebesgue 外测度的覆盖定义，可以用一列开区间覆盖 $E$，区间长度之和小于 $\lambda(E)+\epsilon$。覆盖超出 $E$ 的测度至多 $\epsilon$。再取足够长的有限头部，使余下区间长度之和小于 $\epsilon$，则有限并与 $E$ 的对称差在 $X$ 内的测度至多 $2\epsilon$。每个简单函数的水平集都可如此替换，得到带有限分点的阶梯函数逼近。最后，由第一章的压缩估计，

$$
\|\widetilde Q_jf-f\|_1
\le 2\|f-g\|_1+\|\widetilde Q_j g-g\|_1 .
$$

先令 $j$ 趋于无穷，再取 $\|f-g\|_1$ 任意小，得到结论。$\square$

<a id="ulam-fixed-time-and-strong-stationary-limit"></a>

**定理 2.2（固定步数与平稳强极限）。** 在上述假设下，对每个固定整数 $n\ge0$ 和每个 $f\in L^1(X)$，

$$
\|\widetilde F_j^{\,n}f-P^n f\|_1\ \longrightarrow\ 0.
$$

若分箱平稳概率密度 $g_j$ 满足 $\widetilde F_j g_j=g_j$，且其某个子列在 $L^1(X)$ 中收敛到 $g$，则 $g$ 是概率密度并满足 $Pg=g$。

**证明。** 先对任意固定 $u\in L^1(X)$ 写

$$
\|(\widetilde F_j-P)u\|_1
\le \|\widetilde Q_j u-u\|_1
   +\|\widetilde Q_j P u-Pu\|_1.
$$

两项皆趋零，其中第一项采用 $\widetilde Q_jP$ 的压缩性。对 $n\ge1$ 展开差的有限和，

$$
\widetilde F_j^{\,n}f-P^n f
=\sum_{k=0}^{n-1}\widetilde F_j^{\,n-1-k}
   (\widetilde F_j-P)P^k f .
$$

相邻项抵消便能验证等式，压缩性和每个固定 $P^k f$ 上的单步收敛给出所求极限。$n=0$ 时两项相等。对第二项结论，沿所给子列有 $\int_X g\,d\lambda=1$，并且 $\int_X\max\{-g,0\}\,d\lambda\le\|g-g_j\|_1\to0$。利用平稳性，

$$
\|Pg-g\|_1
\le\|(P-\widetilde F_j)g\|_1
   +\|\widetilde F_j(g-g_j)\|_1+\|g_j-g\|_1\ \longrightarrow\ 0.
$$

因此极限密度确实不变。$\square$

这个证明留下两个可分别检验的问题，即平稳分箱密度是否有强收敛子列，以及极限是否唯一。以恒等映射为例，$P$ 就是恒等算子，每个 $V_m$ 中的概率密度都在 $Q_m P Q_m$ 下平稳。随着 $m=1,2,\ldots$，交替取左右半区间上高度为 $2$ 的两份密度，所得序列没有统一极限，两份子列的距离一直为 $2$。若要把定理用于更一般的扩张映射，还需另行建立能控制平稳密度的条件。[Li 的 Ulam 近似论文](https://doi.org/10.1016/0021-9045(76)90037-x)

## 2.2 一个能够直接求出长期密度的映射

考虑三支斜率均为 $2$ 的映射

$$
T(x)=
\begin{cases}
2x, & 0\le x<1/2,\\
2x-1, & 1/2\le x<3/4,\\
2x-3/2, & 3/4\le x<1.
\end{cases}
\tag{2.1}
$$

左半区间铺满整个空间，右边两支都只送到左半区间。用定理 1.1 得

$$
(P f)(y)
=\tfrac12 f(y/2)+\tfrac12\mathbf 1_{[0,1/2)}(y)
  \bigl[f((y+1)/2)+f(y/2+3/4)\bigr].
\tag{2.2}
$$

在指标函数为零的区域省去方括号内的求值。对 $m\ge2$，若 $f\in V_m$，每个逆分支把一段 $m-1$ 级二进箱送入一个 $m$ 级箱。这是因为逆分支斜率为 $1/2$，三个逆分支的平移量 $0,1/2,3/4$ 都是 $2^{-m}$ 的整数倍。分支像的边界 $1/2$ 又是 $m-1$ 级分点，故公式 (2.2) 给出 $P V_m\subset V_{m-1}$。当 $m=1$，直接看该公式可知 $P V_1\subset V_1$。因此左、右两半的箱内常数密度已经组成一个对演化封闭的空间。

<a id="three-branch-exact-stationary-density"></a>

**定理 2.3（三分支系统的长期密度）。** 对式 (2.1) 的映射，概率密度

$$
f_\star=\tfrac43 \mathbf 1_{[0,1/2)}
             +\tfrac23 \mathbf 1_{[1/2,1)}
\tag{2.3}
$$

在 $P$ 下不变。对任意概率密度 $f\in L^1(X)$，均有 $\|P^n f-f_\star\|_1\to0$。所以 $f_\star$ 是唯一的 $L^1$ 平稳概率密度。对每个二进网格 $m\ge1$，Ulam 矩阵的唯一平稳概率等于 $f_\star$ 的分箱质量。

**证明。** 先在 $V_1$ 上跟踪左、右两块的总质量 $v=(v_0,v_1)^{\mathsf T}$。左边总质量均匀进入两半，右边全部进入左边，所以

$$
M=\begin{pmatrix}1/2&1\\1/2&0\end{pmatrix}.
$$

由 $M\pi=\pi$、$\pi_0+\pi_1=1$ 得 $\pi=(2/3,1/3)^{\mathsf T}$，将两质量除以半区长度得到 (2.3)。任一概率向量 $v$ 与 $\pi$ 的差形如 $(b,-b)^{\mathsf T}$，在 $M$ 作用下乘 $-1/2$。于是

$$
M^n v-\pi=(-1/2)^n(v-\pi).
$$

$V_1$ 中密度差的 $L^1$ 范数正是对应质量向量差的 $\ell^1$ 范数，因此在 $V_1$ 中有收敛，且每步误差减半。

任取 $g\in V_m$ 为概率密度，$m\ge1$。经过 $m-1$ 次迭代，$P^{m-1}g\in V_1$，所以同样有 $P^n g\to f_\star$。对一般的 $f$，引理 2.1 允许取 $g=Q_m f$ 使 $\|f-g\|_1$ 任意小，且质量与非负性保持。因为 $P$ 压缩，

$$
\|P^n f-f_\star\|_1 \le\|f-Q_m f\|_1+\|P^n Q_m f-f_\star\|_1.
$$

固定 $m$ 令 $n$ 趋于无穷后，第一项仍可通过增大 $m$ 任意缩小，得到收敛。若一个概率密度在 $P$ 下固定，迭代一直等于它自己，故必等于 $f_\star$。最后，由 $P V_m\subset V_m$，二进网格上的 $Q_m P Q_m$ 在 $V_m$ 上恰等于 $P$。又 $f_\star\in V_1\subset V_m$，因此同一唯一密度给出每张二进网格的平稳概率。$\square$

例如从均匀密度开始，左边的质量从 $1/2$ 变为 $3/4$，再变为 $5/8$。两步都围绕 $2/3$ 来回校正，公式中的负特征值给出了振荡的方向。这个算例同时表明，均匀网格中的等长箱可以具有不同的平稳质量。

## 习题

<div data-mb-exercise="ulam-02-averaging-lipschitz">

**2.1** 若 $f:X\to\mathbb R$ 是 Lipschitz 函数，常数为 $C$，证明最大箱长为 $\delta$ 时 $\|Q f-f\|_1\le C\delta$。对 $f(x)=2x$ 与 $N$ 个等长箱，计算这个误差的精确值。

</div>

<div data-mb-exercise="ulam-02-no-operator-norm">

**2.2** 在恒等映射的情况下，对任意分箱 $\mathcal I_j$ 构造一个 $\|u_j\|_1=1$ 但 $\widetilde F_j u_j=0$ 的有符号函数。说明定理 2.2 的单步结论为什么不能直接改为算子范数收敛。

</div>

<div data-mb-exercise="ulam-02-right-mass-decay">

**2.3** 对三分支映射，从右半区间上高度为 $2$ 的密度出发。求前三步的质量向量，并写出第 $n$ 步相对 $f_\star$ 的 $L^1$ 误差。

</div>

<div data-mb-exercise="ulam-02-four-bin-matrix">

**2.4** 对三分支映射使用四个等长箱。逐列求出 Ulam 矩阵，验证其平稳向量为 $(1/3,1/3,1/6,1/6)^{\mathsf T}$，并解释这个结果与两箱平稳向量如何配合。

</div>

<div data-mb-exercise="ulam-02-rate-from-grid-balance">

**2.5** 设三分支映射的初始概率密度 $f$ 是 Lipschitz 函数，常数为 $C$。证明对一切整数 $n\ge0$，
$$
\|P^n f-f_\star\|_1\le (C+2)\,2^{-\lfloor n/2\rfloor}.
$$

</div>
