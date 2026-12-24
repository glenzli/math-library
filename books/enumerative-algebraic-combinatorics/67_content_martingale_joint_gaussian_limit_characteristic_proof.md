# 第六十七章　内容和与平方内容和的联合高斯极限：条件特征函数的直接证明

Plancherel 杨图的内容和在尺度 $n$ 上波动，平方内容和的中心化在尺度 $n^{3/2}$ 上波动，前面已经求出两者精确方差与零协方差。但仅凭均值、方差及不相关，不能断言它们具有正态分布，更不能断言极限独立。这里用上一章的固定偶阶矩界控制每一步鞅差的三阶余项，再把每一步的条件方差与一个确定的近似方差比较。这样可以通过特征函数的逐步乘积完成证明，而不必把增长步骤误当作独立随机变量，也不必引用一个没有检查条件的一般鞅中心极限定理。

## 67.1 一个可直接核对的条件特征函数引理

设对每个整数 $N$ 有实鞅差 $Y_{N,1},\ldots,Y_{N,N}$，适应滤过 $\mathcal F_0,\ldots,\mathcal F_N$，满足
$\mathbb E[Y_{N,k}\mid\mathcal F_{k-1}]=0$。
假设存在确定的非负数 $v_{N,k}$ 使
$$
\begin{aligned}
 &\sum_{k=1}^N v_{N,k}\longrightarrow\sigma^2,\qquad
 \max_{1\le k\le N}v_{N,k}\longrightarrow0,\\
 &\sum_{k=1}^N\mathbb E\left|
   \mathbb E[Y_{N,k}^2\mid\mathcal F_{k-1}]-v_{N,k}
                      \right|\longrightarrow0,\\
 &\sum_{k=1}^N\mathbb E|Y_{N,k}|^3\longrightarrow0.
\end{aligned}
$$
对于任一实数 $s$，指数 Taylor 公式有余项界
$$
 |e^{is y}-1-is y+s^2 y^2/2|\le |s|^3|y|^3/6.
$$
因此条件化后，
$$
 \mathbb E[e^{isY_{N,k}}\mid\mathcal F_{k-1}]
 =1-\tfrac12s^2v_{N,k}+\eta_{N,k},
$$
且
$$
 \mathbb E|\eta_{N,k}|
 \le \tfrac12s^2
       \mathbb E|\mathbb E[Y_{N,k}^2\mid\mathcal F_{k-1}]-v_{N,k}|
       +\tfrac16|s|^3\mathbb E|Y_{N,k}|^3.
$$
令 $\phi_{N,j}(s)=\mathbb E e^{is\sum_{k=1}^jY_{N,k}}$。由于前 $j-1$ 步的指数对 $\mathcal F_{j-1}$ 可测且绝对值一，得到
$$
 |\phi_{N,j}(s)-(1-s^2v_{N,j}/2)\phi_{N,j-1}(s)|
 \le \mathbb E|\eta_{N,j}|.
$$
对固定 $s$ 及足够大的 $N$，所有确定因子 $1-s^2v_{N,j}/2$ 都位于 $[0,1]$，由逐步递推
$$
 \left|\phi_{N,N}(s)
       -\prod_{k=1}^N(1-s^2v_{N,k}/2)\right|
 \le\sum_{k=1}^N\mathbb E|\eta_{N,k}|\longrightarrow0.
$$
确定乘积的对数可展开为 $-\tfrac12s^2\sum v_{N,k}$ 加上绝对值至多常数乘 $\sum v_{N,k}^2$ 的误差；后者不超过 $(\max v_{N,k})\sum v_{N,k}\to0$。故特征函数趋于 $e^{-s^2\sigma^2/2}$，由特征函数连续性定理，$\sum Y_{N,k}$ 依分布收敛于均值零、方差 $\sigma^2$ 的高斯分布（$\sigma^2=0$ 时为零点质量）。

## 67.2 在内容鞅上检查所有条件

记 $X_{k+1}$ 为 Plancherel 增长第 $k+1$ 步的新增格内容，并沿用[内容和鞅与平方内容和](65_plancherel_content_martingales_and_exact_variances.md)：
$$
 C_n=\sum_{k=0}^{n-1} X_{k+1},\qquad
 M_n=Q_n-\frac{n(n-1)}2
     =\sum_{k=0}^{n-1}(X_{k+1}^2-k).
$$
固定实数 $a,b$，考察其线性组合
$$
 Z_N=a\frac{C_N}{N}+b\frac{M_N}{N^{3/2}}
     =\sum_{k=0}^{N-1}Y_{N,k+1},
 \qquad
 Y_{N,k+1}=\frac aN X_{k+1}
          +\frac b{N^{3/2}}(X_{k+1}^2-k).
$$
各项是鞅差。由条件二、三、四阶矩，
$$
\begin{aligned}
 \mathbb E[Y_{N,k+1}^2\mid\mathcal F_k]
 &=\frac{a^2k}{N^2}
   +\frac{b^2(3Q_k-k(k-1)/2)}{N^3}
   +\frac{4ab C_k}{N^{5/2}} .
\end{aligned}
$$
取确定近似方差
$$
 v_{N,k+1}=\frac{a^2k}{N^2}+\frac{b^2 k(k-1)}{N^3}.
$$
它非负，最大值为 $O(N^{-1})$，而
$$
 \sum_{k=0}^{N-1}v_{N,k+1}
 =\frac{a^2(N-1)}{2N}
  +\frac{b^2(N-1)(N-2)}{3N^2}
 \longrightarrow \frac{a^2}2+\frac{b^2}3 .
$$

条件方差与近似值的差由 $3b^2 M_k/N^3$ 与 $4ab C_k/N^{5/2}$ 两项构成。上一章的精确方差给
$$
 \mathbb E|M_k|\le \sqrt{\operatorname{Var}(Q_k)}=O(k^{3/2}),
 \qquad
 \mathbb E|C_k|\le\sqrt{\operatorname{Var}(C_k)}=O(k).
$$
因此条件方差近似的全部误差满足
$$
 \sum_{k<N}\mathbb E|\mathbb E[Y_{N,k+1}^2\mid\mathcal F_k]
                        -v_{N,k+1}|
 =O\left(N^{-3}N^{5/2}+N^{-5/2}N^2\right)
 =O(N^{-1/2}).
$$

最后，由[固定偶阶矩界](66_plancherel_addable_content_fixed_even_moment_bounds.md)，$\mathbb E X_{k+1}^4=O(k^2)$、$\mathbb E X_{k+1}^6=O(k^3)$。Cauchy–Schwarz 给 $\mathbb E|X_{k+1}|^3=O(k^{3/2})$，且
$$
 \mathbb E|X_{k+1}^2-k|^3
 \le4(\mathbb E|X_{k+1}|^6+k^3)=O(k^3).
$$
再用 $|x+y|^3\le4(|x|^3+|y|^3)$，得到
$$
 \sum_{k<N}\mathbb E|Y_{N,k+1}|^3
 =O\left(N^{-3}N^{5/2}+N^{-9/2}N^4\right)
 =O(N^{-1/2}).
$$
常数可依赖于固定的 $a,b$；时刻零的新增内容为零，不影响估计。至此已逐项核对第67.1节引理的全部条件。

## 67.3 联合极限与独立性

因此对任意固定的 $a,b$，有
$$
 a\frac{C_N}{N}+b\frac{M_N}{N^{3/2}}
 \xrightarrow{\mathrm d}
 \mathcal N\left(0,\frac{a^2}2+\frac{b^2}3\right).
$$
等价地，二维向量的特征函数在任意 $(a,b)$ 上趋于
$$
 \exp\left(-\frac{a^2}4-\frac{b^2}6\right).
$$
右端正是两个独立中心高斯变量（方差分别为 $1/2$、$1/3$）的联合特征函数，故由多元特征函数连续性定理得到
$$
 \boxed{\displaystyle
 \left(\frac{C_N}{N},\,
        \frac{Q_N-N(N-1)/2}{N^{3/2}}\right)
 \xrightarrow{\mathrm d}(G_1,G_2),\quad
 G_1\sim \mathcal N(0,1/2),\quad
 G_2\sim \mathcal N(0,1/3),\quad
 G_1\perp G_2 .}
$$
这里 $\perp$ 在随机变量语境表示独立。证明不仅核对了方差，还在特征函数层面验证了联合收敛，所以极限独立来自高斯联合特征函数分解，而不是从有限 $N$ 的零协方差直接推出。

整个论证只用了 Young 格增长及其转移测度的条件矩、固定偶阶矩界和特征函数的连续性定理。它给出了这些具体内容统计量的极限分布，而未对所有杨图形状参数作一般正态断言。若进一步希望从这些特征函数误差控制得到总变差或 Kolmogorov 距离的最优收敛速度，还需要额外的平滑和频率控制。

## 习题

<div data-mb-exercise="ch67-ex01">

在条件特征函数引理中，证明单步误差的期望绝对值界，并从递推逐步得到总误差至多 $\sum_k\mathbb E|\eta_{N,k}|$。

</div>

<div data-mb-exercise="ch67-ex02">

令 $b=0,a=1$，按本章估计单独计算 $C_N/N$ 的确定方差和、三阶余项总界与高斯极限的方差。

</div>

<div data-mb-exercise="ch67-ex03">

从 $\mathbb E Q_k=k(k-1)/2$ 及精确方差公式，证明阻碍平方内容鞅条件方差成为确定值的误差总量是 $O(N^{-1/2})$。

</div>

<div data-mb-exercise="ch67-ex04">

取 $a=2,b=-3$。求
$$
 2C_N/N-3M_N/N^{3/2}
$$
的极限高斯方差，并说明为何即便混合系数为负，方差近似及引理的全部条件仍成立。

</div>

<div data-mb-exercise="ch67-ex05">

说明有限 $N$ 时 $C_N,M_N$ 的不相关性不意味着独立。用秩三的实际 Plancherel 分布给出反例，再指出本章联合高斯极限独立性的真正依据。

</div>
