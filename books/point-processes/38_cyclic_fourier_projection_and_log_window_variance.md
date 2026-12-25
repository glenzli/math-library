# 第三十八章　总点数相同，为什么这一排点在长窗口里更均匀

沿一个圆周放置一圈离散位置。同样从这一圈选出固定数量的点，有的样本会让很长一段几乎空着，有的却总能把点铺得相当匀。总点数固定并不能解释这个差别；等概率选取同样多的点，也会在子窗口里留下相当大的计数波动。这里用几个连续的 Fourier 方向构成一个投影核，令点之间的排斥与距离有关。计算的关键不是逐一列出可能的点图，而是把窗口内方差改写成穿过窗口两端的核平方之和，再看各个距离分别贡献多少。

## 38.1　把 Fourier 投影变成点图概率

位置集为 $E=\{0,\ldots,N-1\}$，位置差按模 $N$ 计算。设 $1\le r<N$，取 $N\times r$ 矩阵 $U$，其第 $k$ 列为 $u_k(x)=N^{-1/2}\exp(2\pi i kx/N)$，$0\le k<r$。几何级数和表明各列正交归一，所以 $K=UU^*$ 是秩 $r$ 的 Hermitian 正交投影，且

$$
K(x,y)=\frac1N\sum_{k=0}^{r-1}e^{2\pi i k(x-y)/N},\qquad K(x,x)=r/N.
$$

在所有大小为 $r$ 的集合 $S$ 上，用 $|\det U_S|^2$ 作为概率，其中 $U_S$ 是选取 $S$ 中的行得到的方阵。Cauchy–Binet 公式使这些权重之和成为 $\det(U^*U)=1$。更一般地，对对角矩阵 $D_t=\operatorname{diag}(t_x)$，同一个展开给

$$
\mathbb E\prod_{x\in S}(1+t_x)
=\det(I+U^*D_t U)
=\det(I+D_t K).
$$

末等式是矩形矩阵版本的行列式恒等式 $\det(I+AB)=\det(I+BA)$。比较 $\prod_{x\in B}t_x$ 的系数，可见 $\mathbb P(B\subseteq S)=\det K_B$，其中 $K_B$ 是按 $B$ 取出行列的主子矩阵。这把第十章的包含概率计算推广到这里的复 Hermitian 核；二点式中的平方相应换成模平方。

## 38.2　方差化为穿过边界的核平方

置 $M_B=|S\cap B|$。每个留点指示的均值为 $K(x,x)$，不同位置 $x,y$ 间协方差为 $-|K(x,y)|^2$。因此

$$
\mathbb E M_B=\frac{r}{N}|B|,\qquad
\operatorname{Var}(M_B)
=\sum_{x\in B}K(x,x)-\sum_{x,y\in B}|K(x,y)|^2
=\sum_{x\in B,y\notin B}|K(x,y)|^2.
$$

第二个等号利用投影恒等式：$K^2=K$ 给 $\sum_{y\in E}|K(x,y)|^2=K(x,x)$。式子的正项只剩下由窗口通往外面的配对。特别地，窗口为整个圆周时方差为零，和 $|S|=r$ 一致；对一个单点窗口，方差仍是普通 Bernoulli 方差。

现在取连续窗口 $B=\{0,\ldots,\ell-1\}$，$1\le\ell\le N/4$。对循环差 $d\in\{1,\ldots,N-1\}$，从窗口内走 $d$ 步到外面的有序配对数是

$$
w_\ell(d)=\min(\ell,d,N-d).
$$

当 $d\le N/2$，移动后的窗口与原窗口重合 $\max(\ell-d,0)$ 个位置，且移动后的窗口没有越过编号端点，所以跨出去的起点数为 $\min(\ell,d)$；反向移动有相同交集数，处理其余 $d$。因此有精确式

$$
\operatorname{Var}(M_B)
=\sum_{d=1}^{N-1}w_\ell(d)\,
\frac{\sin^2(\pi r d/N)}{N^2\sin^2(\pi d/N)}.
$$

远距离的项虽然多，但权重最多只有 $\ell$；短距离 $d\le \ell$ 每一个距离的权重是 $d$，并非固定。这正是和式从平方倒数变成调和型累积的地方。

## 38.3　窗口变长，方差只以对数增长

**命题 38.1（Fourier 投影的计数方差）。** 设 $r/N\in[\eta,1-\eta]$，其中 $0<\eta<1/2$ 固定。对 $1\le\ell\le N/4$，

$$
\operatorname{Var}(M_B)=\frac1{\pi^2}\log\ell+O_\eta(1).
$$

此处余项对 $N,r,\ell$ 统一有界，界可以依赖 $\eta$。

**证明。** 将 $d$ 与 $N-d$ 配对，两者核平方和权重相等。若 $N$ 为偶数，未配对的 $d=N/2$ 项至多 $\ell/N^2$。在 $1\le d\le\ell$ 区间，正弦分母的倒数由 Taylor 展开得

$$
\frac{1}{N^2\sin^2(\pi d/N)}
=\frac{1}{\pi^2d^2}+O(N^{-2}),
$$

因为 $x$ 从 0 到 $\pi/4$ 时 $x^2/\sin^2x-1=O(x^2)$。乘权 $d$ 后误差求和为 $O(\ell^2/N^2)$。在 $\ell<d\le N/2$ 区间，$\sin(\pi d/N)\ge2d/N$，总贡献不超过常数乘 $\ell\sum_{d>\ell}d^{-2}$，一致有界。由此方差为

$$
\frac{2}{\pi^2}\sum_{d=1}^\ell\frac{\sin^2(\pi r d/N)}{d}+O(1).
$$

用 $2\sin^2v=1-\cos(2v)$ 拆开。几何级数保证 $\sum_{d=1}^k\cos(2\pi r d/N)$ 的绝对值对 $k$ 一致不超过 $1/\sin(\pi\eta)$；按差分对 $1/d$ 求和便得余弦加权和一致有界。剩下的调和和为 $\log\ell+O(1)$，这就完成了证明。∎

## 习题

<div data-mb-exercise="ch38-ex01">

求 $N=8,r=4$ 时，位置 0 与 2 的留点指示协方差，以及位置 0 与 1 的留点指示协方差。两个距离都在同一圆周上，为什么结果可以不同？

</div>

<div data-mb-exercise="ch38-ex02">

对两个相邻位置组成的窗口，使用指示变量公式求其计数方差（用 $r/N$ 和 $|K(0,1)|$ 表示）。再从跨窗口边界的公式验证。

</div>

<div data-mb-exercise="ch38-ex03">

取 $N=12,\ell=3$，写出 $d=1,2,3,4,6,11$ 的 $w_\ell(d)$。用集合交集解释 $d=11$ 与 $d=1$ 为什么相等。

</div>

<div data-mb-exercise="ch38-ex04">

令 $r=1$。直接求 $M_B$ 的分布及方差，并说明为什么这不与命题 38.1 的对数公式矛盾。

</div>

<div data-mb-exercise="ch38-ex05">

设 $a_d=\cos(2\pi r d/N)$，$A_k=\sum_{d=1}^k a_d$。用分部求和严格证明：若所有 $|A_k|\le M$，则所有 $\left|\sum_{d=1}^\ell a_d/d\right|\le M$。

</div>
