# 第一章　把积分换成有限次读数

积分方程中的未知函数既出现在每一点的左侧，也出现在遍及区间的积分里。把积分换成中点求积以后，右侧只需要未知函数在有限个中点的值。先求这些值，再把它们代回整个区间，就得到一个连续函数近似。本章解释每一步为何成立，并辨认固定函数上的求积精度怎样与整个算子单位球上的行为不同。

## 1.1 从连续核到节点方程

取 $I=[0,1]$，令 $X=C(I;\mathbb C)$，范数为 $\|u\|_\infty=\sup_{x\in I}|u(x)|$。一致 Cauchy 的连续函数列具有连续极限，故 $X$ 完备。给定连续核 $k:I\times I\to\mathbb C$，定义

$$
(Ku)(x)=\int_0^1 k(x,y)u(y)\,dy .
$$

记 $M=\sup_{x,y\in I}|k(x,y)|$。核在紧正方形上一致连续，所以 $Ku$ 连续，且 $\|Ku\|_\infty\le M\|u\|_\infty$。考虑第二类积分方程

$$
u(x)-\lambda(Ku)(x)=g(x),\qquad x\in I,
$$

其中 $g\in X$、$\lambda\in\mathbb C$。对正整数 $N$，把 $I$ 等分成 $N$ 个长度为 $1/N$ 的小区间，第 $j$ 个中点记为 $\tau_j=(j-1/2)/N$。定义 **Nyström 算子**

$$
(K_Nu)(x)=\frac1N\sum_{j=1}^N k(x,\tau_j)u(\tau_j).
$$

它是连续线性算子，范数至多 $M$，且值域被有限个函数 $k(\cdot,\tau_j)$ 张成。

<a id="nystrom-node-system"></a>

**命题 1.1（节点方程与连续重建）。** 连续函数 $u_N$ 满足 $(\mathrm{Id}-\lambda K_N)u_N=g$，当且仅当其节点值 $v_j=u_N(\tau_j)$ 满足

$$
v_i-\frac{\lambda}{N}\sum_{j=1}^N k(\tau_i,\tau_j)v_j=g(\tau_i),
\qquad 1\le i\le N,
$$

且 $u_N(x)=g(x)+\frac{\lambda}{N}\sum_{j=1}^N k(x,\tau_j)v_j$。因此节点解与连续近似解之间一一对应。

**证明。** 若有连续解，在每个中点评价积分方程即得节点方程，把其节点值再代回右侧便得重建式。反之，用节点解定义重建函数，它是有限个连续函数的线性组合再加 $g$，且在每个 $\tau_i$ 的值恰为 $v_i$。于是 $K_Nu_N$ 代入的就是这组节点值，重建式成为所求方程。两个过程互为逆。$\square$

例如取 $k(x,y)=x+y$。$K_Nu$ 只依赖节点平均 $N^{-1}\sum_j u(\tau_j)$ 和加权节点平均 $N^{-1}\sum_j \tau_j u(\tau_j)$。节点矩阵有 $N$ 行，但全区间上的积分项始终是一个一次函数。

<a id="nystrom-consistency-collective-compactness"></a>

## 1.2 哪一种收敛可以从求积公式得到

一族算子称为**集体紧**，如果所有算子作用于同一个单位球所得的像的并集具有紧闭包。这个条件控制从各个不同离散网格上选出的函数列，因而比只知道每个 $K_N$ 的值域有限维多了一项统一要求。

**定理 1.2（逐输入收敛与集体紧性）。** 对每个固定 $u\in X$，有 $\|K_Nu-Ku\|_\infty\to0$。此外，$K$ 是紧算子，整个族 $(K_N)_{N\ge1}$ 集体紧。

**证明。** 固定 $u$ 后，函数 $(x,y)\mapsto k(x,y)u(y)$ 在 $I^2$ 上一致连续。令

$$
\omega_u(\eta)=
\sup_{\substack{x,y,z\in I\\|y-z|\le\eta}}
|k(x,y)u(y)-k(x,z)u(z)|.
$$

第 $j$ 个小区间上的积分可与用中点值乘长度比较，差的绝对值至多 $N^{-1}\omega_u(1/(2N))$。求和得到 $\|K_Nu-Ku\|_\infty\le\omega_u(1/(2N))\to0$。

另一方面，对 $\|u\|_\infty\le1$，$Ku$ 和所有 $K_Nu$ 的范数都至多 $M$。若 $x,x'\in I$，这两类输出在 $x,x'$ 的值之差都至多

$$
\sup_{y\in I}|k(x,y)-k(x',y)|,
$$

因为积分的区间长度为一，求积权重也非负且总和为一。所得像因此一致有界且等度连续。

对任何这类函数列，先从有理点的取值逐个选收敛子列，再取对角子列，使每个有理点上的值都收敛。等度连续使任意给定误差都可先在有限个有理点组成的细网上控制，再把控制传播到区间的其余点。对角子列于是关于一致范数 Cauchy，极限属于 $X$。若起初取的是闭包中的一个函数列，可给第 $m$ 项找一个距离小于 $1/m$ 的原像族成员，再对后者用同一论证。于是闭包中的每个序列有收敛子列，闭包在度量空间中紧。分别应用于 $K$ 的像和 $(K_N)$ 的像之并，得到所需结论。$\square$

## 1.3 为什么单位球上的最坏误差仍可很大

取 $k(x,y)=1$。此时 $K$ 和 $K_N$ 都把函数变为常函数，输出分别为连续平均与节点平均。二者范数都为一，故 $\|K_N-K\|\le2$。

固定 $N$ 与 $\delta>0$，定义

$$
u_\delta(y)=1-2\max_{1\le j\le N}(1-|y-\tau_j|/\delta)_+ .
$$

它是连续函数，$\|u_\delta\|_\infty\le1$，每个节点处均为 $-1$。在节点的 $\delta$ 邻域之外则等于 $1$。这些邻域在 $I$ 上总长度至多 $2N\delta$，故 $\int_0^1u_\delta(y)\,dy\ge1-4N\delta$。于是 $K_Nu_\delta=-1$，两种输出之差至少为 $2-4N\delta$。令 $\delta\downarrow0$ 得 $\|K_N-K\|=2$，对每个 $N$ 都成立。

一致求积误差能否小，取决于输入变化的速度。定理 1.2 中的输入 $u$ 固定，刚才的 $u_\delta$ 却可以围绕当前网格任意尖锐地变化。第二章将直接使用集体紧性来获得解的稳定性。

## 习题

<div data-mb-exercise="nystrom-01-linear-kernel">

**1.1　只计算两个平均。** 对 $k(x,y)=x+y$ 和 $u(y)=y$，求 $Ku$、$K_Nu$ 与它们的一致范数差。可先计算 $\frac1N\sum_j\tau_j$ 和 $\frac1N\sum_j\tau_j^2$。

</div>

<div data-mb-exercise="nystrom-01-exponential-kernel">

**1.2　把范数与等度连续界算出来。** 对 $k(x,y)=e^{xy}$，求 $\|K\|$ 与 $\|K_N\|$。证明对所有 $\|u\|_\infty\le1$，$Ku$ 和 $K_Nu$ 都关于 $x$ 为 $e/2$-Lipschitz。

</div>

<div data-mb-exercise="nystrom-01-nonuniform-mesh">

**1.3　让网格变得不均匀。** 把 $I$ 分成任意有限个子区间，以各区间的长度作为权重，并任取一个本区间内的节点。证明如果最大区间长度趋于零，则定理 1.2 的两条结论对这族新算子仍成立。

</div>

<div data-mb-exercise="nystrom-01-constant-kernel-equation">

**1.4　把一个节点系统完全解出来。** 令 $k=1$、$g(x)=x$。对 $\lambda\ne1$ 求连续方程与 Nyström 方程的解，并比较两者。对 $\lambda=1$ 判断两个方程是否有解。

</div>

<div data-mb-exercise="nystrom-01-compact-inputs">

**1.5　在怎样的一族输入上可以统一收敛。** 设 $A$ 是 $X$ 中的非空紧集。证明 $\sup_{u\in A}\|K_Nu-Ku\|_\infty\to0$。解释第一章的常数核反例为何没有与这一结论发生冲突。

</div>
