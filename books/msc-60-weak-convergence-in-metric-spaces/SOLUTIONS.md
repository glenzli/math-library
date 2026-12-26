# 习题解答

## 第一章　连续观测怎样控制事件概率

<div data-mb-solution="weak-sol-01-01" data-mb-for="weak-01-01">

**1.1　来回靠近的点质量。** 对每个有界连续函数 $f$，有 $f((-1)^n/n)\to f(0)$，所以 $\mu_n\Rightarrow\delta_0$。当 $n$ 为奇数时，$\mu_n(A)=1$、$\mu_n(B)=0$。当 $n$ 为偶数时，$\mu_n(A)=0$、$\mu_n(B)=1$。两个极限都不存在，但闭集 $A$ 的上极限为 $1=\delta_0(A)$，开集 $B$ 的下极限为 $0=\delta_0(B)$。两者的边界都为 $\{0\}$，在 $\delta_0$ 下有质量 $1$。

开集 $C$ 的边界是 $\{-1,1\}$，故为 $\delta_0$ 的连续性集。从 $n\ge2$ 开始 $\mu_n(C)=1$，收敛到 $\delta_0(C)=1$。

</div>

<div data-mb-solution="weak-sol-01-02" data-mb-for="weak-01-02">

**1.2　厚化闭集的量化估计。** 令 $f(x)=\max(0,1-d(x,F)/\varepsilon)$。有 $\mathbf1_F\le f\le\mathbf1_{F^\varepsilon}$，同时 $\|f\|_\infty\le1$、Lipschitz 常数至多 $\varepsilon^{-1}$。所以以 $C=\max(1,\varepsilon^{-1})$ 归一化后，$f/C$ 属于定义 $D$ 时的测试类。于是

$$
\mu(F)\le\mu f\le\nu f+CD(\mu,\nu)
\le\nu(F^\varepsilon)+CD(\mu,\nu).
$$

测试函数在 $d(x,F)=\varepsilon$ 处取零，故这里可以用严格小于 $\varepsilon$ 定义厚化集。

</div>

<div data-mb-solution="weak-sol-01-03" data-mb-for="weak-01-03">

**1.3　门槛测量。** 输出概率在 $1$ 上的质量为 $\mu_n((a,\infty))$，在 $0$ 上的质量是它的补数。因为 $(a,\infty)$ 的边界只有 $a$，若 $\mu(\{a\})=0$，前一质量收敛到 $\mu((a,\infty))$，后一质量收敛到 $\mu((-\infty,a])$。因此输出弱收敛到 $(g_a)_\#\mu$。

若取 $\mu_n=\delta_{a+1/n}$、$\mu=\delta_a$，每个有界连续输入测试仍收敛，但每个输出都是 $\delta_1$，而 $(g_a)_\#\mu=\delta_0$。门槛 $a$ 正好承载极限的输入质量。

</div>

<div data-mb-solution="weak-sol-01-04" data-mb-for="weak-01-04">

**1.4　可数离散空间。** 给定 $\varepsilon>0$，取 $F=\{0,\ldots,m\}$ 使 $\mu(F)>1-\varepsilon$。逐点收敛使 $\mu_n(F)\to\mu(F)$，所以最终有 $\mu_n(F)>1-2\varepsilon$。有限集上的绝对差之和趋于零。其补集上的绝对差之和至多 $\mu_n(F^c)+\mu(F^c)<3\varepsilon$。让 $\varepsilon\downarrow0$ 得整体绝对差之和趋零。再乘任一有界函数的上确界范数，就控制了该函数在两测度下的积分之差，故得到弱收敛。

这个证明用总质量为 $1$ 将尾部同时控制在有限集之外。若 $\mu_n=\delta_n$，每个点质量都收敛到 $0$，其和为零。每个单点在离散拓扑中都是开闭的。若有弱概率极限，定理 1.1 会令它每个点的概率都为零，与总质量为 $1$ 矛盾。

</div>

<div data-mb-solution="weak-sol-01-05" data-mb-for="weak-01-05">

**1.5　很轻的尾部与很大的矩。** 对有界连续 $f$，

$$
|\mu_nf-f(0)|=\tfrac1n|f(n^2)-f(0)|\le\tfrac2n\|f\|_\infty .
$$

故 $\mu_n\Rightarrow\delta_0$。绝对一阶矩是 $n^2/n=n$。对 $T_R(x)=\min(|x|,R)$，有 $\mu_n T_R=\min(n^2,R)/n$。若先让 $n\to\infty$，对每个 $R$ 读数趋于零，接着让 $R\to\infty$ 仍为零。若先让 $R\to\infty$，先得到 $n$，接着令 $n\to\infty$ 则发散至 $+\infty$。因此有界观测的收敛无法单独控制一阶矩的尾部。

</div>

## 第二章　共同的紧集怎样给出收敛子列

<div data-mb-solution="weak-sol-02-01" data-mb-for="weak-02-01">

**2.1　无限维空间里的一个紧集。** 每个坐标映射 $x\mapsto x_j$ 连续，因为 $|x_j-y_j|\le\|x-y\|_{\ell^2}$。因此坐标闭区间的逆像取交以后，得到 $\ell^2$ 中的闭集 $K$，故 $K$ 在诱导度量下完备。

给定 $\varepsilon>0$，取 $N\ge1$ 使 $2^{-N}/\sqrt3<\varepsilon/2$。对 $x\in K$，

$$
\left(\sum_{j>N}|x_j|^2\right)^{1/2}
\le \left(\sum_{j>N}4^{-j}\right)^{1/2}
=2^{-N}/\sqrt3.
$$

在有限盒子 $\prod_{j=1}^N[-2^{-j},2^{-j}]$ 中取每个坐标可近似到误差 $\varepsilon/(4\sqrt N)$ 内的有限网格。网格点后接零序列，仍在 $K$ 中。任取 $x\in K$，前 $N$ 个坐标的欧氏误差至多 $\varepsilon/4$，尾部 $\ell^2$ 误差小于 $\varepsilon/2$，所以这些点给出有限 $\varepsilon$-网。由引理 2.1，$K$ 紧。

</div>

<div data-mb-solution="weak-sol-02-02" data-mb-for="weak-02-02">

**2.2　空间漏掉了一个极限。** 一致紧性若成立，取 $\varepsilon=1/2$ 可得到含有全部 $q_n$ 的紧集。该集嵌入 $\mathbb R$ 后仍紧，因而包含 $q_n$ 在 $\mathbb R$ 中的极限 $a$，与它属于 $S$ 矛盾。

取 $f(x)=|x-a|$，这是 $S$ 上的有界连续正函数。若有 $\delta_{q_n}\Rightarrow\mu$，便有 $\mu f=\lim_n |q_n-a|=0$。这要求每个 $\{f\ge1/m\}$ 的 $\mu$ 概率为零，因为 $\mu f\ge m^{-1}\mu(f\ge1/m)$。但是这些事件的并等于 $S$，与 $\mu(S)=1$ 矛盾。

</div>

<div data-mb-solution="weak-sol-02-03" data-mb-for="weak-02-03">

**2.3　由加权矩找共同紧集。** 记 $W(x)=\sum_{j\ge1}4^jx_j^2$。它是连续非负有限部分和 $W_N(x)=\sum_{j=1}^N 4^jx_j^2$ 的递增极限，取值在 $[0,\infty]$，所以 Borel 可测。对 $R>0$，$K_R=\{W\le R\}=\bigcap_N\{W_N\le R\}$ 是闭集，且对 $x\in K_R$，

$$
\sum_{j>N} x_j^2\le 4^{-N-1}R,\qquad
|x_j|\le 2^{-j}\sqrt R\quad(j\ge1).
$$

前一估计使尾部在 $K_R$ 上统一趋零，后一估计使每个有限投影落入有界盒子。给定任一球半径，先截断到尾范数小于半径的一半，再对盒子取误差小于另一半的有限网，便得 $K_R$ 全有界。由闭集在完备空间中完备和引理 2.1，$K_R$ 紧。由 $\mu(W>R)\le R^{-1}\int W\,\mathrm d\mu\le M/R$，选 $R\ge\max(1,M/\varepsilon)$ 即统一给出 $\mu(K_R)\ge1-\varepsilon$。

</div>

<div data-mb-solution="weak-sol-02-04" data-mb-for="weak-02-04">

**2.4　紧性允许多个子列极限。** 取 $K_m=\{0,\ldots,m\}$。几何级数求和给出 $\mu_n(K_m^c)=q_n^{m+1}\le(2/3)^{m+1}$。选非负整数 $m$ 使这个上界不超过 $\varepsilon$，有限集 $K_m$ 便有所需性质。

偶子列和奇子列分别恒等于参数 $1/3$、$2/3$ 的几何概率，它们都是弱子列极限。若一列子列含有无限多偶、奇指标，连续性集 $\{0\}$ 的概率将于 $2/3$ 和 $1/3$ 两个值之间反复出现，故无法弱收敛。所以没有其他弱子列极限。

</div>

<div data-mb-solution="weak-sol-02-05" data-mb-for="weak-02-05">

**2.5　把概率质量放到有限网。** 对 $n\ge2$ 用定理 2.3 取紧集 $K_n$，使 $\mu(K_n)\ge1-1/n$。以 $K_n$ 中的点 $x_1,\ldots,x_\ell$ 为球心，用半径 $1/n$ 的开球覆盖 $K_n$。选一个固定的 $x_\star\in S$。定义 $R_n$ 在 $K_n$ 内把 $x$ 送到第一个满足 $d(x,x_i)<1/n$ 的 $x_i$，在 $K_n$ 外送到 $x_\star$。每个选中第 $i$ 个球的原像是 $K_n$ 与第 $i$ 个球相交，再减去前面各球的并，故为 Borel 集。由此 $R_n$ 是有限值 Borel 映射。

令 $\nu_n=(R_n)_\#\mu$。对上确界范数为 $M$、Lipschitz 常数为 $L$ 的有界 Lipschitz 测试 $f$，

$$
|\nu_n f-\mu f|
\le \int_{K_n} Ld(R_n(x),x)\,\mathrm d\mu(x)
+\int_{K_n^c}2M\,\mathrm d\mu(x)
\le \frac{L+2M}{n}.
$$

因此 $\nu_n\Rightarrow\mu$，且每个 $\nu_n$ 只支撑在有限个网点与 $x_\star$ 上。

</div>
