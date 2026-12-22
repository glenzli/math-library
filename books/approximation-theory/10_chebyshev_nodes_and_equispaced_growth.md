# 第十章　把点布在端部附近，能少放大多少误差

在尺上等间距作标记很自然，却未必适合插值。把一串等角度的点投到直径上，点反而在两端挤得更紧。这里要量出这两种排法在误差上相差多少：余弦投影允许我们按角度层层数邻点，而等距点仅靠近端点的一次评估就能暴露很大的放大率。最后还要区别两件事：最坏的节点误差会放大多少，以及固定一个函数不断加节点时，它的插值是否收敛。

## 10.1 等角度不等于等间距

令 $N\ge1$ 是节点数，取 Chebyshev 根节点
$$
\theta_j=\frac{(j+1/2)\pi}{N},\qquad
x_j=\cos\theta_j,\qquad j=0,\ldots,N-1 .
$$
它们正是第三章的 $T_N$ 的零点。这一节的插值多项式次数至多 $N-1$；不是把余弦投影的两个端点再加进来。记 $H_m=\sum_{j=1}^m j^{-1}$（$H_0=0$）。

**定理 10.1（Chebyshev 根节点的对数稳定性）。** 在 $[-1,1]$ 上取上述 $N$ 个根节点，记第九章的 Lebesgue 常数为 $\Lambda_{N-1}^{\mathrm{Ch}}$。则
$$
\frac{\sqrt2}{\pi}\, H_{\lfloor(N-1)/2\rfloor+1}
\ \le\ \Lambda_{N-1}^{\mathrm{Ch}}\ \le\ \pi+4H_{N-1}. \tag{10.1}
$$
特别地，其增长量级为 $\log(N+1)$；这里的常数不求最优。

**证明。** 由 $T_N(\cos\theta)=\cos(N\theta)$ 可求出 $T_N'(x_j)=N(-1)^j/\sin\theta_j$。因此对 $t=\cos\theta$ 不是节点的情形，Lagrange 基函数满足
$$
|\ell_j(t)|=\frac{|\cos(N\theta)|\sin\theta_j}{N\,|\cos\theta-\cos\theta_j|}. \tag{10.2}
$$
这里可直接用 $\ell_j(t)=T_N(t)/((t-x_j)T_N'(x_j))$，因为右式在其余根为零、在 $x_j$ 的连续延拓为一，次数至多 $N-1$。

先证上界。用余弦差公式，并在 $\theta$ 的范围 $[0,\pi]$ 内估计
$$
\sin\left(\frac{\theta+\theta_j}{2}\right)
\ge \min\{\sin(\theta_j/2),\cos(\theta_j/2)\},
$$
因为正弦函数在 $[0,\pi]$ 上凹，其在这段子区间的最小值在端点。配合 $\sin\theta_j=2\sin(\theta_j/2)\cos(\theta_j/2)$，得到
$$
\frac{\sin\theta_j}{|\cos\theta-\cos\theta_j|}
\le \frac{1}{|\sin((\theta-\theta_j)/2)|}
\le \frac{\pi}{|\theta-\theta_j|}.
$$
后一步用 $\sin u\ge 2u/\pi$ 对 $0\le u\le \pi/2$ 成立。选离 $\theta$ 最近的角节点 $\theta_{j_*}$，则 $|\theta-\theta_{j_*}|\le\pi/(2N)$。对最近的那一项，利用 $\cos(N\theta_{j_*})=0$ 和导数模至多 $N$，可从（10.2）得 $|\ell_{j_*}(t)|\le\pi$。对其余项，若 $|j-j_*|=s\ge1$，则角距至少是 $(s-\tfrac12)\pi/N$，配上 $|\cos(N\theta)|\le1$，给出 $|\ell_j(t)|\le1/(s-\tfrac12)\le2/s$。每个 $s$ 最多两项，所以求和得到 $\pi+4H_{N-1}$。若 $t$ 本身是节点，$L_{N-1}(t)=1$，也满足上界。

再取 $t=1$（即 $\theta=0$），式（10.2）的第 $j$ 项为 $N^{-1}\cot(\theta_j/2)$。保留 $\theta_j\le\pi/2$ 的项，有 $\cot(\theta_j/2)\ge\sqrt2/\theta_j$，因为分子至少为 $1/\sqrt2$，分母至多为 $\theta_j/2$。这些指标从 $0$ 到 $\lfloor(N-1)/2\rfloor$，且 $1/(j+1/2)\ge1/(j+1)$，故端点处的和至少为（10.1）的左端。最后用积分和的比较 $\log(m+1)\le H_m\le1+\log m$（$m\ge1$），得增长量级。

**推论 10.2（逼近速度怎样传给插值）。** 若 $E_{N-1}(f)=O(N^{-\alpha})$ 对某个 $\alpha>0$ 成立，则 $N$ 个 Chebyshev 根节点的无噪声插值满足
$$
\|f-I_{N-1}f\|_\infty=O\big(N^{-\alpha}\log(N+1)\big).
$$

**证明。** 将定理 10.1 的上界代入（9.1），取 $\delta_j=0$。例如第五章的 Jackson 定理给 Hölder-$\alpha$ 函数的 $O(N^{-\alpha})$ 最佳误差（$0<\alpha\le1$），因此这类函数有上述插值收敛率。这个结论不是说每一个连续函数的最佳误差都够快。

## 10.2 等距点的长乘积给出指数下界

**定理 10.3（等距插值的 Lebesgue 常数下界）。** 在任意非退化闭区间上，用含两端点的 $n+1$ 个等距节点（$n\ge1$），则
$$
\Lambda_n^{\mathrm{eq}}\ge\frac{2^{n-1}}{n(n+1)}. \tag{10.3}
$$

**证明。** 用练习 9.4 的仿射变换，把区间改成 $[0,n]$、节点改成 $0,1,\ldots,n$。记 $W(t)=\prod_{j=0}^n(t-j)$。在第一个小区间的中点 $t=1/2$，
$$
|W(1/2)|=\frac{n!}{2}\prod_{k=1}^n\left(1-\frac1{2k}\right)
\ge\frac{n!}{2(n+1)}.
$$
下界用每项 $1-\frac1{2k}\ge\frac{k}{k+1}$，相乘恰好望远镜。又有 $|W'(j)|=j!(n-j)!$ 且 $|1/2-j|\le n$ 对所有 $j$ 成立，于是
$$
L_n(1/2)=\sum_{j=0}^n\frac{|W(1/2)|}{|1/2-j|\,|W'(j)|}
\ge\frac{1}{2n(n+1)}\sum_{j=0}^n\binom nj
=\frac{2^{n-1}}{n(n+1)}.
$$
因为 $\Lambda_n^{\mathrm{eq}}$ 是全区间的最大值，就得到结论。

定理只用了一个近端点的评估位置，没有要找到 $L_n$ 的最大点。它也足以区分两种不同问题：一是有界数据被放大多少，二是某个固定的连续函数随节点数增加会不会收敛。下一条结论把第一种不稳定性确实连到第二种失败。

**命题 10.4（存在等距插值发散的连续函数）。** 在固定的非退化闭区间 $J$ 上，对每个 $n\ge1$ 使用 $n+1$ 个等距节点。存在 $f\in C(J)$，使 $\sup_n\|I_n f\|_\infty=+\infty$。

**证明。** 可直接由定理 10.3 与一致有界原理得到。也可以把这一推理展开：令
$$
F_k=\{f\in C(J):\ \|I_n f\|_\infty\le k\text{ 对所有 }n\ge1\},
\quad k=1,2,\ldots .
$$
因每个 $I_n$ 都连续，$F_k$ 是闭集。若所有 $f$ 的插值多项式序列范数有界，则这些闭集盖住 Banach 空间 $C(J)$。Baire 定理于是给某个 $F_k$ 含一个开球 $B(f_0,r)$。对任意 $\|g\|_\infty\le1$，$f_0+\frac r2g$ 与 $f_0$ 都在这个集合，线性性给 $(r/2)\|I_ng\|_\infty\le2k$。所以全部 $\|I_n\|\le4k/r$，与（10.3）及定理 9.2 矛盾。所求 $f$ 因而存在。这里只给出存在性，不指定经典 Runge 反例的函数形式，也不是说所有函数都发散。

## 习题

[查看本章题解](SOLUTIONS.md#第十章)

<div data-mb-exercise="ch10-ex01">

**10.1** 取 $N=3$ 个 Chebyshev 根节点。利用（10.2）的端点表达精确算 $L_2(1)$，并与三个节点上的值比较。

</div>

<div data-mb-exercise="ch10-ex02">

**10.2** 证明对 $N$ 个 Chebyshev 根节点，重心插值可以使用权重 $w_j=(-1)^j\sin\theta_j$。说明哪些因子不必保留。

</div>

<div data-mb-exercise="ch10-ex03">

**10.3** 在 $[0,3]$ 取等距节点 $0,1,2,3$。直接算 $L_3(1/2)$，用它给 $\Lambda_3^{\mathrm{eq}}$ 一个下界，并与（10.3）在 $n=3$ 的下界比较。

</div>

<div data-mb-exercise="ch10-ex04">

**10.4** 使用 $N$ 个 Chebyshev 根节点。设 $E_{N-1}(f)\le A\rho^{-N}$，其中 $\rho>1$，节点误差最大值是 $\delta_N=o(1/\log(N+1))$。证明含噪插值仍一致收敛；若无噪，任给 $1<\rho'<\rho$，证明插值误差为 $O((\rho')^{-N})$。

</div>

<div data-mb-exercise="ch10-ex05">

**10.5** 在 $C(J)$ 中证明：等距插值范数无界的函数、以及等距插值一致收敛的函数，各自都在一致范数下稠密。解释这两条结论为什么不矛盾。

</div>
