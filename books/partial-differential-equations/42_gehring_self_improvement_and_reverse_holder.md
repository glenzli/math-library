# 第四十二章　已知局部平均能彼此控制，为什么能多积分一个小指数

一个函数只有平方可积时，可以在很小的集合上聚集很高的尖峰。现在多给一条信息：在每个小球上，高阶平均可以由同一个函数在稍大球上的低阶平均控制。单看某一个球，这条估计未必显得很强；它真正限制的是尖峰在不同位置和尺度上能够聚集到什么程度。本章用一次停球覆盖把这个限制写成高值尾部的不等式，再从尾部多积分出一个小指数。下一章会把这一工具直接用于可测系数椭圆方程的梯度。

## 42.1 从一个球上的逆向比较出发

记 $A_B h=|B|^{-1}\int_B h$，记 $2B$ 为同心双倍半径球。对非负 $g$，Hölder 不等式给 $A_B g\le (A_B g^q)^{1/q}$，$q>1$。这里假设对每个允许的球 $B$ 另有
$$
                  (A_B g^q)^{1/q}\le A\, A_{2B}g .
 \tag{42.1}
$$
比较的方向反了，右边却也多借了一圈空间；后面每当放大覆盖球，都要检查这个额外的半径。

**定理 42.1（局部 Gehring 自提升）。** 设 $g\ge0$ 且 $g\in L^q(B_{2R})$，$q>1$；假设 (42.1) 对所有 $2B\subset B_{2R}$ 成立。则存在 $\epsilon>0$ 和有限 $C$，只依赖于 $n,q,A$，使
$$
       (A_{B_R} g^{q+\epsilon})^{1/(q+\epsilon)}
       \le C (A_{B_{2R}}g^q)^{1/q}.
 \tag{42.2}
$$
特别地，结论不预设 $g$ 已属于 $L^{q+\epsilon}$。

**证明。** 若 $g$ 的平均 $A_0=A_{B_{2R}}g$ 为零，则 $g=0$ 几乎处处。下设 $A_0>0$。为了在证明中来回借用空间，取 $R\le s<t\le 2R$，所有写成 $B_s,B_t$ 的球都与 $B_{2R}$ 同心。令 $\rho=(t-s)/10$，$\ell_0=(2R/\rho)^n A_0$。

### 停球将高值尾部交给高值质量

给定 $\ell>\ell_0$，取 $x\in B_s\cap\{g>\ell\}$ 的 Lebesgue 点。从 $x$ 出发，足够小的球平均大于 $\ell$；从半径 $\rho$ 到 $t-s$，球都在 $B_t$ 内，且平均不超过 $(2R/\rho)^n A_0=\ell_0$。球平均对正半径连续，因此存在最后一个半径 $r_x\in(0,\rho)$ 使 $A_{B(x,r_x)}g=\ell$，并且所有介于 $r_x$ 与 $t-s$ 的更大半径平均都不超过 $\ell$。乘半径十倍之后，这个上界仍有效：$10r_x<t-s$。

从所有停球中用五倍覆盖引理取两两不交的可数球 $B_i=B(x_i,r_i)$，五倍球 $5B_i$ 覆盖相应的高值点。将 (42.1) 用在 $5B_i$ 上，以及用 $A_{10B_i}g\le\ell$：
$$
 \int_{B_s\cap\{g>\ell\}}g^q
 \le \sum_i \int_{5B_i}g^q
 \le 5^n A^q\ell^q\sum_i|B_i|.
$$
而每个 $B_i$ 的总质量是 $\ell|B_i|$，其中 $\{g\le\ell/2\}$ 上的质量至多占这总质量的一半。因此 $\ell |B_i|\le 2\int_{B_i\cap\{g>\ell/2\}}g$。利用 $B_i$ 不交且在 $B_t$ 内，有
$$
 \int_{B_s\cap\{g>\ell\}}g^q
 \le D\ell^{q-1}\int_{B_t\cap\{g>\ell/2\}}g,\qquad
 D=2\cdot 5^n A^q.
 \tag{42.3}
$$
平均值用在停球上，反向估计用在五倍球上，两者不能偷换。同样不能从五倍球的覆盖推出这些五倍球不交，质量相加用的是原来不交的停球。

### 截止高值后，先把小系数吸收掉

任取 $M>0$，令
$$
 \Phi_M(t)=\int_{B_t}g^q\min(g,M)^\epsilon,\qquad 0<\epsilon\le1 .
$$
当 $M>\ell_0$，将 (42.3) 乘 $\epsilon\ell^{\epsilon-1}$，对 $\ell$ 在 $(\ell_0,M)$ 上积分。以 Tonelli 交换积分，左边变成 $\int_{B_s} g^q(\min(g,M)^\epsilon-\ell_0^\epsilon)_+$。右边不超过
$$
 \frac{D\epsilon}{q+\epsilon-1}
 \int_{B_t}g\,\min(M,2g)^{q+\epsilon-1}
 \le \frac{2^qD\epsilon}{q-1}\,\Phi_M(t).
$$
第二个界来自 $\min(M,2g)\le 2\min(M,g)$ 及 $\min(M,g)^{q-1}\le g^{q-1}$。于是
$$
 \Phi_M(s)
 \le \ell_0^\epsilon\int_{B_{2R}}g^q+\vartheta\Phi_M(t),\qquad
 \vartheta=\frac{2^qD\epsilon}{q-1}.
 \tag{42.4}
$$
若 $M\le\ell_0$，这条不等式直接由 $\Phi_M(s)\le\ell_0^\epsilon\int_{B_{2R}} g^q$ 获得。先截断 $M$ 是为了保证大球上的右边有限，避免试图把两个可能无穷的量相减。

取 $\epsilon$ 足够小，使 $\vartheta 2^{n\epsilon}\le 1/2$。在 (42.4) 中依次用半径 $s_k=2R-R2^{-k}$，$t=s_{k+1}$，$k=0,1,\dots$。由于 $\ell_0=(20R/(t-s))^n A_0$，每次迭代新增的项按 $\vartheta^k 2^{kn\epsilon}$ 衰减，故总和受 $C_0 A_0^\epsilon\int_{B_{2R}}g^q$ 控制。余项 $\vartheta^N\Phi_M(s_N)$ 趋向零，因为固定 $M$ 后 $\Phi_M(s_N)\le M^\epsilon\int_{B_{2R}}g^q$。现在才令 $M\to\infty$，单调收敛给同样的界。将两边换成平均值，再用 $A_0\le(A_{B_{2R}}g^q)^{1/q}$，得到 (42.2)。$\square$

## 42.2 一个模型：多出来的指数的确不一定很大

取 $\alpha>0$，$g(x)=|x|^{-\alpha}$。当 $p\alpha<n$，
$$
             A_{B_r(0)}g^p=\frac{n}{n-p\alpha}\,r^{-p\alpha}.
 \tag{42.5}
$$
在临界 $p\alpha=n$ 时径向积分是 $\int_0^r d\tau/\tau$，已发散。即使满足 (42.1)，当 $\alpha$ 接近 $n/q$ 时，最多只可能再提高一点点。习题会检查这个例子不只对原点中心球成立，也对偏心球成立。此时从原点球计算，反向常数量级至少随 $(n-q\alpha)^{-1/q}$ 发散，因此不与定理依赖于 $A$ 相冲突。

这一工具与上一章的 Moser 迭代不同：这里的每个球一开始就满足固定指数的反向估计，再用测度尾部跨越一个指数；它不等同于把已有估计无限次地升幂。

历史来源可参看 [Gehring 的原始论文](https://doi.org/10.1007/BF02392268)；本章只使用并证明上述局部形式。

## 习题

<div data-mb-exercise="ch42-ex01">

**42.1** 对 $g$ 作常数倍变换和空间平移、伸缩，证明 (42.1) 与 (42.2) 中的常数都无需改变。说明为什么只做 $R=1$ 的证明也足够。

</div>

<div data-mb-exercise="ch42-ex02">

**42.2** 假设一个球 $B$ 的 $g$ 平均正好为 $\ell>0$。证明对任意 $0<\eta<1$，有 $(1-\eta)\ell|B|\le\int_{B\cap\{g>\eta\ell\}}g$。如果把 (42.3) 的 $\ell/2$ 换成 $\eta\ell$，追踪尾部估计的常数如何变动。

</div>

<div data-mb-exercise="ch42-ex03">

**42.3** 不展开 (42.3) 的证明，单独验证对 $q>1$、$0<\epsilon\le1$，
$$
 g\,\min(M,g/\eta)^{q+\epsilon-1}
 \le \eta^{-q}g^q\min(M,g)^\epsilon
 \qquad(0<\eta<1).
$$
给出 $M=+\infty$ 时这条界的精确比例，并说明有限 $M$ 的引入在逻辑上解决了什么问题。

</div>

<div data-mb-exercise="ch42-ex04">

**42.4** 令 $0<\alpha<n/q$。证明 $g(x)=|x|^{-\alpha}$ 在所有欧氏球上满足 (42.1)（常数允许依赖 $n,q,\alpha$）。提示：分别考虑 $|x|\ge4r$ 和 $|x|<4r$ 的 $B_r(x)$。求在包含原点的小球上 $g$ 的可积指数上端点。

</div>

<div data-mb-exercise="ch42-ex05">

**42.5** 设非负有界函数 $\Phi$ 在 $[R,2R)$ 上满足 $\Phi(s)\le K(R/(t-s))^\gamma+\vartheta\Phi(t)$，其中 $K,\gamma>0$、$0<\vartheta<1$。证明，如果选出 $0<\sigma<1$ 使 $\vartheta<\sigma^\gamma$，则 $\Phi(R)\le K(1-\sigma)^{-\gamma}/(1-\vartheta\sigma^{-\gamma})$。用这个更一般的半径划分重看 (42.4)。

</div>

[本章习题解答](SOLUTIONS.md#第四十二章)
