# 第十八章　无穷多条高斯读数，同时移动时怎样计费

前一章把有限张高斯读数表的集合向外推一段，所得概率不小于等质量半空间的概率。若表里有可数无穷行，两份普通样本之间的平方距离却往往是无穷大；把整条样本硬塞进 $\ell^2$ 会丢掉几乎所有概率。本章保留原来的样本空间，只把平方可和用作两份样本之间的位移预算。证明的关键是：每个有限前缀都能在预算内命中目标时，何时能找到同一个无限目标。

## 18.1 先逼近目标，而不是截断样本

令 $\Omega=\mathbb R^{\mathbb N}$，带乘积拓扑和概率 $\mu=\gamma_1^{\otimes\mathbb N}$。对 $x,y\in\Omega$，定义
$$
 d_2(x,y)=\left(\sum_{j\ge1}(x_j-y_j)^2\right)^{1/2}\in[0,\infty].
$$
它允许无穷值。记 $B_2(r)=\{h\in\ell^2:\|h\|_2\le r\}$，把 $A+B_2(r)=\{a+h:a\in A,\ h\in B_2(r)\}$ 作为真正可到达的集合，而不先对 $A$ 取闭包。该定义和[第四章](04_cameron_martin_translations.md)用的是同一类平移；这里不需要写出平移后的密度。

**定理 18.1（可数积上的扩张下界）。** 对 Borel 集 $A\subset\Omega$ 与有限 $r\ge0$，存在 Borel 集 $C\subset A+B_2(r)$ 使
$$
 \mu(C)\ge \Phi\big(\Phi^{-1}(\mu(A))+r\big).
$$
当原质量为 $0,1$ 时按连续极限解释。若 $A$ 紧，则 $A+B_2(r)$ 本身闭；若 $A$ 是有限坐标半空间，扩张不等式精确取等。

**证明。** 先取非空紧集 $K$。令 $\pi_n$ 为前 $n$ 坐标，$C_n=\{x:\operatorname{dist}(\pi_n x,\pi_n K)\le r\}$。$\pi_n K$ 紧，每个 $C_n$ 闭，且 $C_{n+1}\subset C_n$。对于 $x$ 属于全体 $C_n$ 的交集，在 $K$ 内取
$$
 K_n(x)=\left\{y\in K:\sum_{j\le n}(x_j-y_j)^2\le r^2\right\}.
$$
这些是非空的嵌套紧集；任取交集中的 $y$，令 $n\to\infty$ 得 $x-y\in B_2(r)$。反向包含由前段平方和至多全和。所以 $K+B_2(r)=\bigcap_n C_n$ 闭。由[有限维定理 17.3](17_gaussian_isoperimetric_profile_and_semigroup.md)，
$$
 \mu(C_n)\ge\Phi\big(\Phi^{-1}(\gamma_n(\pi_n K))+r\big)
 \ge\Phi\big(\Phi^{-1}(\mu(K))+r\big).
$$
取递减交即可。

一般的 $A$ 使用乘积空间是 Polish 空间、其 Borel 概率内正则这一标准事实。取紧集 $K_m\subset A$ 使 $\mu(K_m)\to\mu(A)$（可取逐次有限并而令它们递增）。当 $\mu(A)>0$ 可忽略空集，从而 $C=\bigcup_m(K_m+B_2(r))$ 可测并有所需质量；$\mu(A)=0$ 取空集。这个论证不依赖任意 Borel 集的代数扩张仍为 Borel 集。对有限坐标半空间 $A=\{x:v\cdot\pi_m x\le b\}$、$|v|=1$，投影上必要的是 $v\cdot\pi_m x\le b+r$，而沿着 $-v$ 的位移足以实现，因此扩张正是此新半空间。

有限前缀不能任意代替 $A$。例如有限支撑序列集合在每个前缀上的投影都是全空间，但它的 $B_2(r)$ 扩张仍在 $\ell^2$ 里。独立标准正态读数几乎必然有无穷多项绝对值至少 $1$，所以 $\mu(\ell^2)=0$。关键不是前缀的数目，而是紧性允许把前缀见证合成同一个见证。

## 18.2 分位点告诉我们多大变化不寻常

**推论 18.2（平移 Lipschitz 观测）。** 若实值 Borel 函数 $F$ 满足 $|F(x+h)-F(x)|\le L\|h\|_2$ 对所有 $x\in\Omega$、$h\in\ell^2$ 成立，则 $L>0$ 时，对 $r\ge0$、$s\in\mathbb R$，
$$
 \mu(F\le s+Lr)\ \ge\
 \Phi\big(\Phi^{-1}(\mu(F\le s))+r\big).
$$
若 $m$ 是任意中位数，则分别有
$$
 \mu(F>m+Lr)\le1-\Phi(r),\qquad
 \mu(F<m-Lr)\le1-\Phi(r).
$$
放大后的梯度尺度 $L$ 不能一般性缩小。若 $L=0$，则 $F$ 几乎处处为常数。

**证明。** 对 $A=\{F\le s\}$ 使用定理 18.1；任何预算内的平移都落在 $\{F\le s+Lr\}$。取 $s=m$ 并分别应用于 $F,-F$，得到双侧各自的界。$F(x)=Lx_1$ 取等。若 $L=0$，第一条证明同样有效，左边此时不随 $r$ 变；令 $r\to\infty$ 知每个阈值的分布函数只能为 $0$ 或 $1$，而 $F$ 是实值，故分布集中于一点。此结论是几乎处处结论，例如依赖无穷尾部的零概率异常序列仍可取不同值。

用 $q_p=\inf\{s:\mu(F\le s)\ge p\}$ 表示左分位点，$0<p<1$。分布函数右连续，故 $\mu(F\le q_p)\ge p$。取 $0<a<b<1$ 和 $r=\Phi^{-1}(b)-\Phi^{-1}(a)$，推论直接给
$$
 q_b-q_a\le L\big(\Phi^{-1}(b)-\Phi^{-1}(a)\big).
$$
这个宽度结论允许原分布有点质量，不需要在分位点附近定义密度。

## 18.3 送回 Hilbert 空间时，按哪些方向计费

**推论 18.3（迹类协方差与浓缩尺度）。** 设 $X$ 是实可分 Hilbert 空间 $H$ 上均值为 $m_0$、协方差为非负迹类算子 $Q$ 的高斯向量。定义位移空间 $\mathcal H_Q=\operatorname{Ran}Q^{1/2}$，以
$$
 \|h\|_{\mathcal H_Q}=\inf\{\|v\|_H:Q^{1/2}v=h\}
$$
计费。若 Borel 观测 $f:H\to\mathbb R$ 对这些平移的 Lipschitz 常数至多 $L$，则 $f(X)$ 的中位数与分位点满足推论 18.2。同样，如果 $f$ 对 $H$ 范数有 Lipschitz 常数 $\ell$，可取 $L=\ell\sqrt{\|Q\|_{\mathrm{op}}}$。对线性观测 $f(z)=\langle u,z\rangle$，其精确位移尺度为 $\sqrt{\langle u,Qu\rangle}$。

**证明。** 取 $Q$ 的正本征值 $\lambda_j$ 和对应正交向量 $e_j$；有限秩时补入不用的正态变量。由 $\sum_j\lambda_j<\infty$，集合 $E=\{x:\sum_j\lambda_jx_j^2<\infty\}$ 有全概率。用部分和定义 Borel 映射 $T(x)=m_0+\sum_j\sqrt{\lambda_j}x_je_j$ 于 $E$；所得律与 $X$ 相同，因为每个连续线性观测都是具有相同均值和方差的高斯。$E$ 对 $\ell^2$ 平移不变，那里 $T(x+h)-T(x)=\sum_j\sqrt{\lambda_j}h_je_j$，其位移范数是正本征坐标上的 $\ell^2$ 范数，不大于 $\|h\|_2$。于是把 $f\circ T$ 在 $E^c$ 定义为常数后满足推论 18.2 的条件。$Q=0$ 时 $X=m_0$ 几乎处处，不必构造。对一般范数 Lipschitz 观测，用 $\|Q^{1/2}v\|\le\sqrt{\|Q\|_{\mathrm{op}}}\|v\|$；对线性观测，在 $\|v\|\le1$ 上，$\langle u,Q^{1/2}v\rangle=\langle Q^{1/2}u,v\rangle$ 的最大绝对值正是 $\|Q^{1/2}u\|$。

例如在 $H=\ell^2$、$\lambda_j=4^{-j}$ 时，位移 $2^{-j}e_j$ 的普通范数趋向零，但位移范数一直等于 $1$。它每次都移动了那个坐标的一个标准差；若只把普通长度当成噪声尺度，就会误判后段坐标的变化。

## 习题

[查看本章题解](SOLUTIONS.md#第十八章)

<div data-mb-exercise="ch18-ex01">

**练习 18.1（把读数截回箱子）。** 令 $K=\prod_{j\ge1}[-j,j]$。证明 $K$ 紧且 $\mu(K)>0$，并写出 $K+B_2(r)$ 的一个不含存在量词的坐标判据。这个判据也要涵盖代价是无穷大的样本。

</div>

<div data-mb-exercise="ch18-ex02">

**练习 18.2（看起来每个前缀都可行）。** 取有限支撑序列集合 $S\subset\Omega$。证明 $S$ 是 Borel 集、每个 $\pi_nS$ 都是全空间，并精确求 $S+B_2(r)$ 在 $r>0$ 时是什么集合及其概率。与 $r=0$ 比较。

</div>

<div data-mb-exercise="ch18-ex03">

**练习 18.3（观测方向决定尺度）。** 在 $H=\ell^2$ 上设 $\lambda_j=4^{-j}$，取 $f(z)=z_2+z_3$，$X$ 中心高斯。算通过普通范数 Lipschitz 常数得到的尺度，再算精确位移尺度、达到它的单位预算 $h$，以及 $f(X)$ 的 $10\%$ 到 $90\%$ 分位宽度。

</div>

<div data-mb-exercise="ch18-ex04">

**练习 18.4（取最坏读数仍能控制分位点）。** 令 $F(x)=\max(x_1,x_2)$。算其最小平移 Lipschitz 常数和所有左分位点。对 $0<a<b<1$ 写出本章给的宽度上界及实际宽度，最后给出 $F$ 超过其中位数加 $r$ 的精确概率。

</div>

<div data-mb-exercise="ch18-ex05">

**练习 18.5（冻结坐标不能用预算打开）。** 令 $Q=\operatorname{diag}(9,1,0)$、$m_0=(0,0,5)$ 于 $\mathbb R^3$。求 $\mathcal H_Q$ 和位移范数。对 $f(z)=z_1+2z_2+100z_3$，求中位数和精确尺度；再比较半空间 $\{z: z_3\le4\}$ 的位移扩张和普通欧氏半径 $1$ 扩张在 $X$ 下的质量。

</div>
