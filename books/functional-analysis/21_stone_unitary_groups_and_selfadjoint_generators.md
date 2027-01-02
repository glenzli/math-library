# 第二十一章　每个向量都连续演化，为什么生成元仍可能无界

考虑第 $n$ 个坐标乘以 $e^{int}$ 的酉算子族。每个固定的平方可和向量的轨道连续，但由于高频分量的作用，算子族未必在算子范数拓扑下连续。生成元的强导数也未必在所有向量上存在，其定义域是算子描述的组成部分。本章建立强连续酉群与自伴生成元的对应关系。

## 21.1　先从已知的演化读出生成元

设 $\mathcal H$ 为复 Hilbert 空间，$(U_t)_{t\in\mathbb R}$ 是一族酉算子，$U_0=I$、$U_{t+s}=U_tU_s$。强连续指对每个 $x$，$U_t x\to x$ 随 $t\to0$；群性质使同样的连续性在任何时刻成立。定义
$$
D(G)=\left\{x:\lim_{h\to0}\frac{U_hx-x}{h}\text{ 在 }\mathcal H\text{ 中存在}\right\},\qquad
Gx=\lim_{h\to0}\frac{U_hx-x}{h}.
\tag{21.1}
$$

**引理 21.1（稠密定义域、闭性与轨道导数）。** $G$ 稠定义且闭。对 $x\in D(G)$，$U_t x\in D(G)$，$G U_t x=U_t Gx$，并且
$$
\frac{d}{dt}U_t x=U_t Gx,\qquad
U_t x-x=\int_0^t U_s Gx\,ds .
\tag{21.2}
$$

**证明。** 对任意 $x$、$a>0$，令 $x_a=a^{-1}\int_0^a U_sx\,ds$，积分按 Hilbert 空间范数取。利用群性质，$(U_hx_a-x_a)/h$ 是两个长度为 $h$ 的端点积分之差除以 $ah$，随 $h\to0$ 趋于 $(U_a x-x)/a$；负 $h$ 时用有向积分给同一极限。故 $x_a\in D(G)$，而 $x_a\to x$，说明稠密。将固定的有界算子 $U_t$ 与取极限运算交换，得 $G U_t x=U_tGx$；这也给轨道导数及其积分公式。若 $x_j\to x$、$Gx_j\to y$，在 (21.2) 取极限得到 $U_t x-x=\int_0^t U_s y\,ds$，再除以 $t$ 并令 $t\to0$，得 $x\in D(G)$、$Gx=y$。故算子闭。

## 21.2　酉性不只给形式上的伴随关系

**定理 21.2（酉群的生成元是反自伴的）。** 对强连续酉群，$G^*=-G$（连同定义域），因此 $H=-iG$ 是自伴算子。

**证明。** 对 $x,y\in D(G)$，$\langle U_t x,U_t y\rangle$ 恒定；在零点求导得 $\langle Gx,y\rangle=-\langle x,Gy\rangle$，故 $-G\subseteq G^*$。尚需证明反向包含，即伴随算子不具有更大的定义域。

取 $\lambda>0$，定义两个范数积分
$$
R_\pm(\lambda)x=\int_0^\infty e^{-\lambda t}U_{\pm t}x\,dt .
$$
酉性给 $\|R_\pm(\lambda)\|\le1/\lambda$。对加号，
$$
U_h R_+(\lambda)x=e^{\lambda h}\int_h^\infty e^{-\lambda s}U_sx\,ds ;
$$
在 $h=0$ 取差商，得 $G R_+(\lambda)x=\lambda R_+(\lambda)x-x$，即 $\lambda I-G$ 满射。对反向群（生成元为 $-G$）同理得到 $\lambda I+G$ 满射。

对 $y\in D(G^*)$，利用 $\lambda I+G$ 的满射性取 $z\in D(G)$ 使 $(\lambda I+G)z=(\lambda I-G^*)y$。因 $G^*z=-Gz$，于是 $(\lambda I-G^*)(y-z)=0$。该核为 $\operatorname{ran}(\lambda I-G)$ 的正交补，而后者是整个空间，故 $y=z$。因此 $D(G^*)=D(G)$、$G^*=-G$；乘 $-i$ 得 $H^*=H$。上述两个满射性条件用于证明伴随与原算子的定义域相等。

## 21.3　只用有界谱投影，也能为一般自伴算子造出酉群

**定理 21.3（Stone 对应的反向与唯一性）。** 每个自伴算子 $H$ 都生成唯一的强连续酉群，生成元恰是 $iH$，定义域恰为 $D(H)$。

**证明。** 先为 $H$ 构造有界的约化分块。记 $S_\pm=(H\pm iI)^{-1}$，由[第十七章的非实预解界](17_unbounded_adjoint_and_selfadjointness.md)有 $\|S_\pm\|\le1$、$S_+^*=S_-$。预解恒等式给 $S_+-S_-=-2i S_+S_-=-2i S_-S_+$（由相应的预解方程相减得到）。因此 $Q=S_+ S_-$ 为正的有界自伴单射，且 $\|Q\|\le1$；它的值域包含于 $D(H)$，同时
$$
B=HQ=S_--iQ=(S_-+S_+)/2
$$
是有界自伴算子，和 $Q$ 交换。[第十九章的有界 Borel 演算](19_spectral_measures_and_bounded_borel_calculus.md)给 $Q$ 的互相正交的投影
$$
P_j=\mathbf1_{(2^{-j-1},2^{-j}]}(Q),\qquad j=0,1,2,\ldots .
$$
它们强和为 $I$，因为 $\mathbf1_{\{0\}}(Q)$ 是 $\ker Q=\{0\}$ 的投影。$S_\pm,B$ 均与 $P_j$ 交换：与 $Q$ 交换先推出与连续函数演算交换，再用有界连续函数逐点逼近 $\mathbf1_{(c,1]}$（例如 $\min(1,n(z-c)_+)$）的强极限取两个半区间之差。

在 $\mathcal H_j=P_j\mathcal H$ 中，$Q$ 的限制 $Q_j$ 有有界逆（乘子 $1/z$ 在相应谱区间上有界），所以 $\mathcal H_j\subseteq\operatorname{ran}Q\subseteq D(H)$，且 $H_j=H|_{\mathcal H_j}=B|_{\mathcal H_j}\,Q_j^{-1}$ 是两可交换的有界自伴算子的乘积，因而有界自伴。对 $x\in D(H)$，写 $x=S_+ y$，由 $P_j$ 与 $S_+$ 交换、$H S_+=I-iS_+$，得到 $H P_jx=P_j Hx$。所以
$$
D(H)=\left\{x:\sum_j\|H_jP_jx\|^2<\infty\right\},\qquad
Hx=\sum_j H_jP_jx :
\tag{21.3}
$$
一个方向由谱投影的正交性得到，另一方向对有限个分量的部分和应用 $H$ 的闭性。此分解既不要求 $H$ 具有特征向量基，也不依赖一般无界自伴算子的谱表示定理。

利用各分量的有界算子指数，定义 $U_t x=\sum_j e^{itH_j}P_jx$。正交分解使其为酉群；强连续由每块的连续性及 $\|e^{itH_j}x_j-x_j\|\le2\|x_j\|$ 给出。若 $x\in D(H)$，各块差商在零点收敛于 $iH_jP_jx$，并由 $\|(e^{itH_j}-I)P_jx/t\|\le\|H_jP_jx\|$ 支配，故差商在全空间中收敛于 $iHx$。反过来若差商强收敛，则投影到每块得极限分量必是 $iH_jP_jx$，它们必须平方可和，故由 (21.3) 有 $x\in D(H)$。

最后若两个强连续酉群 $U,V$ 有同一生成元 $G=iH$，对于 $x\in D(G)$ 固定 $t$，对 $s\mapsto V_{t-s}U_sx$ 作差商。把增量拆为 $V_{t-s-h}(U_{s+h}x-U_sx)+(V_{t-s-h}-V_{t-s})U_sx$；由酉算子的统一界、强连续性、$U_sx\in D(G)$ 与 (21.2)，两项除以 $h$ 后分别趋于 $V_{t-s}U_sGx$ 与 $-V_{t-s}G U_sx$，恰好抵消。两端相等给 $V_t x=U_t x$；用定义域稠密及算子有界推广到全空间。结合定理 21.2 即得双向对应。[下一章](22_contraction_semigroups_and_hille_yosida_approximation.md)将去掉反向时间，改用正实轴的预解来识别收缩演化。

## 习题

<div data-mb-exercise="ch21-ex01">

**习题 21.1。** 令 $a_n$ 为无界实序列，在 $\ell^2$ 上逐坐标定义 $(U_t x)_n=e^{ita_n}x_n$。证明它强连续，求生成元及其定义域，并构造 $t_j\to0$ 使 $\|U_{t_j}-I\|=2$。

</div>

<div data-mb-exercise="ch21-ex02">

**习题 21.2。** 对任一强连续酉群与任意向量 $x$，求 $x_a=a^{-1}\int_0^aU_sx\,ds$ 的生成元值并给其范数上界。具体解释为何在 $a_n=n$ 的对角例里，$x_n=1/n$ 虽不在定义域，$x_a$ 却在。

</div>

<div data-mb-exercise="ch21-ex03">

**习题 21.3。** 在 $a_n=n$ 的对角酉群中直接求 $R_+(\lambda),R_-(\lambda)$ 的坐标表达及其准确算子范数，比较与 $1/\lambda$ 的一般界。

</div>

<div data-mb-exercise="ch21-ex04">

**习题 21.4。** 若 $U_t$ 的自伴生成元为 $H$（即差商生成元为 $iH$），对常数 $c\in\mathbb R$，求 $U_{ct}$ 的自伴生成元及定义域。应分别处理 $c=0$ 与 $c\ne0$。

</div>

<div data-mb-exercise="ch21-ex05">

**习题 21.5。** 证明强连续酉群在 $t=0$ 算子范数连续，当且仅当自伴生成元有界且定义在全空间。提示：用算子 $J_a:x\mapsto x_a$ 及其与恒等算子的距离。

</div>

[本章习题解答](SOLUTIONS.md#第二十一章)
