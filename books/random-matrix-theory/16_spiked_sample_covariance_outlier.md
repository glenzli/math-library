# 第十六章　总体协方差里的尖峰，何时把样本谱顶推开

同一组测量中，某个方向的真实方差比别处稍高，最大样本特征值却未必会显眼。原因不是这个方向在取样时消失了：当变量数和样本数同时增长时，纯白噪声的最大样本方差本身就已经大于一。要辨认一座孤峰，必须先弄清噪声最高能到哪里，以及多大的真实方差才会在那道边缘之外留下可见间隙。本章用一个只有一条特殊方向的高斯模型把这两个问题分开。关键一步不是给样本矩阵直接加一个方向，而是交换两项矩阵乘积，让总体协方差中的乘法扰动变成一个可以解方程的秩一项。

## 16.1　交换乘积，把问题化成秩一方程

令 $p=p_n$，且 $p/n\to\gamma\in(0,\infty)$。$A$ 是 $p\times n$ 矩阵，元素独立服从 $\mathcal N(0,1)$；用同一份数据定义
$$
W=\frac{AA^\mathsf T}{n},\qquad
\Sigma=I+\theta uu^\mathsf T,\qquad
S=\Sigma^{1/2}W\Sigma^{1/2},
$$
其中 $u=u_n$ 是确定的单位向量，$\theta>0$ 固定。$\Sigma$ 沿 $u$ 的方差是 $1+\theta$，而不是 $\theta$；后者只表示超出背景的部分。$S$ 采用已知零均值的协方差定义，不再减样本均值。记 $W$ 的最大特征值为 $\lambda_1(W)$，记 $S$ 的为 $\lambda_n$。

**命题 16.1（乘法模型的秩一化）。** 令 $T=\Sigma^{1/2}W^{1/2}$、$w=W^{1/2}u$，则 $S=TT^\mathsf T$ 与
$$
\widetilde S=T^\mathsf T T=W+\theta ww^\mathsf T
$$
有相同特征值，包括重数。几乎必然有 $\lambda_n>\lambda_1(W)$，且 $\lambda_n$ 是以下方程在该谱边右侧的唯一根：
$$
\theta g_n(z)=1,\qquad
g_n(z)=u^\mathsf TW(zI-W)^{-1}u
=\sum_i\frac{\lambda_i(W)|\langle q_i,u\rangle|^2}{z-\lambda_i(W)}.
\tag{16.1}
$$
这里 $(q_i)_i$ 是 $W$ 的一组标准正交特征向量。

**证明。** 两个乘积的谱都是 $T$ 的奇异值平方；即使 $W$ 有核，这两个同阶方阵的零特征值也有相同重数。对任意 $z>\lambda_1(W)$，特征方程 $(zI-W)v=\theta w(w^\mathsf T v)$ 的非零解必有 $w^\mathsf T v\ne0$，于是左乘 $w^\mathsf T(zI-W)^{-1}$ 得 (16.1)。反之若 (16.1) 成立，$v=(zI-W)^{-1}w$ 就是非零特征向量。

$W$ 在正交共轭下不变：对任何正交矩阵 $Q$，$QA$ 的各列仍是独立标准高斯。因此，$u$ 在 $W$ 顶端特征空间的投影长度，与把 $u$ 换成独立均匀球面向量时同分布，论证同[第十四章引理 14.1](14_goe_directional_spectral_concentration.md)。给定 $W$，均匀球面向量落在该非零特征空间的正交补的概率为零。顶端特征值几乎必然为正，故 $g_n$ 随 $z$ 从 $\lambda_1(W)$ 向右增长而严格由 $+\infty$ 降至零。唯一根就是 $\widetilde S$ 与 $S$ 的最大特征值。事实上，若 $p\ge2$，取 $w^\perp$ 应用极小极大原理还可得 $\lambda_2(S)\le\lambda_1(W)$。

## 16.2　先读出白噪声的谱边，再读方向谱

记 $a=(1-\sqrt\gamma)^2$、$b=(1+\sqrt\gamma)^2$，[第五章](05_marchenko_pastur_law_and_zero_atom.md)的经验谱极限为 Marchenko–Pastur 测度 $\mu_\gamma$。它在 $(a,b)$ 内有正密度；当 $\gamma>1$ 时另有质量 $1-1/\gamma$ 在零点。经验测度的极限本身不排除一两个跑得很远的特征值，因此白噪声的上边缘还需另证。

**引理 16.2（白噪声顶点与外部读数）。** $\lambda_1(W)\to b$ 依概率。对任意固定实数 $z>b$，$g_n(z)$ 以及
$$
H_n(z)=u^\mathsf T W(zI-W)^{-2}u
$$
分别依概率趋于
$$
g(z)=\int\frac{x}{z-x}\,d\mu_\gamma(x),\qquad
H(z)=\int\frac{x}{(z-x)^2}\,d\mu_\gamma(x)=-g'(z).
\tag{16.2}
$$
如果 $z$ 尚未位于样本谱右侧，可以在该事件上任意定义这两个随机读数，不改变结论。

**证明。** 经验谱在 $(b-\varepsilon,b)$ 内的一个非负连续测试积分收敛到正数，这给出 $\lambda_1(W)>b-\varepsilon$ 的概率趋于一。上界由高斯比较给出：对单位 $x,y$ 比较过程 $x^\mathsf TAy$ 和 $g^\mathsf Tx+h^\mathsf Ty$，其中 $g,h$ 是独立标准高斯向量。第二个过程的增量方差减去第一个的增量方差等于
$$
2(1-\langle x,x'\rangle)(1-\langle y,y'\rangle)\ge0.
$$
在有限网格上应用[第八章](08_goe_extreme_eigenvalues_and_gaussian_comparison.md)使用的 Sudakov–Fernique 比较，再取稠密网格（上确界由可积的范数控制），得 $\mathbb E\|A\|_{\rm op}\le\mathbb E\|g\|+\mathbb E\|h\|\le\sqrt p+\sqrt n$。这个矩阵范数对元素向量是 $1$-Lipschitz 的，高斯集中给出
$$
\mathbb P\{\sqrt{\lambda_1(W)}>1+\sqrt{p/n}+\varepsilon\}
\le e^{-n\varepsilon^2/2}.
$$
与下界合在一起，得到所求顶点极限。

再固定一个有界连续函数 $f$。用正交不变性交换固定方向和独立球面方向。给定 $W$，后者的方向读数具有条件均值 $\bar f=p^{-1}\operatorname{tr}f(W)$、条件方差
$$
\frac{2}{p+2}\left(\frac1p\sum_i f(\lambda_i(W))^2-\bar f^{\,2}\right)
\le\frac{2\|f\|_\infty^2}{p+2};
$$
等号前的公式来自[第十四章的球面矩计算](14_goe_directional_spectral_concentration.md)。因此真正的方向读数与经验谱平均之差依概率趋零，再用经验谱收敛即可。对 (16.2) 的两个核，在 $[0,(z+b)/2]$ 上原样使用，区间外以端点常值延拓。刚证明的谱边收敛使延拓与样本读数以趋于一的概率相同。最后，固定 $z>b$ 时谱与 $z$ 有正距离，允许在积分号下求导，得到 $H=-g'$。

## 16.3　什么时候真有一座孤峰

由[第五章](05_marchenko_pastur_law_and_zero_atom.md)变换 $G_\gamma(z)=\int(z-x)^{-1}\,d\mu_\gamma(x)$ 的公式，$g=zG_\gamma-1$，于是
$$
g(z)=\frac{z-1-\gamma-\sqrt{(z-a)(z-b)}}{2\gamma},\qquad
z=1+\gamma+\frac{1}{g(z)}+\gamma g(z)\quad(z>b).
\tag{16.3}
$$
变换 $g$ 从 $1/\sqrt\gamma$ 严格降至零，取值不包含这两个端点。这个值域选择了二次方程的正确分支；零点原子因乘上 $x$ 而在 $g$ 中贡献零。

**定理 16.3（正协方差尖峰的谱顶）。** 在本章高斯模型中，
$$
\lambda_n\xrightarrow{\mathbb P}
\begin{cases}
b,&0<\theta\le\sqrt\gamma,\\[2pt]
(1+\theta)(1+\gamma/\theta),&\theta>\sqrt\gamma.
\end{cases}
\tag{16.4}
$$

**证明。** 若 $\theta>\sqrt\gamma$，$1/\theta$ 在 $g$ 的值域内，(16.3) 给出唯一外点 $z_*=(1+\theta)(1+\gamma/\theta)>b$。选任意充分小的 $\varepsilon>0$，使 $z_*-\varepsilon>b$。在这对固定端点上，$\theta g(z_*-\varepsilon)>1>\theta g(z_*+\varepsilon)$。引理 16.2 给出同样的样本不等式及谱边在左端点以下，概率趋于一。此时 (16.1) 的根夹在两端点之间。

若 $\theta\le\sqrt\gamma$，对每个固定 $z>b$ 都有 $\theta g(z)<1$，所以样本根以趋于一的概率不超过 $z$；同时它始终在 $\lambda_1(W)$ 之上。令固定的 $z$ 任意靠近 $b$，并用白噪声顶点极限，给出第二种夹逼。临界值也在这一段，因为只在边缘极限处取到等号。

**例 16.4（代数解不一定是外点）。** 取 $\gamma=1/4$、$\theta=1/4$。把参数直接代入 $(1+\theta)(1+\gamma/\theta)$ 会得到 $5/2$，大于真实的噪声边缘 $9/4$。然而这要求 $g(5/2)=4$，超出了 $g$ 的值域 $(0,2)$，并不是 (16.1) 的外点极限。若改取 $\theta=1$，代数式给出同一个 $5/2$，这次 $g(5/2)=1$ 符合分支约束，才确实出现分离。对已经有正极限谱隙的测量，可以反解超临界的总体尖峰；不应把反解当成每一份样本都满足的恒等式。

[下一章](17_spiked_covariance_eigenvector_overlap.md)继续问：即使谱顶凸了出来，估计方向与真实方向还差多远？白噪声的方向读数已准备好，但还必须把 $\widetilde S$ 的特征向量换回 $S$ 的坐标。关于一般的尖峰总体谱模型，参见 [Baik 与 Silverstein（2006）](https://doi.org/10.1016/j.jmva.2005.08.003)。

## 习题

[查看本章题解](SOLUTIONS.md#第十六章)

<div data-mb-exercise="ch16-ex01">

**练习 16.1。** 取 $W=\operatorname{diag}(2,0,0)$、$u=(1,1,0)^\mathsf T/\sqrt2$、$\theta=2$。算出 $\widetilde S$ 的谱，并不靠展开三阶特征多项式，直接从 $S$ 的秩一表达式算出它的谱。为何两个矩阵的核未必是同一个子空间？

</div>

<div data-mb-exercise="ch16-ex02">

**练习 16.2。** 分别取 $\gamma=1/4$、$\theta=1/4,1/2,1$。比较三个样本顶点极限；指出何时是真正有正谱隙的外点。

</div>

<div data-mb-exercise="ch16-ex03">

**练习 16.3。** 若固定 $\gamma$，且观测到样本顶点的极限 $z>b$，由 (16.3) 反解 $\theta$。说明怎样选二次方程的根，并对 $\gamma=1/4,z=5/2$ 算出两个根。

</div>

<div data-mb-exercise="ch16-ex04">

**练习 16.4。** 若 $\gamma=4$，求极限经验谱的零点质量、上边缘和尖峰临界值。零点质量怎样进入 $G_\gamma(z)$，又怎样进入 $g(z)$？

</div>

<div data-mb-exercise="ch16-ex05">

**练习 16.5。** 一个 $k$ 维子空间的正交投影为 $P$，与独立均匀 $p$ 维球面向量 $V$ 比较。求 $\|PV\|^2$ 的均值、方差；若 $k/p\to\eta$，说明方向看到的谱投影质量为什么趋于 $\eta$。

</div>
