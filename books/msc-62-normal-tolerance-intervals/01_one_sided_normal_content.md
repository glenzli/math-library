# 第一章　怎样保证总体的一定比例低于一个上限

一台测量装置在相同条件下生成一串读数。用前几次读数，可以估计下一次读数会落在哪里。若问题改成“这个上限盖住了全部可能读数中的至少九成吗”，那么在样本上算出的界限需要达到一个固定的总体分位点。换一份样本，上限也会变，于是又产生一个概率，描述反复抽样时多少次能达到指定的总体比例。

## 1.1　先固定总体，再让界限随样本变化

设 $X_1,\ldots,X_n$ 独立同分布于 $N(\mu,\sigma^2)$，$\mu\in\mathbb R$、$\sigma>0$，且 $n\ge2$。记样本均值为 $\bar X$，样本标准差为 $S$，其中 $S^2$ 以 $n-1$ 为分母。令 $\Phi$、$\phi$ 分别为标准正态分布函数和密度，$z_a=\Phi^{-1}(a)$（$0<a<1$）。

**定义 1.1（总体内容与容限）。** 给定一组已经观察的样本及它确定的区间 $I$，该区间的总体内容是
$$
C_{\mu,\sigma}(I)=\mathbb P_{\mu,\sigma}(X_{\rm new}\in I\mid X_1,\ldots,X_n),
$$
其中 $X_{\rm new}$ 是同一总体中的独立读数。固定目标内容 $p\in(0,1)$ 和置信度 $\gamma\in(0,1)$。若区间构造在每个 $(\mu,\sigma)$ 上都满足 $\mathbb P_{\mu,\sigma}(C_{\mu,\sigma}(I)\ge p)\ge\gamma$，称它为内容 $p$、置信度 $\gamma$ 的容限区间。若等号成立，则为精确校准。

当 $I=(-\infty,U]$ 时，总体内容为 $\Phi((U-\mu)/\sigma)$。所以 $C_{\mu,\sigma}(I)\ge p$ 等价于 $U\ge\mu+\sigma z_p$。这一侧的容限问题也就是构造总体 $p$ 分位点的置信上限。

## 1.2　用非中心 Student 分位数计算界限

[《概率论与数理统计》定理 19.1 的正态分解](https://github.com/glenzli/math-library/blob/33fd5a154739e04815f9168e1e5a7d097d7cfdc9/books/probability-and-statistics/19_exact_normal_confidence_and_prediction.md#L9)给出
$$
Z=\sqrt n(\bar X-\mu)/\sigma\sim N(0,1),\qquad
V=\nu S^2/\sigma^2\sim\chi^2_\nu,\qquad \nu=n-1,
$$
且 $Z,V$ 独立。写 $R=S/\sigma=\sqrt{V/\nu}$，则 $R>0$ 几乎必然。

定义非中心 Student 分布 $t_\nu(\delta)$ 为 $(G+\delta)/\sqrt{Q/\nu}$ 的分布，其中 $G\sim N(0,1)$、$Q\sim\chi^2_\nu$ 独立，$\delta\in\mathbb R$。记 $t_{\nu,\delta}^{-1}(a)$ 为其分布函数在概率 $a$ 处的分位数。给定 $Q$ 后，分布函数为 $\Phi(t\sqrt{Q/\nu}-\delta)$，它关于 $t$ 连续、严格递增，且两端分别趋于零与一。取期望后仍有这些性质，故这里的分位数唯一。

**定理 1.2（一侧正态容限）。** 在上述模型下，取
$$
k_1(n,p,\gamma)=\frac{t_{\nu,\sqrt n z_p}^{-1}(\gamma)}{\sqrt n}.
\tag{1.1}
$$
则 $(-\infty,\bar X+k_1 S]$ 和 $[\bar X-k_1 S,\infty)$ 各自都是内容 $p$、置信度 $\gamma$ 的精确容限区间。

**证明。** 对上限 $\bar X+kS$，所需事件依次等价于
$$
\bar X+kS\ge\mu+\sigma z_p
\quad\Longleftrightarrow\quad
\frac{\sqrt n z_p-Z}{R}\le\sqrt n k.
$$
因为 $-Z$ 仍是标准正态且独立于 $R$，左端的比值恰服从 $t_\nu(\sqrt n z_p)$。所以（1.1）令事件发生的概率恰为 $\gamma$。对下限 $\bar X-k S$，所需事件是下限不超过总体的 $1-p$ 分位点。由 $z_{1-p}=-z_p$，事件等价于 $(\sqrt n z_p+Z)/R\le\sqrt n k$，它有同一个左端分布及同一个精确系数。

也可先条件于 $R$，把上侧容限事件的概率写成
$$
A_p(k)=\mathbb E\!\left[\Phi\bigl(\sqrt n(kR-z_p)\bigr)\right].
\tag{1.2}
$$
特别地，$A_p(0)=\Phi(-\sqrt n z_p)$，故 $k_1$ 的符号由 $\gamma$ 与这个概率的大小决定。通常的高内容、高置信度要求对应 $k_1>0$，而两侧端点分别校准到 $\gamma$ 也不直接给出双侧总体内容达到 $p$ 的置信度。

## 1.3　单次覆盖和内容保证怎样不同

若要得到上侧容限，在样本外抽取的 $X_{\rm new}$ 用来定义总体内容。一次观测被预测区间命中的边际概率是 $\mathbb E[C_{\mu,\sigma}(I)]$，而内容保证使用的是 $\mathbb P(C_{\mu,\sigma}(I)\ge p)$。平均的内容可以达到 $p$，同时有不少样本给出的区间内容低于 $p$。

**例题 1.3（已知尺度时的两个系数）。** 若 $\sigma$ 已知，取 $U=\bar X+k\sigma$。因为上限包含总体 $p$ 分位点当且仅当 $Z\ge\sqrt n(z_p-k)$，其精确容限系数是
$$
k=z_p+\frac{z_\gamma}{\sqrt n}.
\tag{1.3}
$$
另一种问题是令新读数有概率 $p$ 不超过上限。由于 $X_{\rm new}-\bar X\sim N(0,\sigma^2(1+1/n))$，边际预测上限是 $\bar X+z_p\sigma\sqrt{1+1/n}$。用后一系数作为内容上限，其置信度为 $\Phi(\sqrt n z_p(\sqrt{1+1/n}-1))$，由上面的事件等价直接得到。比如 $n=4,p=\Phi(1)$，这个置信度是 $\Phi(\sqrt5-2)$，明显低于 $\Phi(1)$。若目标是内容 $\Phi(1)$ 且置信度也是 $\Phi(1)$，式（1.3）则给 $k=3/2$。

当上下两端都由同一样本确定时，[第二章](02_two_sided_normal_content.md)直接计算区间内的总体内容，可以得到确切的双侧系数。

## 习题

<div data-mb-exercise="normal-tolerance-01-known-scale">

**练习 1.1。** 已知 $\sigma=2$，从 $n=4$ 个样本得到 $\bar X=8$。若要求内容 $p=\Phi(1)$、置信度 $\gamma=\Phi(2)$，求上侧和下侧的容限端点。

</div>

<div data-mb-exercise="normal-tolerance-01-symmetry">

**练习 1.2。** 在 $\sigma$ 未知且 $n=2$ 时，令 $p=1/2$。求 $\gamma=3/4,1/2,1/4$ 时的单侧系数。可把 $t_1$ 写成 $G/|H|$，其中 $G,H$ 独立标准正态，再比较 $|G|$ 与 $|H|$。

</div>

<div data-mb-exercise="normal-tolerance-01-prediction">

**练习 1.3。** 当 $\sigma$ 已知且 $n=9$，用 $\bar X+z_p\sigma\sqrt{1+1/n}$ 作上限，令 $p=\Phi(2)$。求该上限的单次预测覆盖率与内容达到 $p$ 的置信度。两者哪一个更大？

</div>

<div data-mb-exercise="normal-tolerance-01-monotone">

**练习 1.4。** 用（1.2）证明固定 $n$ 时，$k_1(n,p,\gamma)$ 分别随 $p$ 和 $\gamma$ 严格递增。再给出 $k_1=0$ 的精确条件。

</div>

<div data-mb-exercise="normal-tolerance-01-limit">

**练习 1.5。** 固定 $0<p,\gamma<1$。证明 $n\to\infty$ 时，未知尺度的一侧系数 $k_1(n,p,\gamma)\to z_p$。可先用 $V/\nu$ 的均值和方差建立尺度比收敛，再比较任意两个夹住 $z_p$ 的常数所对应的覆盖概率。

</div>
