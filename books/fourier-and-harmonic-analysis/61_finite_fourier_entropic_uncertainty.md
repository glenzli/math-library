# 第六十一章　有限 Fourier 变换的熵不确定性

支撑大小的不确定性只能区分系数为零还是非零，而两个都满支撑的向量仍可能在能量集中度上极不相同。为了区分这种情况，可以把归一化后的平方幅度看成有限概率分布，用熵度量能量的分散程度。傅里叶变换的端点范数和插值不等式能够得出位置熵与频率熵的共同下界。下面由有限维的 Hausdorff–Young 估计通过一个单变量微分证明 Shannon 熵不确定性，然后给出共轭 Rényi 熵的更一般形式。

## 61.1 有限 Hausdorff–Young 估计

沿用第60章的计数测度及 $1/\sqrt N$ 归一化。由三角不等式，离散 Fourier 变换作为从 $\ell^1$ 到 $\ell^\infty$ 的线性映射具有范数不超过 $N^{-1/2}$；由 Parseval，其从 $\ell^2$ 到 $\ell^2$ 的范数为一。对 $1\le p\le2$，令 $q=p/(p-1)$（$p=1$ 时 $q=\infty$）。将这两个端点通过 Riesz–Thorin 插值（第16章的同一复插值机制）相连，

$$
\|\widehat f\|_q\le N^{1/2-1/p}\|f\|_p.
$$

求出指数的过程是：若插值参数为 $\theta\in[0,1]$，则 $1/p=1-\theta/2$、$1/q=\theta/2$，端点常数的几何平均为 $(N^{-1/2})^{1-\theta}=N^{1/2-1/p}$。单点指标函数在每个这些指数处都取等，故常数是锐的。不过这里不需要使用所有指数下的取等分类。

## 61.2 由求导得到 Shannon 熵下界

对 $f\ne0$ 归一化使 $\|f\|_2=1$，定义概率分布

$$
P_x=|f(x)|^2,\qquad Q_\xi=|\widehat f(\xi)|^2.
$$

两者之和均为一，由 Parseval 保证。使用自然对数定义 Shannon 熵

$$
H(P)=-\sum_{x\in G}P_x\log P_x,
$$

其中 $0\log0=0$；$H(Q)$ 同理。对任意 $\|v\|_2=1$ 的有限向量，$p>0$ 时 $\log\|v\|_p=p^{-1}\log(\sum_j|v_j|^p)$，在 $p=2$ 时

$$
\left.\frac{d}{dp}\log\|v\|_p\right|_{p=2}
=\frac12\sum_j|v_j|^2\log|v_j|
=-\frac14 H(|v|^2).
$$

零坐标的对应幂及导数在 $p>0$ 恒为零，所以该求导完全合法。现在令

$$
L(p)=\log\|\widehat f\|_{q(p)}-\log\|f\|_p-
(1/2-1/p)\log N.
$$

61.1 说明当 $1<p\le2$，$L(p)\le0$，而 $L(2)=0$。所以左导数 $L'(2)\ge0$。由于 $q(2)=2$、$q'(2)=-1$，代入上面的范数导数公式，得到

$$
0\le L'(2)=\frac14(H(Q)+H(P)-\log N).
$$

因此 Shannon 熵不确定性为

$$
H(P)+H(Q)\ge\log N.
$$

该不等式对全部非零有限向量成立，不要求它们有稀疏支撑，也不需要取多次独立采样或随机假设。

## 61.3 与支撑大小的关系和锐性例子

如果概率分布 $P$ 支撑在 $A$，令 $a=|A|$，则 $H(P)\le\log a$。事实上在支撑上所有 $P_x>0$，对 $\log$ 的凹性应用 Jensen，

$$
H(P)=\sum_{x\in A}P_x\log(1/P_x)
\le\log\sum_{x\in A}P_x/P_x=\log a.
$$

等号当且仅当每个正概率相同（均匀于支撑）。因此 Shannon 熵下界配合 $H(P)\le\log|A|$、$H(Q)\le\log|B|$，可再次推出 $|A||B|\ge N$。熵不等式包含比支撑基数更细的幅度信息，因为固定支撑中不均匀的质量分配会降低熵。

第60章的取等函数（归一化后的子群陪集上的字符）在位置陪集和相应频率陪集上都等幅。其概率分别均匀于大小 $|H|$、$|H^\perp|$ 的集合，故

$$
H(P)+H(Q)=\log|H|+\log|H^\perp|=\log N.
$$

这证明常数锐利；不过这里只证明了一族 Shannon 熵取等函数，没有由求导等号直接断言所有 Shannon 熵取等函数均来自这族。因为一个在端点达到零的非正函数，其端点导数为零并不保证它在整个区间恒为零。

## 61.4 共轭 Rényi 熵

对指数 $\alpha>0$ 且 $\alpha\ne1$，有限概率分布的 Rényi 熵定义为

$$
H_\alpha(P)=\frac1{1-\alpha}\log\sum_x P_x^\alpha.
$$

令 $1/2<\alpha<1$、$\beta>1$，满足 $1/\alpha+1/\beta=2$，即 $\beta=\alpha/(2\alpha-1)$。取 $p=2\alpha$、$q=2\beta$，正好是 61.1 的共轭指数。因为

$$
\log\|f\|_{2\alpha}=\frac{1-\alpha}{2\alpha}H_\alpha(P),\qquad
\log\|\widehat f\|_{2\beta}=\frac{1-\beta}{2\beta}H_\beta(Q),
$$

而 $(\beta-1)/\beta=(1-\alpha)/\alpha$，将两式代入 61.1 的对数形式，移项除以正数 $(1-\alpha)/(2\alpha)$，得到

$$
H_\alpha(P)+H_\beta(Q)\ge\log N.
$$

端点 $\alpha=1/2$、$\beta=\infty$ 对应 $H_{1/2}(P)=2\log\sum_x\sqrt{P_x}$、$H_\infty(Q)=-\log\max_\xi Q_\xi$，直接由 $\|\widehat f\|_\infty\le N^{-1/2}\|f\|_1$ 得同样不等式。又在有限分布下 $\lim_{\alpha\to1}H_\alpha(P)=H(P)$，通过分子分母的一阶展开可验证，即恢复上一节的 Shannon 结论。对均匀于有限支撑的概率分布，所有这些 Rényi 熵与 Shannon 熵都等于支撑大小的对数，所以 61.3 的取等例子也让这些共轭 Rényi 不等式全部达到等号。

## 61.5 习题

<div data-mb-exercise="ch61-ex01">

从 $\ell^1\to\ell^\infty$ 与 $\ell^2\to\ell^2$ 的两个端点及插值参数，独立导出 61.1 的常数，并检查单点指标函数的等号。

</div>

<div data-mb-exercise="ch61-ex02">

对 $\|v\|_2=1$ 的有限向量，严格计算 $\left.\frac d{dp}\log\|v\|_p\right|_{p=2}$，再用 $L(p)$ 的左导数重复证明 Shannon 熵下界。

</div>

<div data-mb-exercise="ch61-ex03">

证明概率分布的熵不超过支撑大小的对数，并给出等号条件。对 $N=12$、位置支撑为大小四的子群陪集的归一化字符，分别求其位置熵和频率熵。

</div>

<div data-mb-exercise="ch61-ex04">

在 $1/2<\alpha<1$ 时证明 $\beta=\alpha/(2\alpha-1)$ 的共轭 Rényi 熵下界，并从端点范数直接得到 $\alpha=1/2,\beta=\infty$ 的情形。

</div>

<div data-mb-exercise="ch61-ex05">

在 $N=2$ 时取 $f=(\sqrt{3}/2,1/2)$，计算 $P,Q$ 及两种 Shannon 熵的显式公式，验证它们之和严格大于 $\log2$。可以通过解析不等式或具有明确误差界的数值估计完成最后一步。

</div>

[本章习题解答](SOLUTIONS.md#第六十一章)
