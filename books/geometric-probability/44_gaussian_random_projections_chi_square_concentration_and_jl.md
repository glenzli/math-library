# 第四十四章　高斯随机投影的卡方集中与 Johnson–Lindenstrauss 型保距估计

上一章得到随机正交投影的长度比例、均值和协方差。若只有一个向量，方差已能给出粗略的误差概率；但对于许多点之间的全部成对距离，只使用方差和并合界会得到很高的目标维数。真正有效的办法是从高斯平方和导出指数级尾概率，将成对距离的数量变成对数尺度。本章给出一条完整的 Johnson–Lindenstrauss 型证明，并比较独立高斯行矩阵与随机正交投影的两种几何表示，明确它们在同一结论下的不同结构。

## 44.1 卡方平方和的指数尾界

令 $Z_m=\sum_{j=1}^m g_j^2$，其中 $g_j$ 独立为 $N(0,1)$。计算单个标准高斯的指数矩：对 $\lambda<1/2$，

$$
\mathbb E e^{\lambda g^2}
=\frac1{\sqrt{2\pi}}\int_{\mathbb R}e^{-(1-2\lambda)x^2/2}\,dx
=(1-2\lambda)^{-1/2}.
$$

独立性于是给 $\mathbb E e^{\lambda Z_m}=(1-2\lambda)^{-m/2}$。

**定理 44.1（卡方集中）。** 对 $0<\varepsilon<1$，有

$$
\begin{aligned}
\mathbb P(Z_m\ge m(1+\varepsilon))&
\le \exp\left[-\frac m2(\varepsilon-\log(1+\varepsilon))\right],\\
\mathbb P(Z_m\le m(1-\varepsilon))&
\le \exp\left[-\frac m2(-\varepsilon-\log(1-\varepsilon))\right].
\end{aligned}
\tag{44.1}
$$

因此

$$
\boxed{\mathbb P\left(\left|\frac{Z_m}{m}-1\right|\ge\varepsilon\right)
\le2e^{-m\varepsilon^2/8}.}
\tag{44.2}
$$

**证明。** 对上尾使用指数 Markov 不等式，任意 $0<\lambda<1/2$ 给

$$
\mathbb P(Z_m\ge m(1+\varepsilon))
\le e^{-\lambda m(1+\varepsilon)}(1-2\lambda)^{-m/2}.
$$

选 $\lambda=\varepsilon/(2(1+\varepsilon))$，化简得到上尾式。对下尾取 $\lambda<0$，事件 $Z_m\le m(1-\varepsilon)$ 时 $e^{\lambda Z_m}\ge e^{\lambda m(1-\varepsilon)}$，故同样用 Markov 不等式，选 $\lambda=-\varepsilon/(2(1-\varepsilon))$，化简得到下尾式。

因 $0<\varepsilon<1$，有

$$
\varepsilon-\log(1+\varepsilon)=\int_0^\varepsilon\frac{s}{1+s}\,ds
\ge\frac{\varepsilon^2}{4},
\qquad
-\varepsilon-\log(1-\varepsilon)=\int_0^\varepsilon\frac{s}{1-s}\,ds
\ge\frac{\varepsilon^2}{2}.
$$

代入 (44.1)，再把两尾概率相加，即得 (44.2)。$\square$

常数八不是最优常数，但它是由直接积分得到的统一数值界，在所有整数 $m\ge1$、$0<\varepsilon<1$ 上有效。

## 44.2 独立高斯行矩阵与固定向量的误差

给 $d$ 维空间取一个 $k\times d$ 随机实矩阵 $G$，各元素独立为 $N(0,1)$。定义线性映射

$$
A=\frac1{\sqrt k}G:\mathbb R^d\to\mathbb R^k .
$$

对固定非零向量 $v$，每一行与 $v$ 的内积都是均值零、方差 $|v|^2$ 的正态变量，不同行独立。因此

$$
\frac{|Av|^2}{|v|^2}\stackrel{\rm law}=\frac{Z_k}{k}.
\tag{44.3}
$$

故 $\mathbb E |Av|^2=|v|^2$，并由 (44.2)

$$
\mathbb P\bigl(\bigl||Av|^2-|v|^2\bigr|
\ge\varepsilon |v|^2\bigr)\le2e^{-k\varepsilon^2/8}.
\tag{44.4}
$$

此处涉及平方长度，而非长度本身。若平方长度相对误差至多 $\varepsilon$，长度比例便落在 $[\sqrt{1-\varepsilon},\sqrt{1+\varepsilon}]$。在 $0<\varepsilon<1$ 时，这又蕴涵较宽松的长度比例区间 $[1-\varepsilon,1+\varepsilon]$。不应在写出估计时忽略两种相对误差的区别。

矩阵 $A$ 不是正交投影，其各行不正交，且对某方向可以拉长而不是只缩短。它和经过无偏伸缩的随机正交投影都能做到均值保持，但并非同一个随机模型。

## 44.3 有限点云的同时保距

**定理 44.2（高斯 Johnson–Lindenstrauss 估计）。** 设 $x_1,\ldots,x_N\in\mathbb R^d$ 为预先给定的有限点集，$N\ge2$。记 $M=\binom N2$，给定误差 $0<\varepsilon<1$ 与容许失败概率 $0<\alpha<1$。若整数 $k$ 满足

$$
k\ge\frac8{\varepsilon^2}\log\frac{2M}{\alpha},
\tag{44.5}
$$

则上述随机线性映射 $A$ 以至少 $1-\alpha$ 的概率同时满足所有点对

$$
(1-\varepsilon)|x_i-x_j|^2
\le |Ax_i-Ax_j|^2
\le (1+\varepsilon)|x_i-x_j|^2 .
\tag{44.6}
$$

**证明。** 对每对非重合的点取固定差向量 $v=x_i-x_j$，由 (44.4) 失败概率至多 $2e^{-k\varepsilon^2/8}$。如果点相同则两个长度都为零，自动成立。虽然不同点对接受同一个随机矩阵、失败事件一般不独立，但并合界

$$
\mathbb P(\text{至少一个点对失败})
\le2M e^{-k\varepsilon^2/8}\le\alpha
$$

并不需要独立性。因此 (44.6) 以所述概率对整批点同时成立。$\square$

这一界也给出了存在性：只要右侧失败概率严格小于一，就至少存在一张矩阵满足所有点对要求。因为 $2M\le N^2$，一个更简单的充分条件为 $k\ge 8\varepsilon^{-2}(2\log N+\log(1/\alpha))$。若这个目标维数不小于 $d$，就没有必要声称实现了降维；直接使用恒等映射已可精确保距。只有当所选 $k<d$ 时才真正压缩维度。

重要的是，点集必须在取样前固定。如果先抽取一张秩小于 $d$ 的矩阵，再有意选定两个相距非零、差向量位于其核中的点，则投影后距离为零，必违反任意 $\varepsilon<1$ 的下界。有限点集的同时保距并不意味着一张低秩矩阵能对整个 $\mathbb R^d$ 统一保距。

## 44.4 正交随机投影的类似估计

继续使用[上一章](43_random_subspace_projection_beta_covariance_and_entries.md)的随机正交投影 $P$，秩为 $k$ 且 $1\le k<d$。在其像上选择任意正交坐标，投影并乘长度因子 $\sqrt{d/k}$，便得到一个 $\mathbb R^d\to\mathbb R^k$ 的线性映射 $A_{\rm ortho}$，其归一化平方长度为 $Y_u$。选取像空间坐标的方式不会影响任何距离。

由定理 43.1 的证明，对每个固定方向，$Y_u$ 同分布于

$$
Y=\frac{A/k}{(A+B)/d},
\qquad A\sim\chi^2_k,\quad B\sim\chi^2_{d-k}
$$

且 $A,B$ 独立。分母 $A+B$ 服从 $\chi^2_d$，但分子、分母不是独立的；下面的概率界不需要独立性。令 $\eta=\varepsilon/4$，若

$$
\left|\frac{A}{k}-1\right|\le\eta,\qquad
\left|\frac{A+B}{d}-1\right|\le\eta,
$$

则 $(1-\eta)/(1+\eta)\le Y\le(1+\eta)/(1-\eta)$。因 $\eta\le1/4$，上下界与一的偏差分别至多 $2\eta/(1+\eta)$ 与 $2\eta/(1-\eta)$，均不超过 $\varepsilon$。应用 (44.2) 分别估计两个事件的补集，再取并合界，得到

$$
\begin{aligned}
\mathbb P(|Y-1|>\varepsilon)
&\le2e^{-k\eta^2/8}+2e^{-d\eta^2/8}\\
&\le4e^{-k\varepsilon^2/128}.
\end{aligned}
\tag{44.7}
$$

对有限点集的全部差向量再次取并合界，得到充分条件

$$
k\ge\frac{128}{\varepsilon^2}\log\frac{4M}{\alpha},
\quad k<d
\tag{44.8}
$$

使随机正交映射以至少 $1-\alpha$ 的概率满足 (44.6)。如果该充分条件要求 $k\ge d$，可以取秩 $d$ 的恒等投影以确定性概率一精确保距，但无降维收益。常数比高斯模型的粗界大，是因为我们将两个卡方量分开保守估计；这不表明正交投影在最佳集中常数或实际表现上必逊于高斯模型。真正共同的结论是目标维数的充分阶与 $\varepsilon^{-2}\log N$ 一致。

## 44.5 映射维数、点集规模与误差参数

当给定多组有限向量时，可以在 (44.5) 中直接用不同向量个数替代点对的数目。若要同时近似某有限点云的所有内积，也可以将需要的和、差向量明确加入集合，随后由极化恒等式

$$
\langle x,y\rangle=\frac{|x+y|^2-|x-y|^2}{4}
$$

获得内积的绝对误差界。例如若 $|A(x+y)|^2$ 和 $|A(x-y)|^2$ 各自相对误差至多 $\varepsilon$，则

$$
|\langle Ax,Ay\rangle-\langle x,y\rangle|
\le \frac{\varepsilon}{4}(|x+y|^2+|x-y|^2)
=\frac{\varepsilon}{2}(|x|^2+|y|^2).
$$

但当原内积很接近零时，这未必是小的相对误差界。因此“保点对距离”“保长度”和“保内积相对误差”是三个不同的要求，需要按各自的量纲和向量集合给出概率声明。这样的拆分比只说一个随机矩阵“近似等距”更准确。

## 习题

<div data-mb-exercise="ch44-ex01">

**练习 44.1。** 当 $m=100,\varepsilon=1/2$ 时，分别写出 (44.1) 给出的上下尾表达式及 (44.2) 的粗总上界，不要求小数计算。

</div>

<div data-mb-exercise="ch44-ex02">

**练习 44.2。** 对 $N=101$ 个固定点，误差 $\varepsilon=1/2$、失败概率 $\alpha=1/10$，求高斯随机投影的充分整数目标维数，用精确的向上取整式表示即可。原始空间维数若为五十，这是否保证实际降维？

</div>

<div data-mb-exercise="ch44-ex03">

**练习 44.3。** 对随机正交模型，若 $A/k$ 与 $(A+B)/d$ 均在 $[0.95,1.05]$ 内，求 $Y$ 的保证区间。是否足以推出相对误差至多 $0.11$？

</div>

<div data-mb-exercise="ch44-ex04">

**练习 44.4。** 给两个原空间中的单位正交向量 $x,y$，若同一个线性映射对 $x+y,x-y$ 的平方长度相对误差均不超过 $\varepsilon$，求映射后内积的绝对值上界，并说明为何这里不能声称有有限的相对内积误差。

</div>

<div data-mb-exercise="ch44-ex05">

**练习 44.5。** 证明任何秩小于 $d$ 的线性映射 $A:\mathbb R^d\to\mathbb R^k$，都存在一对不相等的点使平方距离比例为零。为何这一事实不与定理 44.2 矛盾？

</div>

[查看本章题解](SOLUTIONS.md#第四十四章)
