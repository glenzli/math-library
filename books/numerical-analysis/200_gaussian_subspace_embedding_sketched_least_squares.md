# 第二百章 Gaussian 子空间嵌入与草图最小二乘的误差证书

随机低秩近似希望在矩阵列空间中找到主要方向，而草图最小二乘从另一个方向压缩数据：用较少的随机线性测量替代原来的大规模残差向量。如果随机测量同时保持住整个可能残差子空间中的范数，那么小草图问题的极小向量便能近似原问题的极小向量。本章先用标准正态平方和的浓缩和有限网络证明这样的统一范数保持，再推导草图拟合误差，说明只保持矩阵列空间而忽略右端数据为何可能严重失败。

## 200.1 固定向量的正态草图浓缩

给定 $S\in\mathbb R^{s\times m}$，$s\ge1$，每个元素独立服从 $N(0,1/s)$。对任意固定单位向量 $z\in\mathbb R^m$，每一行与 $z$ 的内积是相互独立的 $N(0,1/s)$，因而 $s\|Sz\|_2^2$ 等分布于 $s$ 个独立标准正态变量平方和 $X$。它的矩生成函数是

$$
\mathbb E e^{tX}=(1-2t)^{-s/2}\quad(t<1/2),
$$

由一维正态密度积分得到 $\mathbb E e^{t Z^2}=(1-2t)^{-1/2}$ 再使用独立性。对 $0<\epsilon<1$，在上尾应用指数 Markov 不等式并取 $t=\epsilon/[2(1+\epsilon)]$，得到

$$
\Pr\{X\ge s(1+\epsilon)\}
\le\exp\bigl(-s[\epsilon-\log(1+\epsilon)]/2\bigr).
$$

在下尾令 $t=-\epsilon/[2(1-\epsilon)]$（负 $t$ 时 $e^{tX}$ 随 $X$ 减小而增大，故仍可用非负变量 Markov 不等式），得到

$$
\Pr\{X\le s(1-\epsilon)\}
\le\exp\bigl(-s[-\epsilon-\log(1-\epsilon)]/2\bigr).
$$

而 $\epsilon-\log(1+\epsilon)=\int_0^\epsilon x/(1+x)\,dx\ge\epsilon^2/4$、$-\epsilon-\log(1-\epsilon)=\int_0^\epsilon x/(1-x)\,dx\ge\epsilon^2/2$。相加两侧概率可用统一界

$$
\Pr\{|\|Sz\|_2^2-1|\ge\epsilon\}\le2\exp(-s\epsilon^2/8).
$$

这是对固定向量的估计，而最小二乘中的未知极小向量会依赖随机草图。因此不能把这个固定向量定理简单代入随机优化器的输出，必须建立对一个固定子空间中的所有向量同时有效的事件。

## 200.2 由有限网络得到统一范数保持

设 $\mathcal W\subset\mathbb R^m$ 是固定的 $d$ 维线性子空间（$d\ge1$），$Q\in\mathbb R^{m\times d}$ 为标准正交基。所需的性质是

$$
(1-\epsilon)\|y\|_2^2\le\|Sy\|_2^2\le(1+\epsilon)\|y\|_2^2
\quad\text{对所有 }y\in\mathcal W.
$$

称这时 $S$ 在 $\mathcal W$ 上构成误差参数 $\epsilon$ 的子空间嵌入。它等价于 $\|Q^TS^TSQ-I_d\|_2\le\epsilon$，因为该差矩阵对称，最大绝对特征值等于单位向量二次型绝对值的上确界。

为获得统一概率界，在 $\mathbb R^d$ 单位球面取一个有限 $1/4$ 网络 $\mathcal N$，即每个单位向量都距某个网络点至多 $1/4$。可构造一个至多 $9^d$ 点的网络：选取极大的两两距离大于 $1/4$ 的球面点集，以各点为中心的半径 $1/8$ 开球不相交，均包含于半径 $1+1/8=9/8$ 的球内。体积比较给点数至多 $9^d$；这也保证通过不断添加未覆盖点的构造会有限结束，而极大性给覆盖性质。

对任意实对称矩阵 $H$ 及单位向量 $x$，选 $v\in\mathcal N$ 使 $\|x-v\|_2\le1/4$，则

$$
|x^THx-v^THv|\le|(x-v)^THx|+|v^TH(x-v)|
\le\tfrac12\|H\|_2.
$$

于是取单位向量的上确界得 $\|H\|_2\le2\max_{v\in\mathcal N}|v^THv|$。令 $H=Q^TS^TSQ-I_d$。固定网络点 $v$ 对应固定单位向量 $Qv$，应用上一节浓缩界（误差取 $\epsilon/2$）与并集概率界，

$$
\Pr\{\|H\|_2>\epsilon\}
\le2\cdot9^d e^{-s\epsilon^2/32}.
$$

**定理（Gaussian 子空间嵌入的充分样本预算）。** 给定固定 $d$ 维子空间与 $0<\epsilon,\eta<1$，若整数 $s$ 满足

$$
s\ge \frac{32}{\epsilon^2}\left(d\log9+\log\frac2\eta\right),
$$

则 Gaussian 草图以至少 $1-\eta$ 的概率同时满足上面的全部向量范数保持条件。

这是一条利用基本体积网络和一维浓缩得到的充分界，常数32不是声称最优；在实际问题中这一预算可能很保守，甚至超过原行数 $m$。它证明了草图可通过统一几何条件认证近似求解，而不是保证该预算总能节省计算量。

## 200.3 草图最小二乘的误差传递

给定固定 $A\in\mathbb R^{m\times n},b\in\mathbb R^m$，完整最小二乘解 $x_*$（任取一个极小点）满足 $r_*=Ax_*-b\perp\operatorname{ran}A$。用较少行的草图问题

$$
\widehat x\in\arg\min_x\|S(Ax-b)\|_2
$$

替代它。所有可能残差 $Ax-b$ 都属于固定子空间 $\mathcal W=\operatorname{ran}[A,b]$，维数 $d\le\operatorname{rank}A+1$；若 $d=0$，则 $A=0,b=0$，问题平凡。设 $S$ 在该固定空间满足误差参数 $\epsilon$ 的子空间嵌入。

**命题（草图残差与原预测误差）。** 设 $0<\epsilon<1$、$S$ 在 $\mathcal W$ 上是嵌入，则

$$
\begin{aligned}
\|A\widehat x-b\|_2&\le\sqrt{\frac{1+\epsilon}{1-\epsilon}}\|r_*\|_2,\\
\|A(\widehat x-x_*)\|_2&\le\sqrt{\frac{2\epsilon}{1-\epsilon}}\|r_*\|_2.
\end{aligned}
$$

**证明。** 对草图极小解的残差用嵌入下界、对原解残差用上界，中间由草图极小性，

$$
(1-\epsilon)\|A\widehat x-b\|_2^2\le\|S(A\widehat x-b)\|_2^2
\le\|Sr_*\|_2^2\le(1+\epsilon)\|r_*\|_2^2.
$$

第一条取平方根即得。再利用 $r_*\perp\operatorname{ran}A$ 得勾股关系 $\|A\widehat x-b\|_2^2=\|r_*\|_2^2+\|A(\widehat x-x_*)\|_2^2$，代入上一界，减去 $\|r_*\|_2^2$，即第二式。证毕。

此外，嵌入在 $\operatorname{ran}A$ 上单射，于是 $\ker(SA)=\ker A$。如果原解与草图解都选最小范数解，它们都属于 $\operatorname{ran}A^T$，并且若最小正奇异值已有下界 $s_0>0$，就能将第二条预测误差除以 $s_0$，得到原变量误差上界。当完整方程一致、$r_*=0$ 时，任何草图极小点都精确满足 $Ax=b$，最小范数选择因而得到完整最小范数解。

为什么选择的嵌入空间必须包含数据方向？例如取 $A=e_1\in\mathbb R^{2\times1}$、$b=e_2$、$S=(1,K)$（$K$ 是任意实数）。此 $S$ 在 $\operatorname{ran}A=\operatorname{span}e_1$ 上精确保持范数，但草图标量问题 $|x-K|$ 的极小值为0、极小点 $x=K$；原拟合残差范数 $\sqrt{K^2+1}$ 可任意大，而原极小点 $x_*=0$ 的残差范数1。只控制矩阵列空间、不控制右端与其交叉方向，不足以认证非一致最小二乘。

## 习题

<div data-mb-exercise="ch200-ex01">

对固定五维子空间，取 $\epsilon=0.2,\eta=0.01$，计算第200.2节的充分样本预算，并解释若该预算超过原行数为何不能把它当作一定高效的压缩方案。

</div>

<div data-mb-exercise="ch200-ex02">

只考虑一个固定单位向量，取 $\epsilon=0.1,s=1000$，计算第200.1节概率界。若要求失败概率至多 $10^{-3}$，用同一界求充分样本数。

</div>

<div data-mb-exercise="ch200-ex03">

对第200.3节的二维反例，核对 $S$ 在 $\operatorname{ran}A$ 上范数保持与草图极小解，计算 $K=10$ 时其原误差与原最优残差的比值。

</div>

<div data-mb-exercise="ch200-ex04">

已认证草图对 $\operatorname{ran}[A,b]$ 的误差参数为0.1，原最优残差范数为0.5，且两解均选最小范数、最小正奇异值至少0.2。分别计算原拟合残差、预测误差与原变量误差的上界。

</div>

<div data-mb-exercise="ch200-ex05">

若数值草图解 $\widetilde x$ 未精确达到草图极小值，但有认证 $\|S(A\widetilde x-b)\|_2^2\le\inf_x\|S(Ax-b)\|_2^2+\xi$（$\xi\ge0$），证明第200.3节可改成

$$
\|A(\widetilde x-x_*)\|_2^2
\le\frac{2\epsilon\|r_*\|_2^2+\xi}{1-\epsilon}.
$$

说明草图嵌入误差和小问题的实际求解误差怎样同时进入原预测误差。

</div>

[本章习题解答](SOLUTIONS.md#第二百章)
