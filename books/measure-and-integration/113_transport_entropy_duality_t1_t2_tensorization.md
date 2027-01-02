# 第一百一十三章　运输熵不等式的对偶刻画与平方成本张量化

运输熵不等式只涉及概率测度、距离及相对熵，在一般紧度量空间上也可研究。本章分别建立一次运输成本和平方运输成本的对偶刻画，并利用下确界卷积直接证明平方运输熵不等式的乘积张量化。通过均匀两点空间的反例说明两类条件一般不等价。

## 113.1 两类运输熵条件与相对熵变分公式

设 $(K,d)$ 为紧度量空间、$\mu$ 为 Borel 概率，记 $H(\nu|\mu)$ 为相对熵，取 $C>0$。称 $\mu$ 满足 $T_p(C)$（本章 $p=1,2$），若对任意概率测度 $\nu$ 有
$$
W_p(\nu,\mu)^2\le2C H(\nu|\mu).
$$
特别地， $p=1$ 时是一次成本对应 Wasserstein 距离的平方，$p=2$ 时 $W_2^2$ 即为平方成本的最小耦合成本。若 $H=+\infty$，不等式自动成立。由 Cauchy–Schwarz 对任一耦合有 $\int d\le(\int d^2)^{1/2}$，对所有耦合，$W_1$ 不超过其一次成本；再对平方成本的平方根取下确界得 $W_1\le W_2$，所以 $T_2(C)$ 蕴涵 $T_1(C)$。

对任意连续实函数 $h$，第101章的相对熵变分表示及相应的对偶变分公式为
$$
H(\nu|\mu)=\sup_{h\in C(K)}\left(\int h\,d\nu-\log\int e^h d\mu\right),\quad
\log\int e^h d\mu=\sup_\nu\left(\int h\,d\nu-H(\nu|\mu)\right).
$$
第二个变分公式可直接证明：第一个变分公式给出上界，而取指数倾斜测度 $d\nu_h=e^h d\mu/\int e^h d\mu$，则 $\log(d\nu_h/d\mu)=h-\log\int e^h d\mu$，代入即达到等号。这些变分公式可用于将运输熵条件改写为测试函数的指数积分不等式。

## 113.2 一次运输熵与中心化 Laplace 变换

**定理。** $T_1(C)$ 等价于对任意 1-Lipschitz 实函数 $g$和任意 $\lambda\in\mathbb R$ 均成立
$$
\boxed{\log\int e^{\lambda(g-\int g\,d\mu)}d\mu\le C\lambda^2/2.}
$$
首先证明必要性：只需考虑 $\lambda\ge0$，负参数可通过 $-g$ 得到。由第76章 Lipschitz 对偶，$\int g\,d\nu-\int g\,d\mu\le W_1(\nu,\mu)$。再应用第113.1节的第二个熵变分公式，
$$
\log\int e^{\lambda(g-\mu g)}d\mu
\le\sup_\nu(\lambda W_1(\nu,\mu)-H(\nu|\mu)).
$$
由运输条件 $H\ge W_1^2/(2C)$，可得右端不超过 $\sup_{r\ge0}(\lambda r-r^2/(2C))=C\lambda^2/2$。

反之，由熵变分对 $\lambda(g-\mu g)$ 作为测试函数，得到 $\lambda(\nu g-\mu g)\le H+C\lambda^2/2$，对每个 $\lambda>0$ 及 1-Lipschitz 函数成立。对所有 1-Lipschitz 函数取上确界得到 $\lambda W_1(\nu,\mu)$，再取 $\lambda=W_1/C$（在距离严格正且熵有限时如此选取；其余情形不等式直接成立），得 $W_1^2\le2CH$。

因此 $T_1$ 也是所有 Lipschitz 函数的中心化次高斯指数矩条件。若 $g$ 的 Lipschitz 常数至多为 $L>0$，分别应用于 $\pm g/L$ 并由指数 Markov 不等式及参数优化得到
$$
\mu\{|g-\mu g|\ge r\}\le2e^{-r^2/(2CL^2)}\quad(r\ge0).
$$
若 Lipschitz 常数为零，则函数恒定，任意严格正阈值的尾概率为零。该集中不等式以均值为中心，一般不能将均值替换为任意确定的常数并保持相同尾界。

## 113.3 平方运输熵与下确界卷积

令 $Q\varphi(x)=\min_{y\in K}(\varphi(y)+d(x,y)^2/2)$，$\varphi\in C(K)$。由紧性及函数连续性知最小值存在，连续性由连续函数在紧乘积空间的一致连续性得到。平方成本的运输对偶（第83章的连续成本对偶）给出
$$
\frac12W_2(\nu,\mu)^2
=\sup_{\varphi\in C(K)}\left(\int Q\varphi\,d\nu-\int\varphi\,d\mu\right).
$$
该对偶公式同第112章一致，但无须要求 $K$ 为凸集或 $Q$ 满足 Hamilton–Jacobi 型微分方程。

**定理。** $T_2(C)$ 等价于
$$
\boxed{\int e^{Q\varphi/C}d\mu\le\exp\left(\frac1C\int\varphi\,d\mu\right)\quad(\varphi\in C(K)).}
$$
若运输条件成立，则对任意 $\nu$ 有 $\nu(Q\varphi)-\mu\varphi\le W_2^2/2\le C H$。再利用熵的对偶变分公式对 $Q\varphi/C$ 作为测试函数，得 $\log\int e^{Q\varphi/C}d\mu=\sup_\nu(\nu(Q\varphi)/C-H)\le\mu\varphi/C$。反方向由熵变分表示及指数条件可得 $\nu(Q\varphi)-\mu\varphi\le CH$，对 $\varphi$ 取上确界即得到 $W_2^2/2\le CH$。

该等价条件也适用于非光滑或离散度量空间。它与 $T_1$ 条件的中心化 Laplace 变换刻画不同，须先对连续势函数作平方成本下确界卷积。

## 113.4 平方成本的有限乘积张量化

设两个紧度量空间 $(K_1,d_1),(K_2,d_2)$ 上的概率测度 $\mu_1,\mu_2$ 都满足 $T_2(C)$。在乘积空间中取
$$
d((x_1,x_2),(y_1,y_2))^2=d_1(x_1,y_1)^2+d_2(x_2,y_2)^2 .
$$
对任意连续势 $\varphi$，定义 $Q_1,Q_2$ 分别表示对第一个、第二个坐标作平方成本下确界卷积的算子。由成本的可加性及乘积紧性，逐次最小化（各中间势的连续性也由紧性保证）得到
$$
Q\varphi=Q_1Q_2\varphi=Q_2Q_1\varphi .
$$
令 $\bar\varphi(y_2)=\int\varphi(y_1,y_2)d\mu_1(y_1)$。固定 $x_2$，将第113.3节指数条件应用于第一坐标的势函数 $Q_2\varphi(\cdot,x_2)$，再对第二坐标积分，
$$
\int e^{Q_1Q_2\varphi/C}d(\mu_1\otimes\mu_2)
\le\int e^{(\int Q_2\varphi(y_1,x_2)d\mu_1(y_1))/C}d\mu_2(x_2).
$$
对每个固定的比较点 $y_2$，有 $Q_2\varphi(y_1,x_2)\le\varphi(y_1,y_2)+d_2(x_2,y_2)^2/2$；先对 $y_1$积分，再对比较点取下确界，得
$$
\int Q_2\varphi(y_1,x_2)d\mu_1(y_1)\le Q_2\bar\varphi(x_2).
$$
右侧指数积分因而 $\le\int e^{Q_2\bar\varphi/C}d\mu_2\le e^{(\int\bar\varphi\,d\mu_2)/C}$。即得到乘积测度的指数积分条件，故乘积测度满足 $T_2(C)$。

通过归纳推广至任意有限个因子。若各自常数为 $C_i$，取 $C=\max_i C_i$ 即可（增大运输熵常数不影响不等式成立），于是关于平方和距离的乘积测度仍满足 $T_2(C)$，常数不需要按因子数累加。上述论证通过连续势函数、逐坐标下确界卷积及 Fubini 定理完成，无需选择可测的条件最优耦合。更一般地，若距离平方按正权 $a_i$ 求和，在每个因子先将距离乘 $\sqrt{a_i}$，常数相应乘 $a_i$，于是乘积常数为 $\max_i a_i C_i$。

## 113.5 两点空间上的反例

在两点空间 $K=\{0,1\}$，距离 $d(0,1)=1$，$\mu=(1/2,1/2)$。对于 $\nu=(1-p,p)$，任意耦合至少有 $|p-1/2|$ 的质量需要在异点之间运输；将同点的共同质量优先耦合，恰有该质量需在异点间运输，故
$$
W_1(\nu,\mu)=|p-1/2|,\quad W_2(\nu,\mu)^2=|p-1/2|.
$$
相对熵为 $H(p)=p\log(2p)+(1-p)\log(2(1-p))$，在参数区间内部有 $H(1/2)=H'(1/2)=0$、$H''(p)=1/[p(1-p)]\ge4$。由二阶导数的下界，$H(p)\ge2(p-1/2)^2$，并由连续性延拓到端点。因此满足 $T_1(1/4)$，且 $p\to1/2$ 时 $H(p)=2(p-1/2)^2+o((p-1/2)^2)$，故 $1/4$ 为锐常数。

但 $T_2(C)$ 要求 $|p-1/2|\le2CH(p)$，当 $p\to1/2$ 且 $p\ne1/2$ 时左端和相对熵分别为一阶和二阶小量，故不等式不存在有限常数 $C$。虽然此例中的 $T_1$ 条件与 Lipschitz 次高斯界相容，但平方运输熵不等式不成立。下一章将讨论其在维数无关集中问题中的体现。

![两点概率的一次与平方运输成本的阶数比较](assets/figures/ch113-two-point-transport-order.svg)

图113.1　均匀两点概率的精确比较。以 δ=|p−1/2| 为横轴并使用双对数坐标：W₁²=δ²，W₂²=δ，而相对熵的一半 H(p)/2 在小参数下渐近为 δ²；一阶量不能由固定常数倍的二阶量统一控制。

## 113.6 习题

<div data-mb-exercise="ch113-ex01">

证明 $T_2(C)$ 蕴涵 $T_1(C)$，并用指数倾斜概率证明熵的对偶变分公式。

</div>
<div data-mb-exercise="ch113-ex02">

证明一次成本运输熵条件与中心化次高斯 Laplace 变换不等式的双向等价及 Lipschitz 尾界。

</div>
<div data-mb-exercise="ch113-ex03">

在紧度量空间证明平方运输熵条件与下确界卷积指数不等式等价，明确连续成本对偶中的势函数符号。

</div>
<div data-mb-exercise="ch113-ex04">

利用 $Q_1Q_2$ 与平均后的势函数证明平方运输熵张量化，包括 $\sum_i a_i d_i^2$ 加权积距离的常数。

</div>
<div data-mb-exercise="ch113-ex05">

证明均匀两点概率的 $T_1$ 锐常数，并证明其不满足任何有限常数的 $T_2$。

</div>

[本章习题解答](SOLUTIONS.md#第一百一十三章)
