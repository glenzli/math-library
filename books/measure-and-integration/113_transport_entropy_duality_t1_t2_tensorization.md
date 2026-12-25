# 第一百一十三章 运输熵不等式的等价对偶与平方成本张量化

上一章从对数 Sobolev 不等式推出平方 Wasserstein 运输熵界。运输熵本身却不依赖微分或梯度：在一般紧度量空间也可定义。本章给出一次成本、平方成本的精确对偶刻画，并直接从平方成本的下确界卷积证明乘积概率的维数无关张量化。对偶形式将原来对所有概率的运输比较改写为对测试函数的积分不等式，尤其便于处理独立坐标。

## 113.1 两种运输熵条件及熵对偶

设 $(K,d)$ 为紧度量空间、$\mu$ 为 Borel 概率，记 $H(\nu|\mu)$ 为相对熵，取 $C>0$。称 $\mu$ 满足 $T_p(C)$（本章 $p=1,2$），若对所有概率 $\nu$ 有
$$
W_p(\nu,\mu)^2\le2C H(\nu|\mu).
$$
特别 $p=1$ 时是一次运输距离的平方，$p=2$ 时 $W_2^2$ 本身就是平方成本的最小积分。若 $H=+\infty$，不等式自动成立。由 Cauchy–Schwarz 对任一耦合有 $\int d\le(\int d^2)^{1/2}$，故取下确界得 $W_1\le W_2$，所以 $T_2(C)$ 蕴涵 $T_1(C)$。

对任意连续实函数 $h$，第101章的熵对偶与其反向极值为
$$
H(\nu|\mu)=\sup_{h\in C(K)}\left(\int h\,d\nu-\log\int e^h d\mu\right),\quad
\log\int e^h d\mu=\sup_\nu\left(\int h\,d\nu-H(\nu|\mu)\right).
$$
反向极值可直接核对：第一式给上界，而选倾斜概率 $d\nu_h=e^h d\mu/\int e^h d\mu$，则 $\log(d\nu_h/d\mu)=h-\log\int e^h d\mu$，代入恰达等号。这个双向变分关系使运输条件能完全翻译为针对测试函数的指数不等式。

## 113.2 一次成本与中心化 Laplace 变换

**定理。** $T_1(C)$ 等价于对每个 1-Lipschitz 实函数 $g$，每个 $\lambda\in\mathbb R$ 成立
$$
\boxed{\log\int e^{\lambda(g-\int g\,d\mu)}d\mu\le C\lambda^2/2.}
$$
证明正向：只需 $\lambda\ge0$，负号可以通过 $-g$ 处理。由第76章 Lipschitz 对偶，$\int g\,d\nu-\int g\,d\mu\le W_1(\nu,\mu)$。再用第1节反向熵极值，
$$
\log\int e^{\lambda(g-\mu g)}d\mu
\le\sup_\nu(\lambda W_1(\nu,\mu)-H(\nu|\mu)).
$$
由运输条件 $H\ge W_1^2/(2C)$，右端至多 $\sup_{r\ge0}(\lambda r-r^2/(2C))=C\lambda^2/2$。

反向：由熵变分对 $\lambda(g-\mu g)$ 测试，得到 $\lambda(\nu g-\mu g)\le H+C\lambda^2/2$，对每个 $\lambda>0$ 及 1-Lipschitz 函数成立。取函数上确界为 $\lambda W_1(\nu,\mu)$，再取 $\lambda=W_1/C$（距离零时自动，有限熵可直接处理），得 $W_1^2\le2CH$。

因此 $T_1$ 也是所有 Lipschitz 可观察量中心化后的次高斯条件。若 $g$ 的 Lipschitz 常数为 $L>0$，施用 $\pm g/L$ 并由 Markov 优化得
$$
\mu\{|g-\mu g|\ge r\}\le2e^{-r^2/(2CL^2)}\quad(r\ge0).
$$
该集中围绕均值，一般不能直接当成围绕一个任意确定中心的同常数无偏差界。

## 113.3 平方成本与下确界卷积

令 $Q\varphi(x)=\min_{y\in K}(\varphi(y)+d(x,y)^2/2)$，$\varphi\in C(K)$。紧性保证最小值存在，连续性由连续函数在紧积空间的一致连续性得到。平方运输对偶（第83章的连续成本对偶）给
$$
\frac12W_2(\nu,\mu)^2
=\sup_{\varphi\in C(K)}\left(\int Q\varphi\,d\nu-\int\varphi\,d\mu\right).
$$
这是第112章使用的对偶表达，但现在不要求 $K$ 为凸集或 $Q$ 具有 Hamilton–Jacobi 微分式。

**定理。** $T_2(C)$ 等价于
$$
\boxed{\int e^{Q\varphi/C}d\mu\le\exp\left(\frac1C\int\varphi\,d\mu\right)\quad(\varphi\in C(K)).}
$$
若运输条件成立，则对任意 $\nu$ 有 $\nu(Q\varphi)-\mu\varphi\le W_2^2/2\le C H$。再由反向熵极值对 $Q\varphi/C$ 测试，得 $\log\int e^{Q\varphi/C}d\mu=\sup_\nu(\nu(Q\varphi)/C-H)\le\mu\varphi/C$。反向由熵变分及指数条件给 $\nu(Q\varphi)-\mu\varphi\le CH$，对 $\varphi$ 取上确界即为 $W_2^2/2\le CH$。

这个等价式对于非光滑甚至离散空间均有意义。它与 $T_1$ 中普通中心化 Laplace 变换的区别在于，对每个连续势函数先作一次非线性的平方成本最小化，而不仅仅测试固定 Lipschitz 常数的函数。

## 113.4 直接张量化平方成本

设两个紧度量空间 $(K_1,d_1),(K_2,d_2)$ 上的 $\mu_1,\mu_2$ 都满足 $T_2(C)$。在积空间取
$$
d((x_1,x_2),(y_1,y_2))^2=d_1(x_1,y_1)^2+d_2(x_2,y_2)^2 .
$$
对任意连续势 $\varphi$，定义 $Q_1,Q_2$ 分别在第一和第二坐标作平方成本下确界卷积。因成本可加，逐次极小化给
$$
Q\varphi=Q_1Q_2\varphi=Q_2Q_1\varphi .
$$
令 $\bar\varphi(y_2)=\int\varphi(y_1,y_2)d\mu_1(y_1)$。固定 $x_2$，将第3节指数条件用于第一坐标的势 $Q_2\varphi(\cdot,x_2)$，再对第二坐标积分，
$$
\int e^{Q_1Q_2\varphi/C}d(\mu_1\otimes\mu_2)
\le\int e^{(\int Q_2\varphi(y_1,x_2)d\mu_1(y_1))/C}d\mu_2(x_2).
$$
对每个固定候选 $y_2$，有 $Q_2\varphi(y_1,x_2)\le\varphi(y_1,y_2)+d_2(x_2,y_2)^2/2$；先积掉 $y_1$，再取候选下确界，得
$$
\int Q_2\varphi(y_1,x_2)d\mu_1(y_1)\le Q_2\bar\varphi(x_2).
$$
右侧指数积分因而 $\le\int e^{Q_2\bar\varphi/C}d\mu_2\le e^{(\int\bar\varphi\,d\mu_2)/C}$。此即乘积测度的指数对偶，故具有 $T_2(C)$。

归纳推广到任意有限个因子。若各自常数为 $C_i$，取 $C=\max_i C_i$ 即可（增大运输常数保持性质），于是平方和距离下的乘积具有同一 $T_2(C)$，没有因维数产生求和损失。这里证明过程不需要从每个条件测度中选取可测的最优耦合，而是借助连续势函数、积卷积和 Fubini 直接完成。更一般地若距离平方按正权 $a_i$ 求和，在每个因子先将距离乘 $\sqrt{a_i}$，常数相应乘 $a_i$，于是乘积常数为 $\max_i a_i C_i$。

## 113.5 离散例子说明区别

在两点空间 $K=\{0,1\}$，距离 $d(0,1)=1$，$\mu=(1/2,1/2)$。对于 $\nu=(1-p,p)$，任何耦合须至少把 $|p-1/2|$ 移过不同点；最大重合的耦合恰移动这一量，故
$$
W_1(\nu,\mu)=|p-1/2|,\quad W_2(\nu,\mu)^2=|p-1/2|.
$$
相对熵为 $H(p)=p\log(2p)+(1-p)\log(2(1-p))$，内点有 $H(1/2)=H'(1/2)=0$、$H''(p)=1/[p(1-p)]\ge4$。由两次积分或强凸下界，$H(p)\ge2(p-1/2)^2$，并由连续性延拓到端点。因此满足 $T_1(1/4)$，且 $p\to1/2$ 时 $H(p)=2(p-1/2)^2+o((p-1/2)^2)$，常数 $1/4$ 锐。

但 $T_2(C)$ 要求 $|p-1/2|\le2CH(p)$，在 $p\to1/2$ 且 $p\ne1/2$ 时两边分别为一阶和二阶小量，不可能对任意有限 $C$ 成立。这里 $T_1$ 与 Lipschitz 次高斯界完全相容，仍不能替代平方运输熵。这一区别在积空间的维数无关浓缩中将更清楚。

## 习题

<div data-mb-exercise="ch113-ex01">

证明 $T_2(C)$ 蕴涵 $T_1(C)$，并用指数倾斜概率证明反向熵极值公式。

</div>
<div data-mb-exercise="ch113-ex02">

证明一次成本运输熵条件与中心化次高斯 Laplace 不等式的双向等价及 Lipschitz 尾界。

</div>
<div data-mb-exercise="ch113-ex03">

在紧度量空间证明平方运输熵与下确界卷积指数条件双向等价，明确连续成本对偶中的势函数符号。

</div>
<div data-mb-exercise="ch113-ex04">

利用 $Q_1Q_2$ 与平均后的势函数证明平方运输熵张量化，包括 $\sum_i a_i d_i^2$ 加权积距离的常数。

</div>
<div data-mb-exercise="ch113-ex05">

证明均匀两点概率的 $T_1$ 锐常数，及其不满足任何有限常数的 $T_2$。

</div>

[本章习题解答](SOLUTIONS.md#第一百一十三章)
