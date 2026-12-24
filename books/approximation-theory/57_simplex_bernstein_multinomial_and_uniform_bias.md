# 第五十七章　单纯形 Bernstein 多项式与多项分布偏差

一元 Bernstein 多项式可视为二项采样后对函数取平均。多个变量的定义域若是单纯形，各坐标受到非负与总和的共同约束，不能简单地独立采样后忽略是否仍在区域内。本章建立以重心坐标进行多项采样的正逼近算子，用期望与协方差证明一致误差界，并计算光滑函数的精确首阶偏差。

## 57.1 重心坐标上的正权和

令 $d\ge1$，标准单纯形为

$$
\Delta_d=\{x=(x_1,\ldots,x_d)\in\mathbb R^d:x_i\ge0,\ \sum_{i=1}^d x_i\le1\},
\qquad x_0=1-\sum_{i=1}^d x_i.
$$

对 $n\ge1$ 及多指标 $k=(k_0,\ldots,k_d)\in\mathbb N_0^{d+1}$，记 $|k|=\sum k_i$ 与 $k'=(k_1,\ldots,k_d)$。定义

$$
(B_nf)(x)=\sum_{|k|=n}\binom nk x_0^{k_0}\cdots x_d^{k_d} f(k'/n),
\qquad
\binom nk=\frac{n!}{k_0!\cdots k_d!}.
$$

约定 $0^0=1$，在边界上也有良好定义。每个节点都属于 $\Delta_d$，权重非负且由多项式定理其总和为 $(\sum_{i=0}^d x_i)^n=1$。因此 $B_n$ 为正线性收缩算子（对一致范数），保持常函数，并且输出为总次数不超过 $n$ 的普通多项式。$d=1$ 时恰退化为 [第一章](01_bernstein_polynomials_and_uniform_approximation.md) 的一元算子。

## 57.2 多项采样的协方差

以概率 $x_i$ 取标准基向量 $e_i\in\mathbb R^d$，$1\le i\le d$，概率 $x_0$ 取零向量。令 $Y_1,\ldots,Y_n$ 独立同分布于此，$W=n^{-1}\sum_{r=1}^nY_r$。则 $W$ 的分布对应上述多项权重，因此 $(B_nf)(x)=\mathbb E f(W)$。

直接有 $\mathbb EY_r=x$ 及 $\mathbb E(Y_rY_r^{\mathsf T})=\operatorname{diag}(x)$，由独立性，

$$
\mathbb EW=x,\qquad
\operatorname{Cov}(W)=\frac1n\big(\operatorname{diag}(x)-xx^{\mathsf T}\big).
$$

因此 $B_n$ 精确再现所有仿射函数。取迹得到

$$
\mathbb E\|W-x\|_2^2
=\frac1n\left(\sum_{i=1}^d x_i-\sum_{i=1}^d x_i^2\right)\le\frac1n.
$$

注意不同坐标一般不独立：$i\ne j$ 时协方差为 $-x_i x_j/n$。这些负相关正是采样总数被固定所产生的结构。

## 57.3 一致逼近与定量模量

若 $f$ 连续，则在紧单纯形内一致连续。记欧氏模量 $\omega_f(\delta)$ 为区域内距离不超过 $\delta$ 的两点函数值差绝对值的上确界。分解大、小距离事件得

$$
|(B_nf)(x)-f(x)|
\le\omega_f(\delta)+2\|f\|_\infty\,\mathbb P(\|W-x\|_2>\delta)
\le\omega_f(\delta)+\frac{2\|f\|_\infty}{n\delta^2}.
$$

先选 $\delta>0$ 使第一项小，再令 $n$ 大，第二项统一小，得 $B_nf\to f$ 一致。若 $f$ 为 Lipschitz 函数，常数 $L$，还可直接由 Cauchy–Schwarz 得

$$
\|B_nf-f\|_\infty\le L/\sqrt n.
$$

这里的维数不直接进入该上界，因为使用了重心坐标的共同约束 $\sum_i x_i\le1$。但对给定函数，其欧氏 Lipschitz 常数本身仍可能依维数而变。

## 57.4 二阶首项与混合导数的贡献

若 $f$ 在包含 $\Delta_d$ 的开邻域上为 $C^2$，记其 Hessian 为 $H_f$。对从 $x$ 到 $W$ 的线段作二阶 Taylor 展开，由仿射再现性，一阶项取期望为零；二阶项为

$$
\frac1{2n}\operatorname{tr}\bigl(H_f(x)(\operatorname{diag}(x)-xx^{\mathsf T})\bigr).
$$

要证明余项对全区域为 $o(1/n)$，可先估四阶矩。每个坐标是独立 Bernoulli 项的平均，对其中心变量展开四次幂，由中心化与独立性消去所有含只出现一次的因子，剩下 $n$ 个四次项与 $3n(n-1)$ 个成对项（均绝对值至多一）。因此 $\mathbb E|W_i-x_i|^4\le3/n^2$，从而 $\mathbb E\|W-x\|_2^4\le3d^2/n^2$。

设 Hessian 在紧单纯形的算子范数模量为 $\omega_H$，Taylor 余项 $R$ 的绝对值不超过 $\tfrac12\omega_H(\|W-x\|_2)\|W-x\|_2^2$。分成 $\|W-x\|\le\delta$ 与较大事件；第一部分乘 $n$ 后至多 $\omega_H(\delta)/2$，第二部分由 $\|W-x\|^2 1_{\{\|W-x\|>\delta\}}\le\|W-x\|^4/\delta^2$ 得统一上界 $O(1/(n\delta^2))$。先令 $n\to\infty$，再令 $\delta\downarrow0$，得到

$$
n((B_nf)(x)-f(x))\longrightarrow
\frac12\operatorname{tr}\bigl(H_f(x)(\operatorname{diag}(x)-xx^{\mathsf T})\bigr)
$$

在单纯形上一致成立。这是多项采样版本的 Voronovskaya 公式。若原函数仅为二次多项式，Taylor 余项为零，公式对每个 $n$ 都成立。由于协方差不是对角矩阵，混合二阶导数通常也进入首阶偏差，不能把各坐标的独立一元误差直接相加。

## 57.5 习题

<div data-mb-exercise="ch57-ex01">

证明单纯形 Bernstein 权重非负且总和为一，解释为什么所有采样节点必在单纯形内部或边界。

</div>

<div data-mb-exercise="ch57-ex02">

从独立分类随机向量的样本平均出发推导协方差公式，特别计算不同坐标的协方差及迹。

</div>

<div data-mb-exercise="ch57-ex03">

在二维单纯形上计算 $B_n(x_1^2)$ 与 $B_n(x_1x_2)$，比较这两个二次函数的一阶偏差。

</div>

<div data-mb-exercise="ch57-ex04">

若 $f$ 满足 Hölder-$\alpha$ 条件 $|f(x)-f(y)|\le L\|x-y\|^\alpha$，$0<\alpha\le1$，直接利用二阶矩给一致逼近的误差界。

</div>

<div data-mb-exercise="ch57-ex05">

对单个坐标的中心化平均，详细展开四阶矩，证明 $\mathbb E|W_i-x_i|^4\le3/n^2$，再导出欧氏四阶矩界并说明它在 Taylor 余项估计中的作用。

</div>

[本章习题解答](SOLUTIONS.md#第五十七章)
