# 第七十一章　混合 Fourier 衰减与 Smolyak 稀疏梯形求积

上一章的张量求积针对各方向具有解析带宽的函数。现在改为更弱的乘积型代数衰减：混合频率的系数同时沿各方向快速变小，而单个方向未必有指数衰减。若仍立刻使用各方向点数相同的完整张量网格，可能将许多采样耗费在本已很小的混合频率上。本章构造按层级总和截取的稀疏网格，并证明它的误差界和点数阶。

## 71.1 混合 Fourier 系数类

在周期环面 $\mathbb T^d$ 上，考虑如下函数类，其中 $s>1,M>0$：

$$
f(x)=\sum_{\boldsymbol k\in\mathbb Z^d}c_{\boldsymbol k}e^{i\boldsymbol k\cdot x},
\qquad
|c_{\boldsymbol k}|\le M\prod_{j=1}^d(1+|k_j|)^{-s}.
$$

乘积型界比仅控制 $|\boldsymbol k|$ 某个幂次更强地约束多个高频同时出现的情况。由于

$$
\sum_{\boldsymbol k}\prod_j(1+|k_j|)^{-s}
=\left(\sum_{k\in\mathbb Z}(1+|k|)^{-s}\right)^d<\infty,
$$

级数绝对一致收敛，因而可逐项积分、逐项取有限采样。我们需要计算归一化积分 $I(f)=(2\pi)^{-d}\int_{[0,2\pi]^d} f(x)dx=c_{\boldsymbol 0}$。

在一维取嵌套均匀网格 $G_\ell=\{2\pi j/2^\ell:0\le j<2^\ell\}$，其中层级 $\ell\ge0$。定义梯形求积

$$
Q_\ell g=2^{-\ell}\sum_{x\in G_\ell}g(x),\qquad
\Delta_0=Q_0,\quad\Delta_\ell=Q_\ell-Q_{\ell-1}\quad(\ell\ge1).
$$

对一维模式 $e_k(x)=e^{ikx}$，由单位根正交性，

$$
Q_\ell e_k=\mathbf1_{\{2^\ell\mid k\}}.
$$

其中全部正整数均整除零。故 $\Delta_0e_k=1$，对 $\ell\ge1$，

$$
\Delta_\ell e_k=
\mathbf1_{\{2^\ell\mid k\}}-\mathbf1_{\{2^{\ell-1}\mid k\}}.
$$

若 $k=0$，该差为零；若 $k\ne0$，它只在 $\ell=v_2(|k|)+1$ 时为 $-1$，其余为零，$v_2$ 为二进整除次数。

## 71.2 单层及多层的衰减

定义

$$
b_\ell=\sum_{k\in\mathbb Z}(1+|k|)^{-s}|\Delta_\ell e_k|.
$$

对 $\ell=0$，

$$
b_0=1+2\sum_{k=1}^\infty(1+k)^{-s}\le1+2\zeta(s).
$$

当 $\ell\ge1$，非零贡献只可能来自 $k\ne0$ 且 $2^{\ell-1}\mid k$，故

$$
b_\ell\le2\sum_{m=1}^\infty(1+2^{\ell-1}m)^{-s}
\le2^{s+1}\zeta(s)2^{-s\ell}.
$$

设 $C_s=\max\{1+2\zeta(s),2^{s+1}\zeta(s)\}$，则统一有 $b_\ell\le C_s2^{-s\ell}$。对多指标 $\boldsymbol\ell\in\mathbb N_0^d$，定义差值张量

$$
D_{\boldsymbol\ell}=\Delta_{\ell_1}\otimes\cdots\otimes\Delta_{\ell_d},
\qquad |\boldsymbol\ell|=\ell_1+\cdots+\ell_d.
$$

由于 Fourier 模式是各方向指数函数的乘积，利用系数界和绝对收敛，

$$
|D_{\boldsymbol\ell}f|
\le M\prod_{j=1}^d b_{\ell_j}
\le M C_s^d2^{-s|\boldsymbol\ell|}.
$$

特别地 $\sum_{\boldsymbol\ell}|D_{\boldsymbol\ell}f|<\infty$。另一方面，张量矩形内的差分和恰为

$$
\sum_{0\le\ell_i\le R,\ \forall i}D_{\boldsymbol\ell}f
=(Q_R\otimes\cdots\otimes Q_R)f .
$$

对每个非零 Fourier 模式，该张量公式的乘子随 $R\to\infty$ 终究为零，零模式始终为一。由可求和的系数主控级数取极限，得右侧趋于 $I(f)$。因张量差值绝对可和，得到

$$
I(f)=\sum_{\boldsymbol\ell\in\mathbb N_0^d}D_{\boldsymbol\ell}f.
$$

## 71.3 稀疏截取及误差证书

Smolyak 型稀疏求积选用总层级不超过 $L$ 的全部差值张量：

$$
A_Lf=\sum_{|\boldsymbol\ell|\le L}D_{\boldsymbol\ell}f,\qquad L\in\mathbb N_0.
$$

每一个总层级 $n$ 有 $\binom{n+d-1}{d-1}$ 个非负整数组合（隔板法），所以

$$
|I(f)-A_Lf|
\le M C_s^d\sum_{n=L+1}^\infty
\binom{n+d-1}{d-1}2^{-sn}.
$$

这是仅凭 Fourier 衰减假设得到的显式上界，适用于每个 $L$。进一步令

$$
K_{d,s}=\frac{C_s^d}{(d-1)!}
\sum_{j=1}^\infty(j+1)^{d-1}2^{-sj}<\infty .
$$

以 $n=L+j$ 并估计 $\binom{L+j+d-1}{d-1}\le (L+d)^{d-1}(j+1)^{d-1}/(d-1)!$（对 $d=1$ 约定零次幂为一），得到

$$
\boxed{|I(f)-A_L f|\le M K_{d,s}(L+d)^{d-1}2^{-sL}.}
$$

误差指数来自每一层的混合衰减，而多项式因子来自同层多指标的数量。

## 71.4 稀疏采样集合和点数

因为 $G_{\ell-1}\subset G_\ell$，每个 $D_{\boldsymbol\ell}$ 只需其对应张量网格上的样本。取实际统一采样集合

$$
\mathcal G_L=\bigcup_{|\boldsymbol\ell|\le L}
(G_{\ell_1}\times\cdots\times G_{\ell_d}).
$$

记 $N_L=|\mathcal G_L|$。先简单地按网格逐个计数得

$$
N_L\le\sum_{n=0}^L 2^n\binom{n+d-1}{d-1}
\le 2^{L+1}\binom{L+d-1}{d-1}.
$$

为了说明这一点数阶不是过大的重复计数，记 $H_0=G_0$、$H_\ell=G_\ell\setminus G_{\ell-1}$（$\ell\ge1$）。嵌套性使 $\mathcal G_L$ 中每个点都属于唯一的 $\prod_i H_{\ell_i}$，且该最小层级满足 $|\boldsymbol\ell|\le L$。反过来这些差层张量均包含在 $\mathcal G_L$ 内。因此

$$
N_L=\sum_{|\boldsymbol\ell|\le L}\prod_i h_{\ell_i},
\qquad h_0=1,\quad h_\ell=2^{\ell-1}\ (\ell\ge1).
$$

当 $L\ge d$ 时，只计全部坐标层级正且总和为 $L$ 的那些项，便得

$$
N_L\ge 2^{L-d}\binom{L-1}{d-1}.
$$

对固定 $d$、充分大 $L$，二者合起来给出 $N_L\asymp_d 2^L(L+1)^{d-1}$。这里计数的是所选的全部采样网格点，合并求积权重后某些点权重可能刚好为零。

## 71.5 习题

<div data-mb-exercise="ch71-ex01">

证明嵌套梯形公式对单个 Fourier 模式的响应，并计算各层差值的唯一非零正层级。

</div>

<div data-mb-exercise="ch71-ex02">

从逐层 Fourier 响应推导 $b_\ell$ 和 $D_{\boldsymbol\ell}$ 的显式上界，证明全部差值张量绝对可和。

</div>

<div data-mb-exercise="ch71-ex03">

证明全部层级之和等于目标积分，并由总层级截断推导显式误差级 $M K_{d,s}(L+d)^{d-1}2^{-sL}$。

</div>

<div data-mb-exercise="ch71-ex04">

证明网格的差层计数精确式及上下界。对 $d=2,L=0,1,2,3$ 分别计算 $N_L$。

</div>

<div data-mb-exercise="ch71-ex05">

对 $d=2$，证明稀疏公式精确积分 $e^{i(k_1x_1+k_2x_2)}$，如果两个频率都不是零且 $v_2(|k_1|)+v_2(|k_2|)+2\le L$；再说明只有一个非零频率时的允许层级。

</div>

[本章习题解答](SOLUTIONS.md#第七十一章)
