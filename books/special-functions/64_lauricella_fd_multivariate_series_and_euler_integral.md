# 第六十四章　Lauricella FD 多变量级数与 Euler 积分

上一章将具有两个不同参数的 Dirichlet 均值化为 Gauss 超几何函数。这一步自然启发另一个问题：如果参数取三个或更多不同值，是否存在同样明确的多变量级数？本章从 Dirichlet 混合矩直接导出 Lauricella 的 $F_D$ 级数，并用总次数截断给出可计算的尾界。对于特定指数范围，还可将多变量函数表示成一维 Euler 积分，因此不同计算方式能够互相校验。

## 64.1 中心归一化与多指标展开

设 $r\ge2$、$\beta_i>0$、$B=\sum_i\beta_i$，沿用第62章的 Dirichlet 权重 $\boldsymbol U$。令 $x_r=b>0$，其余参数 $x_i=b(1-z_i)$，其中 $1\le i<r$、$z_i<1$（实变量）。则

$$
\sum_{i=1}^r U_i x_i=b\left(1-\sum_{i<r}U_i z_i\right).
$$

取任意实指数 $q$。若 $\eta=\max_{i<r}|z_i|<1$，因为 $\left|\sum_{i<r}U_i z_i\right|\le\eta$，二项公式在这一闭区间内绝对一致收敛：

$$
b^q F_{\boldsymbol\beta,q}(\boldsymbol x)
=\mathbb E\left(1-\sum_{i<r}U_i z_i\right)^{-q}
=\sum_{n=0}^\infty\frac{(q)_n}{n!}\mathbb E\left(\sum_{i<r}U_i z_i\right)^n.
$$

对每个整数 $n$ 使用有限多项式展开，令 $\boldsymbol k=(k_1,\ldots,k_{r-1})\in\mathbb N_0^{r-1}$，$|\boldsymbol k|=\sum_i k_i$。由 Dirichlet 矩公式，

$$
\mathbb E\prod_{i<r}U_i^{k_i}=\frac{\prod_{i<r}(\beta_i)_{k_i}}{(B)_{|\boldsymbol k|}}.
$$

于是得到

$$
\boxed{b^q F_{\boldsymbol\beta,q}(\boldsymbol x)
=\sum_{\boldsymbol k\ge0}
\frac{(q)_{|\boldsymbol k|}}{(B)_{|\boldsymbol k|}}
\prod_{i<r}\frac{(\beta_i)_{k_i}}{k_i!}z_i^{k_i}.}
$$

右侧就是 Lauricella 多变量超几何级数 $F_D^{(r-1)}(q;\beta_1,\ldots,\beta_{r-1};B;z_1,\ldots,z_{r-1})$。当 $r=2$，它恰为第63章的 Gauss 函数 $\;{}_2F_1(q,\beta_1;B;z_1)$；$r=3$ 时是两个变量的 Appell $F_1$。这里的记号由显式级数确定，未假定这些多变量函数具有其他未证明的解析延拓性质。

## 64.2 总次数截断及尾项证书

逐阶展开无需枚举无限多项。对固定 $n$，该阶所有项绝对值之和至多

$$
\frac{|(q)_n|}{n!}
\mathbb E\left(\sum_{i<r}U_i |z_i|\right)^n
\le\frac{(|q|)_n}{n!}\eta^n.
$$

最后使用 $|q+j|\le|q|+j$，以及 $\sum_{i<r}U_i\le1$。这也直接证明多指标级数的绝对收敛。若 $q=0$，级数为常数一；若 $q$ 为负整数，升阶乘在足够高次为零，级数有限。其余情形令 $Q=|q|>0$、$a_n=(Q)_n\eta^n/n!$，对 $\eta>0$ 有

$$
\frac{a_{n+1}}{a_n}=\eta\frac{Q+n}{n+1}.
$$

当截断于总次数 $N$，对所有 $n\ge N+1$，该比值统一不超过

$$
\lambda_N=\eta\max\left\{1,\frac{Q+N+1}{N+2}\right\}.
$$

因为 $\frac{Q+n}{n+1}=1+\frac{Q-1}{n+1}$。若 $\lambda_N<1$，则截断后的绝对误差满足

$$
\left|b^q F-\sum_{|\boldsymbol k|\le N}
\frac{(q)_{|\boldsymbol k|}}{(B)_{|\boldsymbol k|}}
\prod_{i<r}\frac{(\beta_i)_{k_i}z_i^{k_i}}{k_i!}\right|
\le \frac{(Q)_{N+1}\eta^{N+1}}{(N+1)!(1-\lambda_N)}.
$$

当 $\eta=0$ 时，所有正次项为零，截断精确。由于 $\eta<1$，取充分大的 $N$ 总可使 $\lambda_N<1$。这个证书使用的是总次数尾部，并非对每个变量独立截断形成一个矩形索引域。

在正参数问题中，可以直接选 $b=\max_i x_i$ 并将某个最大参数放到最后一位，这样全部 $z_i=1-x_i/b$ 均在 $[0,1)$ 内，自动落入级数收敛域。当参数尺度差过大导致 $\eta$ 接近一，级数仍收敛，但严格尾界会提示计算成本增加，需要考虑其他等价积分或先用变换压缩参数差异。

## 64.3 一维 Euler 积分

当 $0<q<B$ 时，Lauricella $F_D$ 还有一维积分表示。由第63章的 Mellin–Beta 积分，

$$
F_{\boldsymbol\beta,q}(\boldsymbol x)=\frac{\Gamma(B)}{\Gamma(q)\Gamma(B-q)}
\int_0^\infty t^{B-q-1}\prod_{i=1}^r(t+x_i)^{-\beta_i}dt.
$$

令 $t=b(1-u)/u$，于是 $t+x_i=b(1-z_i u)/u$ 对 $i<r$ 成立，且 $t+b=b/u$、$dt=-b\,du/u^2$。将因子相乘并调换积分端点，得到

$$
b^q F_{\boldsymbol\beta,q}(\boldsymbol x)
=\frac1{\mathrm B(q,B-q)}\int_0^1
u^{q-1}(1-u)^{B-q-1}\prod_{i<r}(1-z_i u)^{-\beta_i}du.
$$

这对每个实 $z_i<1$ 仍有效，即使某个 $|z_i|\ge1$。由于 $1-z_i u$ 在闭区间内严格正且连续，新的非整数幂没有分支歧义。若 $\eta<1$，可在积分中逐个展开乘积项；对总次数 $n$ 的项，积分除以 Beta 常数后恰为 $\mathbb E V^n=(q)_n/(B)_n$，其中 $V$ 为 Beta$(q,B-q)$ 的随机变量。于是逐项得到 64.1 的同一个 Lauricella 级数，给出了独立的计算路径。

注意 $q\in(0,B)$ 是这一 Euler 积分端点可积的条件；Dirichlet 均值和 $\eta<1$ 的级数本身对任意实 $q$ 均有定义，不能把一维积分公式未经证明延到该指数范围之外。

## 64.4 参数合并与低阶系数

若存在相同的两个 $z_i$，就对应相同的 $x_i$，由第62章合并性质可把 $\beta_i+\beta_j$ 用作统一参数。级数中也可直接看出这一点：固定这两个变量相同的幂次总和为 $m$，来自二者的 Pochhammer 卷积为

$$
\sum_{\ell=0}^m\frac{(\beta_i)_\ell(\beta_j)_{m-\ell}}{\ell!(m-\ell)!}
=\frac{(\beta_i+\beta_j)_m}{m!},
$$

等式由 $(1-v)^{-\beta_i}(1-v)^{-\beta_j}=(1-v)^{-(\beta_i+\beta_j)}$ 的第 $m$ 项比较得到。若某个 $z_i=0$，可以把其形状参数合并到最后基准坐标的 $\beta_r$ 中。

例如三维形状参数 $\beta=(1/2,1/2,1/2)$，取 $q=1/2$，$z_1,z_2$ 两个变量，$B=3/2$。从级数的零、一、二次系数直接得

$$
b^{1/2}H_{\boldsymbol\beta}(\boldsymbol x)
=1+\frac16(z_1+z_2)
+\frac{3}{40}(z_1^2+z_2^2)+\frac1{20}z_1z_2+\text{总次数至少三的尾项}.
$$

对尾项可直接使用 64.2 的证书。不同变量的二次项系数并不都相同：平方项属于单坐标二阶矩，而混合项还包含多项式展开的两个排列。

## 64.5 习题

<div data-mb-exercise="ch64-ex01">

从 Dirichlet 矩和二项级数推导 Lauricella FD 的多指标级数，并证明其在 $\max_i|z_i|<1$ 时绝对收敛。

</div>

<div data-mb-exercise="ch64-ex02">

证明总次数 $N$ 截断余项的严格上界。设 $q=1/2,\eta=1/4,N=2$，求该证书的具体数值。

</div>

<div data-mb-exercise="ch64-ex03">

由 Mellin–Beta 半轴积分换元推出一维 Euler 积分，并在 $|z_i|<1$ 时逐项积分独立核对多指标系数。

</div>

<div data-mb-exercise="ch64-ex04">

证明相同变量的形状参数合并公式，并说明零变量为何可以合并到基准参数。用这种结论说明两个变量的 $F_D$ 在两变量相等时约化为 Gauss 函数。

</div>

<div data-mb-exercise="ch64-ex05">

对 $\beta=(1/2,1/2,1/2),q=1/2$，直接计算多变量级数的全部零、一、二次系数。若 $z_1=z_2=z$，将二次系数合并并与合并参数的 Gauss 级数核对。

</div>

[本章习题解答](SOLUTIONS.md#第六十四章)
