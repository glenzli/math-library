# 第六十二章　Carlson 积分的 Dirichlet 单纯形均值与参数合并

此前将 Carlson 函数表示为半轴积分，并证明参数微分与正项展开。另一种很有帮助的表示，是在一个单纯形上对参数的随机凸组合取幂次平均。它不仅把各参数指数的作用变得清楚，还提供直接的加权均值界、参数合并公式以及更一般的超几何积分。下面从 Gamma 积分导出这个表示，而非把随机权重当成形式符号。

## 62.1 Gamma 变量归一化与 Dirichlet 矩

设 $r\ge2$ 且 $\beta_i>0$，记 $B=\sum_{i=1}^r\beta_i$。令 $G_i$ 独立，其密度为

$$
\frac{g^{\beta_i-1}e^{-g}}{\Gamma(\beta_i)},\qquad g>0.
$$

取 $S=\sum_iG_i$，$U_i=G_i/S$。则 $\boldsymbol U$ 取值于单纯形 $\Delta=\{\boldsymbol u:u_i\ge0,\sum_i u_i=1\}$。用坐标 $(s,u_1,\ldots,u_{r-1})$ 表示 $g_i=su_i$，其中 $u_r=1-\sum_{i<r}u_i$，Jacobian 绝对值为 $s^{r-1}$。可在导数矩阵中提取末 $r-1$ 列的因子 $s$，再把前 $r-1$ 行加到最后一行，得到最后一行首项为一、余项为零，其余子式为单位矩阵到符号，证明该 Jacobian。

故联合密度分解为

$$
\frac{s^{B-1}e^{-s}}{\Gamma(B)}
\cdot\frac{\Gamma(B)}{\prod_i\Gamma(\beta_i)}\prod_i u_i^{\beta_i-1}.
$$

第一项在半轴积分为一，而两项联合积分也为一，所以第二项在单纯形的 $du_1\cdots du_{r-1}$ 下积分为一。两变量独立，$S$ 是形状参数 $B$ 的 Gamma 变量，$\boldsymbol U$ 称为参数 $\boldsymbol\beta$ 的 Dirichlet 权重。特别地，对实数 $c_i$ 满足 $\beta_i+c_i>0$，

$$
\mathbb E\prod_iU_i^{c_i}
=\frac{\Gamma(B)}{\Gamma(B+\sum_i c_i)}
\prod_i\frac{\Gamma(\beta_i+c_i)}{\Gamma(\beta_i)}.
$$

这是把单纯形归一化积分中的各指数改变为 $\beta_i+c_i$ 得到。对非负整数 $c_i$ 可写成 Pochhammer 比值；特别 $\mathbb E U_i=\beta_i/B$。在 $r=1$ 时，定义 $U_1=1$ 即可，矩公式和后面结论自然延续。

## 62.2 随机凸组合的广义负幂

对 $\boldsymbol x$ 的所有坐标严格正，定义

$$
F_{\boldsymbol\beta,q}(\boldsymbol x)
=\mathbb E\left(\sum_i U_i x_i\right)^{-q},\qquad q\in\mathbb R.
$$

这是随机加权均值的负幂。因为 $\min_i x_i\le\sum_i U_i x_i\le\max_i x_i$，期望对任意实数 $q$ 均有限。取 $a_i>0$，用独立 Gamma 变量的 Laplace 公式或直接把积分中的 $g_i$ 尺度化，可得

$$
\prod_i a_i^{-\beta_i}
=\mathbb E\exp\left(-\sum_i(a_i-1)G_i\right).
$$

即使某些 $a_i<1$，相关积分仍然收敛，因为指数最后是 $-a_i g_i$。把 $G_i=SU_i$ 代入，再条件于 $\boldsymbol U$ 对 $S$ 积分，得到关键恒等式

$$
\prod_i a_i^{-\beta_i}
=\mathbb E\left(\sum_iU_i a_i\right)^{-B}.
$$

现在令 $a_i=t+x_i$，其中 $t\ge0$，由于 $\sum_iU_i=1$，有

$$
\prod_i(t+x_i)^{-\beta_i}=\mathbb E(t+M)^{-B},
\qquad M=\sum_i U_i x_i.
$$

当 $B>1$，由 Tonelli 定理交换非负积分，利用 $(B-1)\int_0^\infty(t+M)^{-B}dt=M^{1-B}$，得到

$$
\boxed{H_{\boldsymbol\beta}(\boldsymbol x)
=F_{\boldsymbol\beta,B-1}(\boldsymbol x).}
$$

这与第60章的归一化常数完全一致。它将 Carlson 半轴积分转化为单纯形上的概率平均，而不改变已有的参数范围。

## 62.3 相等参数的合并和极端值

若 $x_i=x_j$，就可把权重 $U_i,U_j$ 合并，新的参数为 $\beta_i+\beta_j$。其严格原因是两个独立 Gamma 变量的和仍为该形状参数的 Gamma 变量，且与其它 $G_k$ 独立。为了验证相加公式，将密度卷积在 $s>0$ 处写为

$$
\frac{e^{-s}}{\Gamma(\beta_i)\Gamma(\beta_j)}
\int_0^s t^{\beta_i-1}(s-t)^{\beta_j-1}dt
=\frac{e^{-s}s^{\beta_i+\beta_j-1}}{\Gamma(\beta_i+\beta_j)},
$$

其中换元 $t=sv$ 后应用 Beta 积分。归一化后 $(U_i+U_j,(U_k)_{k\ne i,j})$ 因而是合并后的 Dirichlet 权重，并且随机线性均值 $M$ 没有变化。这一结论可反复应用到任意多个相同参数，也适用于所有实数 $q$ 的 $F_{\boldsymbol\beta,q}$，而不是只对原来的三个 Carlson 函数成立。

特别地若所有参数都等于 $a>0$，则 $M=a$，所以 $F_{\boldsymbol\beta,q}=a^{-q}$。若参数并非全部相同，Dirichlet 权重几乎处处各为正，随机均值位于最小值与最大值之间，且不是常数。后一个断言来自权重密度在单纯形内部严格正，而线性函数 $M$ 在内部非常数。

## 62.4 加权均值夹逼

设 $q>0$，记 $w_i=\beta_i/B$、$\bar x=\sum_iw_ix_i$。函数 $x^{-q}$ 在正半轴严格凸。先对随机变量 $M$ 应用 Jensen，再对每个固定权重向量中 $M$ 的凸组合应用 Jensen，得到

$$
\bar x^{-q}\le F_{\boldsymbol\beta,q}(\boldsymbol x)
\le\sum_i w_i x_i^{-q}.
$$

当参数不全相同，两边都严格：左边使用非恒定随机均值，右边使用各权重几乎处处严格为正。取 $q=B-1$ 即为 Carlson 函数的加权均值界，通常比仅使用最小、最大参数有更多信息。

亦可计算随机均值的方差。由 62.1 的二阶矩公式，

$$
\mathbb E U_i^2=\frac{\beta_i(\beta_i+1)}{B(B+1)},\qquad
\mathbb E U_iU_j=\frac{\beta_i\beta_j}{B(B+1)}\quad(i\ne j).
$$

展开 $M^2$ 后得到

$$
\operatorname{Var}(M)
=\frac{1}{B+1}\sum_iw_i(x_i-\bar x)^2.
$$

所以固定各权重均值 $w_i$，同时按比例增大所有形状参数，将使随机均值的方差下降。这解释了某些参数集中近似为何合理；不过对于原 $H_{\boldsymbol\beta}$ 同时改变 $\boldsymbol\beta$ 也会改变指数 $q=B-1$，故不能只由方差降低断言 $H$ 单调。

## 62.5 习题

<div data-mb-exercise="ch62-ex01">

从独立 Gamma 密度的尺度换元证明归一化权重与总和独立，以及 Dirichlet 矩公式，明确 Jacobian 和归一化因子。

</div>

<div data-mb-exercise="ch62-ex02">

证明对所有 $a_i>0$ 的恒等式 $\mathbb E(\sum_i U_i a_i)^{-B}=\prod_i a_i^{-\beta_i}$，并通过 $a_i=t+x_i$ 推导 $H_{\boldsymbol\beta}=F_{\boldsymbol\beta,B-1}$。

</div>

<div data-mb-exercise="ch62-ex03">

证明两个独立 Gamma 变量形状参数相加的卷积公式，据此证明任意相等的坐标参数可以合并其 Dirichlet 形状参数而不改变 $F$。

</div>

<div data-mb-exercise="ch62-ex04">

由 Dirichlet 矩推导 $\mathbb EM=\bar x$ 及 $\operatorname{Var}(M)$ 的公式，说明 $\operatorname{Var}(M)=0$ 的充要条件。

</div>

<div data-mb-exercise="ch62-ex05">

对 $\beta=(1/2,1/2,1/2)$ 与 $x=(1,2,3)$，写出两侧加权均值界以及 $\operatorname{Var}(M)$，并判断不等式是否严格。

</div>

[本章习题解答](SOLUTIONS.md#第六十二章)
