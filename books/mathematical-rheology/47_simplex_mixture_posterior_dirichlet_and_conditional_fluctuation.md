# 第四十七章　可交换类别序列的条件参数、Dirichlet 例子及经验涨落

上一章证明无限有限字母表的可交换序列具有单纯形混合表示，而且其随机参数可由经验频率的几乎必然极限恢复。本章进一步区分两个尺度：有限前缀观测改变了尚未确定的参数分布；给定参数之后，经验频率仍具有普通多项分布的抽样涨落。我们将写出一般的条件参数公式、一个可精确积分的 Dirichlet 例子，以及参数与中心化经验频率的联合极限律。

## 47.1　有限前缀怎样改变参数分布

沿用混合参数 $P=P_\infty$，其先验概率测度为 $\mu$。若前 $n$ 项的指定模式为 $x_1,\dots,x_n$，计数是 $k=(k_1,\dots,k_d)$，且该事件有正概率，则由 (46.3) 与 (46.4)，条件于这一观测后的参数概率测度为
$$
 \mu_k(dp)=
 \frac{\prod_i p_i^{k_i}}{\int\prod_i q_i^{k_i}\,d\mu(q)}\,\mu(dp).
 \tag{47.1}
$$
这里按惯例 $p_i^0=1$ 即使 $p_i=0$。证明是计算参数落在任意 Borel 集 $B$ 与该模式同时发生的概率 $\int_B\prod_i p_i^{k_i}d\mu(p)$ 再除以模式概率。若只条件于计数向量，也会得到同一个公式，因为每个具有该计数的有序模式具有相同的参数核，计数事件只是这些事件的互斥并，组合系数在分子与分母中抵消。

下一项取类别 $j$ 的条件概率是
$$
 \Pr(X_{n+1}=j\mid X_1,\dots,X_n)
   =\int p_j\,d\mu_k(p)
   =\frac{\int p_j\prod_i p_i^{k_i}\,d\mu(p)}
           {\int\prod_i p_i^{k_i}\,d\mu(p)}.
 \tag{47.2}
$$
这个公式适用于任意混合测度，包括单纯形边界上的原子，并且排除了概率零前缀（此时条件分布版本无法由普通除法定义）。

## 47.2　可准确积分的 Dirichlet 混合

给定正参数 $\alpha_1,\dots,\alpha_d$，记 $\alpha_0=\sum_i\alpha_i$。在单纯形内部，以前 $d-1$ 个坐标的 Lebesgue 测度为参考、$p_d=1-\sum_{i<d}p_i$，Dirichlet 分布定义为
$$
 \mu_\alpha(dp)=\frac{\Gamma(\alpha_0)}{\prod_i\Gamma(\alpha_i)}
                    \prod_i p_i^{\alpha_i-1}\,dp_1\cdots dp_{d-1}.
 \tag{47.3}
$$

**引理 47.1（单纯形 Beta 积分）。** 对任意正参数 $a_i$，
$$
 \int_{\mathcal D_{d-1}} \prod_i p_i^{a_i-1}\,dp_1\cdots dp_{d-1}
        =\frac{\prod_i\Gamma(a_i)}{\Gamma(\sum_i a_i)}.
 \tag{47.4}
$$

**证明。** 从独立正变量的 Gamma 积分乘积开始：
$\prod_i\Gamma(a_i)=\int_{(0,\infty)^d}\prod_i x_i^{a_i-1}e^{-\sum_i x_i}\,dx$。
令 $t=\sum_i x_i>0$、$p_i=x_i/t$，即 $x_i=tp_i$。此换元在开正正交体与 $t>0$、单纯形内部之间光滑双射，Jacobian 的绝对值为 $t^{d-1}$（对前 $d-1$ 个 $p_i$ 的列各提一个 $t$，其余行列式的绝对值为一，因为最后一行对应 $p_d=1-\sum_{i<d}p_i$）。新积分的因子为
$$
 t^{\sum_i(a_i-1)}t^{d-1}e^{-t}\prod_i p_i^{a_i-1}
 =t^{\sum_i a_i-1}e^{-t}\prod_i p_i^{a_i-1}.
$$
非负积分可分为两个积分，第一个是 $\Gamma(\sum_i a_i)$，除去它即 (47.4)。证毕。

由 (47.3) 和 (47.4)，在此混合律下任意计数 $k$ 的指定有序模式概率为
$$
 \int\prod_i p_i^{k_i}\,d\mu_\alpha
   =\frac{\Gamma(\alpha_0)}{\Gamma(\alpha_0+n)}
           \prod_i\frac{\Gamma(\alpha_i+k_i)}{\Gamma(\alpha_i)}
   =\frac{\prod_i(\alpha_i)_{k_i}}{(\alpha_0)_n},
 \tag{47.5}
$$
其中 $(a)_k$ 为上升阶乘。乘以不同有序模式数 $n!/\prod_i k_i!$，即得 Dirichlet–multinomial 计数分布。若只需要有序模式概率，不能乘这个计数因子。

在条件参数式 (47.1) 中，将 $\prod_i p_i^{k_i}$ 乘 (47.3) 即得参数更新
$$
 \mu_{\alpha,k}=\mu_{\alpha+k},\qquad
 \Pr(X_{n+1}=j\mid X_1,\dots,X_n)
        =\frac{\alpha_j+k_j}{\alpha_0+n}.
 \tag{47.6}
$$
这可以从 (47.5) 的分子、分母比独立核对，不需要重做单纯形积分。该模型中曾经出现的类别下一次预测概率相应增大，但条件于整个混合参数 $P$ 的完整序列仍独立同分布；这种随观察更新的预测不意味着给定参数后的独立性失效。

## 47.3　参数涨落与抽样涨落的精确协方差分离

用 $Y_j=e_{X_j}$ 表示一热向量，$P_n=n^{-1}\sum_{j=1}^nY_j$。给定 $P=p$，
$$
 \mathbb E(P_n\mid P)=P,\qquad
 \operatorname{Cov}(P_n\mid P)=\frac1n\Sigma(P),\quad
 \Sigma(p)=\operatorname{diag}(p)-pp^{\mathsf T}.
 \tag{47.7}
$$
这是因为每个 $Y_j$ 条件均值为 $p$，二阶矩为 $\operatorname{diag}(p)$，各观测条件独立。由全协方差公式，
$$
 \operatorname{Cov}(P_n)=\operatorname{Cov}(P)
                          +\frac1n\mathbb E\Sigma(P).
 \tag{47.8}
$$
第一个项是混合参数本身的样本间差异，即使 $n\to\infty$ 也不消失；第二项是给定参数后的有限抽样修正。特别地，对类别 $i$，
$\operatorname{Var}(P_{n,i})=\operatorname{Var}(P_i)+n^{-1}\mathbb E[P_i(1-P_i)]$。

在 Dirichlet$(\alpha)$ 例子中，由 (47.5) 的一阶、二阶矩可得
$$
 \mathbb E P_i=q_i=\frac{\alpha_i}{\alpha_0},\qquad
 \mathbb EP_iP_j=\frac{\alpha_i(\alpha_j+\mathbf1_{\{i=j\}})}
                      {\alpha_0(\alpha_0+1)} .
$$
所以 $\operatorname{Cov}(P)=[\operatorname{diag}(q)-qq^{\mathsf T}]/(\alpha_0+1)$，且
$\mathbb E\Sigma(P)=\alpha_0[\operatorname{diag}(q)-qq^{\mathsf T}]/(\alpha_0+1)$。代入 (47.8) 得
$$
 \operatorname{Cov}(P_n)=
       \frac{1+\alpha_0/n}{1+\alpha_0}
                 (\operatorname{diag}(q)-qq^{\mathsf T}).
 \tag{47.9}
$$
例如 $q$ 固定、$\alpha_0$ 变大使参数分布更加集中；而固定 $\alpha_0$ 后增加样本数，仅减小抽样那一项，并不会将随机参数本身的先验分布变成确定点。

## 47.4　中心化经验频率的联合涨落极限

经典有限维中心极限定理在给定 $P=p$ 时给
$\sqrt n(P_n-p)\Rightarrow N(0,\Sigma(p))$；但对随机参数而言，更准确的说法需要保留参数本身。

**定理 47.2（带参数的联合中心极限）。** 对任意单纯形概率混合 $\mu$，
$$
 (P,\sqrt n(P_n-P))\ \Longrightarrow\ (P,Z),
 \tag{47.10}
$$
其中右端 $P$ 的分布为 $\mu$，且条件于 $P=p$ 时 $Z$ 为均值零、协方差 $\Sigma(p)$ 的 Gaussian 向量（允许退化）。

**证明。** 取任意 $u,v\in\mathbb R^d$，在条件于 $P=p$ 后，由独立性得联合特征函数
$$
 \mathbb E\exp(iu\cdot P+i v\cdot\sqrt n(P_n-P))
 =\int e^{iu\cdot p}
 \left[\sum_i p_i \exp\bigl(i v\cdot(e_i-p)/\sqrt n\bigr)\right]^n\,d\mu(p).
$$
对固定 $p$，括号内作二阶 Taylor 展开：零阶项一，一阶项因 $\sum_i p_i(e_i-p)=0$ 消失，二阶项为 $-\frac1{2n}v^{\mathsf T}\Sigma(p)v$。余项为 $O(n^{-3/2})$，因为 $\|e_i-p\|\le2$，对固定 $v$ 可取与 $p$ 无关的余项常数。于是括号的 $n$ 次幂趋于 $\exp(-v^{\mathsf T}\Sigma(p)v/2)$。每个原条件特征函数的模至多一，故按支配收敛积分的极限为
$$
 \int e^{iu\cdot p}\exp(-v^{\mathsf T}\Sigma(p)v/2)\,d\mu(p).
$$
这是一个联合概率律的特征函数：显式取独立于 $P$ 的标准 Gaussian 向量 $\xi\in\mathbb R^d$，并设
$Z=\operatorname{diag}(\sqrt P)\xi-P(\sum_i\sqrt{P_i}\xi_i)$，条件协方差恰为 $\Sigma(P)$，映射还在闭单纯形上有定义是可测的。由多维特征函数连续性定理，得到 (47.10)。证毕。

忽略第一坐标，极限涨落一般是 Gaussian 混合而不必是单一 Gaussian。例如 $d=2$，令 $P$ 以同概率为 $(1,0)$ 或 $(1/2,1/2)$；第一种条件下涨落恒零，第二种第一坐标的方差为 $1/4$，极限第一坐标具有大小 $1/2$ 的零点原子及权 $1/2$ 的非退化正态分布。这不是任何单一正态分布。若误以为应当围绕固定 $\mathbb EP$ 中心化再乘 $\sqrt n$，则参数本身的随机偏离可能按 $\sqrt n$ 放大，导致相应序列不紧。正确的条件涨落尺度应围绕随机参数 $P$。

## 习题

<div data-mb-exercise="ch47-ex01">

**练习 47.1。** 对三类别 Dirichlet$(1,2,3)$ 混合，若观察的计数为 $(2,0,1)$，求条件参数的三个参数及下一项类别概率。

</div>

<div data-mb-exercise="ch47-ex02">

**练习 47.2。** 对三类别 Dirichlet$(1,1,1)$ 混合，计算有序模式 $(1,2,1)$ 的概率，再求计数为 $(2,1,0)$ 的概率。

</div>

<div data-mb-exercise="ch47-ex03">

**练习 47.3。** 若混合参数为确定向量 $p$，由 (47.8) 求经验频率的协方差，并解释它为什么随 $n$ 趋零。

</div>

<div data-mb-exercise="ch47-ex04">

**练习 47.4。** 对 Dirichlet$(2,3,5)$ 混合及样本量 $n=10$，计算经验频率第一坐标的方差，用 (47.9) 表达为精确分数。

</div>

<div data-mb-exercise="ch47-ex05">

**练习 47.5。** 对本章最后的二类别混合例子，求 $\sqrt n(P_{n,1}-P_1)$ 的极限的均值、方差，并解释为什么即使知道这两个矩也不能将极限写成单一 Gaussian。

</div>
