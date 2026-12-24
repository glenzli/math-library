# 第九十一章 多尺度空盒与确定性混合求积的锐对数下界

第89章给出了各向异性分数阶 Frolov 确定性求积误差的上界，最小光滑指标的重复方向会产生对数因子；第90章的随机化上界没有该因子，而其中确定性下界只证明了主幂次。这留下一个自然问题：确定性算法中的对数损失是否真是必要的？本章构造同一体积、不同长宽比例的二进空盒，将所有无样本的小函数叠加，利用频带上的近正交控制分数阶能量，由此严格匹配上界。

## 91.1 单层空盒构造和多尺度叠加

考虑第89章定义的混合 Fourier 范数

$$
\|f\|_{\boldsymbol r}^2=
\int_{\mathbb R^d}|\widehat f(\xi)|^2
\prod_{i=1}^d(1+|2\pi\xi_i|^2)^{r_i}\,d\xi.
$$

设所有 $r_i>1/2$，$s=\min_i r_i$，取得该最小值的方向数为 $\nu\ge1$。交换坐标后假设前 $\nu$ 个方向指数均等于 $s$。本章函数均为 $C_c^\infty((0,1)^d)$，属于所讨论的有边界零延拓的混合空间，因而不需要额外证明分数阶边界迹条件。

给定任意有限样本点集 $P\subset[0,1]^d$，$|P|\le n$。投影到前 $\nu$ 维得到点集 $P'$，可能有重复点，数量仍至多 $n$。取整数 $m\ge1$ 使 $2^m\ge2n$。对非负整数多指标 $\boldsymbol j=(j_1,\ldots,j_\nu)$，定义 $|\boldsymbol j|_1=\sum_i j_i$，只选取 $|\boldsymbol j|_1=m$ 的指标集合 $\mathcal J_m$。每个指标确定一套二进盒

$$
B_{\boldsymbol j,\boldsymbol k}
=\prod_{i=1}^\nu (2^{-j_i}k_i,2^{-j_i}(k_i+1)),\qquad
0\le k_i<2^{j_i}.
$$

它们的内部两两不交，体积皆为 $2^{-m}$，总数 $2^m$。每套这样的盒至多 $n$ 个内部含有 $P'$ 中的点；因此至少 $2^m-n\ge2^{m-1}$ 个盒内部无样本，记其指标集合为 $\mathcal E_{\boldsymbol j}$。边界样本不构成问题，因为我们将小函数支撑放在严格的盒内部。

取固定 $\varphi\in C_c^\infty((0,1))$、非负且积分 $c_\varphi>0$，构造

$$
F_{\boldsymbol j}(x)
=\sum_{\boldsymbol k\in\mathcal E_{\boldsymbol j}}
\prod_{i=1}^\nu\varphi(2^{j_i}x_i-k_i).
$$

每个 $F_{\boldsymbol j}$ 均在 $P'$ 上为零，非负，且

$$
\int_{[0,1]^\nu}F_{\boldsymbol j}(x)\,dx
=|\mathcal E_{\boldsymbol j}|\,2^{-m}c_\varphi^\nu
\ge\frac12c_\varphi^\nu.
$$

指标数为 $J_m=|\mathcal J_m|=\binom{m+\nu-1}{\nu-1}$。于是总和 $F=\sum_{\boldsymbol j\in\mathcal J_m}F_{\boldsymbol j}$ 在全部样本点投影处仍为零，积分至少为 $c_\varphi^\nu J_m/2$。要得到最优额外因子，所需能量界是 $\|F\|_{(s,\ldots,s)}\lesssim 2^{sm}\sqrt{J_m}$，而不是直接三角不等式的 $2^{sm}J_m$。

## 91.2 矩形频带上的单层能量衰减

记一维频带 $I_0=\{|\xi|<1\}$，$I_l=\{2^{l-1}\le|\xi|<2^l\}$（整数 $l\ge1$），在 $\nu$ 维中使用矩形频带 $I_{\boldsymbol l}=\prod_i I_{l_i}$。这些集合划分频率空间。令

$$
w_s(\xi)=\prod_{i=1}^\nu(1+|2\pi\xi_i|^2)^s.
$$

固定整数 $M>s$。对任意混合多指标 $\boldsymbol\beta$，使用盒内支撑不交和变量缩放，可计算

$$
\|\partial^{\boldsymbol\beta}F_{\boldsymbol j}\|_2^2
=|\mathcal E_{\boldsymbol j}|\,2^{-m}
\prod_i 2^{2j_i\beta_i}\|\varphi^{(\beta_i)}\|_2^2.
$$

故当每个 $\beta_i$ 是0或 $M$ 时，

$$
\|\partial^{\boldsymbol\beta}F_{\boldsymbol j}\|_2\le
C_{\varphi,M,\nu} 2^{\sum_i j_i\beta_i},
$$

常数与盒集合和尺度无关。

对给定 $\boldsymbol l$，仅在高于空间本身尺度的方向 $l_i>j_i$ 中取 $\beta_i=M$，其余为0。由 Plancherel 和 $|\xi_i|\ge 2^{l_i-1}$ 在这些高频方向成立，

$$
\|\widehat F_{\boldsymbol j}\mathbf1_{I_{\boldsymbol l}}\|_2
\le C 2^{-M\sum_{i:l_i>j_i}(l_i-j_i)}.
$$

再乘以频带上权重平方根的上界 $C2^{s|\boldsymbol l|_1}$，得到

$$
\|w_s^{1/2}\widehat F_{\boldsymbol j}\mathbf1_{I_{\boldsymbol l}}\|_2
\le C 2^{sm}
\prod_{i=1}^\nu
\begin{cases}
2^{-(M-s)(l_i-j_i)},&l_i>j_i,\\
2^{-s(j_i-l_i)},&l_i\le j_i .
\end{cases}
$$

令 $\delta=\min(s,M-s)>0$，便得到统一估计

$$
\|w_s^{1/2}\widehat F_{\boldsymbol j}\mathbf1_{I_{\boldsymbol l}}\|_2
\le C2^{sm}2^{-\delta|\boldsymbol l-\boldsymbol j|_1}.
$$

在低频方向，由权重比提供衰减；在高频方向，由额外整数导数提供衰减。既不需要同一频带上的所有层正交，也不需要 $F_{\boldsymbol j}$ 的矩消失。

## 91.3 卷积控制与锐阶下界

定义非负核 $K(\boldsymbol u)=2^{-\delta|\boldsymbol u|_1}$ 于 $\mathbb Z^\nu$，则 $\sum_{\boldsymbol u}K(\boldsymbol u)<\infty$。对频带内先用三角不等式，再对分离频带平方求和：

$$
\begin{aligned}
\|F\|_{(s,\ldots,s)}^2
&=\sum_{\boldsymbol l}\|w_s^{1/2}\widehat F\mathbf1_{I_{\boldsymbol l}}\|_2^2\\
&\le C^2 2^{2sm}\sum_{\boldsymbol l\in\mathbb Z^\nu}
\left(\sum_{\boldsymbol j\in\mathcal J_m}
K(\boldsymbol l-\boldsymbol j)\right)^2 .
\end{aligned}
$$

此处将 $\boldsymbol l$ 从非负指标扩展到全整数，只增大上界。离散卷积估计来自 $\ell^2$ 的三角不等式：对于任意 $h\in\ell^2$，

$$
\|K*h\|_{\ell^2}\le\sum_{\boldsymbol u}|K(\boldsymbol u)|
\|h(\cdot-\boldsymbol u)\|_{\ell^2}=\|K\|_{\ell^1}\|h\|_{\ell^2}.
$$

无穷和通过有限截断的 Cauchy 性延拓。取 $h=\mathbf1_{\mathcal J_m}$，得到

$$
\|F\|_{(s,\ldots,s)}\le C'2^{sm}\sqrt{J_m}.
$$

若 $\nu<d$，对剩余坐标取固定非负 $\eta\in C_c^\infty((0,1))$、正积分，并置

$$
f(x)=c\,2^{-sm}J_m^{-1/2}
F(x_1,\ldots,x_\nu)\prod_{i=\nu+1}^d\eta(x_i).
$$

空乘积解释为一。由于张量乘积 Fourier 范数的精确因式分解，取正常数 $c$ 足够小且与 $m,n,P$ 无关，即有 $\|f\|_{\boldsymbol r}\le1$。它在 $P$ 上为零，同时

$$
I(f)\ge c'2^{-sm}\sqrt{J_m}.
$$

这是一份可用于任意点集的确定性不可见函数。

**定理（最优确定性混合求积误差）。** 任意使用至多 $n$ 次点值并允许自适应选点的确定性求积算法，在第89章空间的单位球上的最坏误差满足

$$
e_n^{\rm det}\ge c_{\boldsymbol r,d}
n^{-s}(1+\log n)^{(\nu-1)/2}
$$

对所有 $n\ge1$ 成立。

**证明。** 在零函数上运行算法，记录其至多 $n$ 个查询点。对该点集构造上面的 $f$，并取最小的整数 $m$ 使 $2^m\ge2n$，于是 $2n\le2^m<4n$。算法在 $f,-f,0$ 上得到完全相同的零值历史（逐步归纳），故输出相同数 $a$。由 $I(f)>0$，

$$
\max(|a-I(f)|,|a+I(f)|)\ge I(f).
$$

又因为 $\binom{m+\nu-1}{\nu-1}$ 与 $(1+m)^{\nu-1}$ 同阶，且 $m$ 与 $1+\log n$ 同阶，便得下界。

结合第89章的相应 Frolov 上界，以及该章实际样本预算与尺度的常数比较，得到

$$
e_n^{\rm det}\asymp n^{-s}(1+\log n)^{(\nu-1)/2}.
$$

与之对照，第90章证明随机均方根误差最优量级为 $n^{-s-1/2}$。确定性下界的对数来自多个最粗糙坐标中所有相同体积的矩形形状；这里使用相加积分与近正交能量，使这些形状产生真实贡献，而非证明上人为引入的额外因子。

## 习题

<div data-mb-exercise="ch91-ex01">

给定 $n$ 个点，验证每个 $|\boldsymbol j|_1=m$ 的二进划分都有至少 $2^m-n$ 个内部空盒。说明为什么点恰在网格边界不影响零值构造。

</div>
<div data-mb-exercise="ch91-ex02">

详细计算混合导数的 $L^2$ 范数公式，再推导单层矩形频带衰减，包括当某个 $l_i=0$ 时的处理。

</div>
<div data-mb-exercise="ch91-ex03">

证明 $\ell^1$ 核和 $\ell^2$ 输入的卷积估计，从而用近正交而非直接全空间三角不等式得到多层能量的 $\sqrt{J_m}$ 因子。

</div>
<div data-mb-exercise="ch91-ex04">

对任意确定性自适应点值算法证明下界，严格解释在 $f,-f,0$ 上查询序列为何相同。

</div>
<div data-mb-exercise="ch91-ex05">

分别在 $\boldsymbol r=(1,2,3)$、$(3/2,3/2,2)$ 和 $(2,2,2,3)$ 下给出最优确定性及随机均方根误差量级，并解释为什么直接只取一种盒形状不能证明含对数因子的情形。

</div>

[本章习题解答](SOLUTIONS.md#第九十一章)
