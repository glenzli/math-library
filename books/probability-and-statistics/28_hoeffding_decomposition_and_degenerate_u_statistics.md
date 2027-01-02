# 第二十八章　U 统计量的 Hoeffding 分解与退化极限

用所有样本对估计一条对称的量，表面上有约 $n^2$ 份读数。但两对样本经常共享同一个观测，它们并不是一批新的独立数据。真正控制误差的通常仍是那个被许多组合共享的单个读数。若这一层恰好没有影响，剩下的误差则来自纯粹的交互，尺度和极限分布都会改变。本章用逐层扣掉低阶条件均值的办法，给任意固定阶的 U 统计量拆成正交成分。分解不只算出方差，也告诉我们应先检查哪一层非零；样本方差在对称二点模型中就是一个第一层完全消失的例子。

## 28.1　Hoeffding 分解的分量与正交性

设 $X_1,\ldots,X_n$ 独立同分布，$m\le n$ 固定，$h$ 是 $m$ 变量对称核、$\mathbb E h^2<\infty$。目标 $\theta=\mathbb E h(X_1,\ldots,X_m)$，定义
$$
U_n=\binom nm^{-1}\sum_{1\le i_1<\cdots<i_m\le n}h(X_{i_1},\ldots,X_{i_m}).
$$
每项期望为 $\theta$，故 $U_n$ 无偏。第十一章估计连续几次成功的概率时，把一组乘积平均到所有位置即可得到这类统计量；下面的分解也适用于不从充分统计量出发的核。

写 $h_s(x_1,\ldots,x_s)=\mathbb E[h(x_1,\ldots,x_s,X_{s+1},\ldots,X_m)]$、$h_0=\theta$。对 $s\ge1$ 定义
$$
\psi_s(x_{1:s})=\sum_{A\subseteq\{1,\ldots,s\}}(-1)^{s-|A|}h_{|A|}(x_A),\qquad
\psi_0=\theta.
\tag{28.1}
$$
例如 $\psi_1(x)=h_1(x)-\theta$，$\psi_2(x,y)=h_2(x,y)-h_1(x)-h_1(y)+\theta$；第二项必须先扣掉所有单点影响，不能直接把 $h_2-\theta$ 当成独立的新波动。

**引理 28.1（纯层项的中心化与正交）。** 对每个 $s\ge1$，将 $\psi_s$ 的任一坐标积分掉，给定其余坐标所得期望是零。并且在 $m$ 个位置上有
$$
h(x_{1:m})=\sum_{A\subseteq\{1,\ldots,m\}}\psi_{|A|}(x_A)
\tag{28.2}
$$
几乎处处成立；施加于不同非空指标集合上的这些项在 $L^2$ 中正交。

**证明。** 将含某个位置 $j$ 的子集与去掉 $j$ 的子集配对。积分 $x_j$ 使两者的 $h$ 项相同而符号相反，故中心化成立。把 (28.1) 代入右侧后，一个固定子集 $B$ 的 $h_{|B|}(x_B)$ 系数是 $\sum_{A\supseteq B}(-1)^{|A|-|B|}$，除非 $B$ 是全体，否则为零；全体只出现一次，得 (28.2)。最后两集合不同，总有一个位置只在其中一项；给定其他观测对此位置积分，乘积的期望就是零。所有条件均值、组合和均为平方可积，所以内积有意义。

## 28.2　Hoeffding 分解与方差公式

**定理 28.2（Hoeffding 正交分解与精确方差）。** 记 $U_{n,s}(\psi_s)$ 为在全样本中平均 $s$ 元的 $\psi_s$，则
$$
U_n-\theta=\sum_{s=1}^m\binom ms U_{n,s}(\psi_s),\qquad
\operatorname{Var}(U_n)=\sum_{s=1}^m
\frac{\binom ms^2}{\binom ns}\mathbb E[\psi_s(X_{1:s})^2].
\tag{28.3}
$$
若 $\mathbb E\psi_1^2>0$ 且 $m$ 固定，$\sqrt n(U_n-\theta)$ 趋于方差为 $m^2\mathbb E\psi_1^2$ 的中心正态。

**证明。** 每个固定的 $s$ 元子集在大组合中出现 $\binom{n-s}{m-s}$ 次，除以 $\binom nm$ 得 $\binom ms/\binom ns$；代入 (28.2) 给第一式。由引理 28.1，所有不同的非空集合之间无交叉项；对固定 $s$ 有 $\binom ns$ 项同方差，所以得到第二式。首阶是 $(m/n)\sum_i\psi_1(X_i)$，普通独立同分布中心极限定理适用。其余各阶因 $m$ 固定，方差总和是 $O(n^{-2})$，乘 $\sqrt n$ 后均方趋零，故不会改变首阶的极限。

这不是说许多成对误差真的彼此独立。它说剔除共享的单点波动后，**特定的正交余项**没有交叉方差。次数多的组合不会使一阶误差神奇地缩成 $1/n$；一阶真的消失才会改尺度。

## 28.3　有限秩二阶退化极限

**命题 28.3（有限秩的二阶退化极限）。** 令 $m=2$、$\psi_1=0$，并假设
$\psi_2(x,y)=\sum_{\ell=1}^d\lambda_\ell g_\ell(x)g_\ell(y)$，其中 $d$ 固定、$g_\ell$ 均中心化且 $\mathbb E[g_\ell(X)g_k(X)]=\mathbf1\{\ell=k\}$。则
$$
n(U_n-\theta)\ \Rightarrow\ \sum_{\ell=1}^d\lambda_\ell(Z_\ell^2-1),
\qquad Z_\ell\overset{\rm iid}{\sim}N(0,1).
\tag{28.4}
$$

**证明。** 对单个 $g_\ell$，$2\sum_{i<j}g_\ell(X_i)g_\ell(X_j)=(\sum_i g_\ell(X_i))^2-\sum_i g_\ell(X_i)^2$。因 $\binom n2=n(n-1)/2$，乘 $n$ 后相应项是
$$
\frac n{n-1}\left[\left(n^{-1/2}\sum_i g_\ell(X_i)\right)^2
 -n^{-1}\sum_i g_\ell(X_i)^2\right].
$$
中心化向量的协方差为单位阵，多元中心极限定理（也可对每个固定线性组合用一维定理）给独立标准正态极限。平方和平均由大数律趋于一。对有限多个分量应用连续映射，得到 (28.4)。

**例题 28.4（样本方差在对称两点上的反常尺度）。** 取 $h(x,y)=(x-y)^2/2$，假设四阶矩有限，令均值为 $\mu$、方差 $\sigma^2$。则 $\psi_1(x)=((x-\mu)^2-\sigma^2)/2$，$\psi_2(x,y)=-(x-\mu)(y-\mu)$。由 (28.3)，这个 U 统计量（即以 $n-1$ 为分母的样本方差）的方差为
$$
\frac{\mathbb E[(X-\mu)^4]-\sigma^4}{n}+\frac{2\sigma^4}{n(n-1)} .
$$
若 $X$ 在 $-1,1$ 间等概率，一阶恒为零，$\sigma^2=1$ 且 $\psi_2(x,y)=-xy$，于是 $n(U_n-1)\Rightarrow1-Z^2$，不是中心正态。比较之下， [上一章的多点下界](27_finite_difference_variance_lower_bounds.md) 从估计目标的约束出发判定方差，而这里从实际核的各交互层出发确定方差与极限。

## 习题

<div data-mb-exercise="ch28-ex01">

$X_i$ 是概率为 $p$ 的 Bernoulli，核为 $h(x,y,z)=xyz$。分别写出 $\psi_1,\psi_2,\psi_3$，求 $U_n$ 的精确方差（$n\ge3$）。

</div>

<div data-mb-exercise="ch28-ex02">

$X_i$ 在 $\{-1,1\}$ 上等概率，沿用样本方差的核。直接将 $U_n$ 写成 $\overline X$ 的函数，再推出 $n(U_n-1)$ 的极限，并给出有限 $n$ 的精确方差。

</div>

<div data-mb-exercise="ch28-ex03">

令 $h(x_1,\ldots,x_m)=m^{-1}\sum_jq(x_j)$，且 $q(X)$ 平方可积。证明高于一阶的纯层项全为零，并把此时的 U 统计量化简。

</div>

<div data-mb-exercise="ch28-ex04">

令 $X=(R,S)$，其中 $R,S$ 为独立公平 $\pm1$，取二阶核 $h((r,s),(r',s'))=rr'-ss'$。求 $nU_n$ 的极限、极限的方差，并说明该非高斯极限是否关于零对称。

</div>

<div data-mb-exercise="ch28-ex05">

令 $h(x,y)=xy$，$\mathbb EX=\mu$、$\operatorname{Var}X=\sigma^2$。直接算不交叠的两对、共享一个下标的两对及同一对的协方差；数清这三类，核对 (28.3) 给出的精确方差。

</div>

## 延伸阅读

[Wassily Hoeffding, *A Class of Statistics with Asymptotically Normal Distribution*](https://doi.org/10.1214/aoms/1177730196) 建立了 U 统计量的系统理论，其一阶投影说明在非退化时为何出现中心极限定理。
