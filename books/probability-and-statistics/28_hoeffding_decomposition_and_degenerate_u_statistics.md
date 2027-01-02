# 第二十八章　U 统计量的 Hoeffding 分解与退化极限

对称核的 U 统计量通过对样本中的所有固定阶子集取平均而构造。尽管二阶核产生约 $n^2$ 个核值，其中共享观测的各项通常相互依赖。因此，U 统计量的方差阶和极限分布主要由最低非零投影阶数决定。本章建立固定阶数 U 统计量的 Hoeffding 正交分解及精确方差公式，并以对称二点总体的样本方差为例讨论一阶投影为零时的二阶退化极限。

## 28.1　Hoeffding 分解的分量与正交性

设 $X_1,\ldots,X_n$ 独立同分布，$m\le n$ 固定，$h$ 是 $m$ 变量对称核、$\mathbb E h^2<\infty$。目标 $\theta=\mathbb E h(X_1,\ldots,X_m)$，定义
$$
U_n=\binom nm^{-1}\sum_{1\le i_1<\cdots<i_m\le n}h(X_{i_1},\ldots,X_{i_m}).
$$
每项期望为 $\theta$，故 $U_n$ 无偏。第十一章将独立试验的乘积在所有相应大小的指标子集上平均，所得估计量属于此类统计量；下面的分解不要求从充分统计量构造核。

写 $h_s(x_1,\ldots,x_s)=\mathbb E[h(x_1,\ldots,x_s,X_{s+1},\ldots,X_m)]$、$h_0=\theta$。对 $s\ge1$ 定义
$$
\psi_s(x_{1:s})=\sum_{A\subseteq\{1,\ldots,s\}}(-1)^{s-|A|}h_{|A|}(x_A),\qquad
\psi_0=\theta.
\tag{28.1}
$$
例如 $\psi_1(x)=h_1(x)-\theta$，$\psi_2(x,y)=h_2(x,y)-h_1(x)-h_1(y)+\theta$；二阶分量须从二阶条件均值中去除常数及全部一阶分量，故不能将 $h_2-\theta$ 直接视为正交的二阶分量。

**引理 28.1（纯层项的中心化与正交）。** 对每个 $s\ge1$，将 $\psi_s$ 的任一坐标积分掉，给定其余坐标所得期望是零。并且在 $m$ 个位置上有
$$
h(x_{1:m})=\sum_{A\subseteq\{1,\ldots,m\}}\psi_{|A|}(x_A)
\tag{28.2}
$$
几乎处处成立；施加于不同非空指标集合上的这些项在 $L^2$ 中正交。

**证明。** 将包含指标 $j$ 的子集与从中去掉 $j$ 所得的子集一一对应。对 $x_j$ 积分后，两项对应的 $h$ 函数相同而符号相反，故中心化性质成立。把 (28.1) 代入右侧后，一个固定子集 $B$ 的 $h_{|B|}(x_B)$ 系数是 $\sum_{A\supseteq B}(-1)^{|A|-|B|}$，除非 $B$ 是全体，否则为零；全体只出现一次，得 (28.2)。最后两集合不同，总有一个位置只在其中一项；给定其他观测对此位置积分，乘积的期望就是零。所有条件均值、组合和均为平方可积，所以内积有意义。

## 28.2　Hoeffding 分解与方差公式

**定理 28.2（Hoeffding 正交分解与精确方差）。** 记 $U_{n,s}(\psi_s)$ 为阶数为 $s$、核为 $\psi_s$ 的 U 统计量，则
$$
U_n-\theta=\sum_{s=1}^m\binom ms U_{n,s}(\psi_s),\qquad
\operatorname{Var}(U_n)=\sum_{s=1}^m
\frac{\binom ms^2}{\binom ns}\mathbb E[\psi_s(X_{1:s})^2].
\tag{28.3}
$$
若 $\mathbb E\psi_1^2>0$ 且 $m$ 固定，$\sqrt n(U_n-\theta)$ 依分布收敛于方差为 $m^2\mathbb E\psi_1^2$ 的零均值正态分布。

**证明。** 每个固定的 $s$ 元指标子集恰包含于 $\binom{n-s}{m-s}$ 个 m 元指标子集，除以 $\binom nm$ 得系数 $\binom ms/\binom ns$；代入 (28.2) 即得第一式。由引理 28.1，不同非空指标集合对应的各项正交；对固定的 $s$，共有 $\binom ns$ 个同方差项，故得第二式。一阶分量为 $(m/n)\sum_i\psi_1(X_i)$，适用独立同分布中心极限定理。由于 $m$ 固定，其他各阶分量的方差之和为 $O(n^{-2})$，从而乘以 $\sqrt n$ 后依均方趋于零，不改变一阶分量的极限分布。

此结论并非声称所有样本对的核值相互独立，而是在去除共享观测所产生的低阶分量后，**不同指标集合对应的 Hoeffding 分量**相互正交。组合数量增多本身不能使非零一阶分量的标准差缩小到 $1/n$；仅在一阶退化时，二阶及更高阶分量才决定方差阶。

## 28.3　有限秩二阶退化极限

**命题 28.3（有限秩的二阶退化极限）。** 令 $m=2$、$\psi_1=0$，并假设
$\psi_2(x,y)=\sum_{\ell=1}^d\lambda_\ell g_\ell(x)g_\ell(y)$，其中 $d$ 固定、$g_\ell$ 均中心化且 $\mathbb E[g_\ell(X)g_k(X)]=\mathbf1\{\ell=k\}$。则
$$
n(U_n-\theta)\ \Rightarrow\ \sum_{\ell=1}^d\lambda_\ell(Z_\ell^2-1),
\qquad Z_\ell\overset{\rm iid}{\sim}N(0,1).
\tag{28.4}
$$

**证明。** 对单个 $g_\ell$，$2\sum_{i<j}g_\ell(X_i)g_\ell(X_j)=(\sum_i g_\ell(X_i))^2-\sum_i g_\ell(X_i)^2$。因 $\binom n2=n(n-1)/2$，将该项乘以 $n$ 后可写为
$$
\frac n{n-1}\left[\left(n^{-1/2}\sum_i g_\ell(X_i)\right)^2
 -n^{-1}\sum_i g_\ell(X_i)^2\right].
$$
中心化向量的协方差矩阵为单位矩阵，由第十章的一维独立同分布中心极限定理及第五十二章定理 52.2 的 Cramér–Wold 判据，得到独立标准正态分量构成的向量极限。平方项可积，故由第四十六章的强大数定律，其样本平均几乎处处趋于一。对有限多个分量应用第五十二章命题 52.5 的连续映射及 Slutsky 法则，得到 (28.4)。

**例题 28.4（样本方差在对称两点上的反常尺度）。** 取 $h(x,y)=(x-y)^2/2$，假设四阶矩有限，令均值为 $\mu$、方差 $\sigma^2$。则 $\psi_1(x)=((x-\mu)^2-\sigma^2)/2$，$\psi_2(x,y)=-(x-\mu)(y-\mu)$。由 (28.3)，这个 U 统计量（即以 $n-1$ 为分母的样本方差）的方差为
$$
\frac{\mathbb E[(X-\mu)^4]-\sigma^4}{n}+\frac{2\sigma^4}{n(n-1)} .
$$
若 $X$ 在 $-1,1$ 上等概率取值，则一阶分量恒为零，$\sigma^2=1$ 且 $\psi_2(x,y)=-xy$，由命题 28.3 得 $n(U_n-1)\Rightarrow1-Z^2$，其极限并非零均值正态分布。[上一章的多点下界](27_finite_difference_variance_lower_bounds.md)由估计目标的无偏约束建立方差下界；本章则由给定核的正交分量精确确定方差和极限分布。

## 习题

<div data-mb-exercise="ch28-ex01">

$X_i$ 是成功概率为 $p$ 的 Bernoulli 随机变量，核为 $h(x,y,z)=xyz$。分别写出 $\psi_1,\psi_2,\psi_3$，求 $U_n$ 的精确方差（$n\ge3$）。

</div>

<div data-mb-exercise="ch28-ex02">

$X_i$ 在 $\{-1,1\}$ 上等概率，沿用样本方差的核。直接将 $U_n$ 写成 $\overline X$ 的函数，再推出 $n(U_n-1)$ 的极限，并给出有限 $n$ 的精确方差。

</div>

<div data-mb-exercise="ch28-ex03">

令 $h(x_1,\ldots,x_m)=m^{-1}\sum_jq(x_j)$，且 $q(X)$ 平方可积。证明所有高于一阶的 Hoeffding 分量均为零，并把此时的 U 统计量化简。

</div>

<div data-mb-exercise="ch28-ex04">

令 $X=(R,S)$，其中 $R,S$ 为独立公平 $\pm1$，取二阶核 $h((r,s),(r',s'))=rr'-ss'$。求 $nU_n$ 的极限、极限的方差，并说明该非高斯极限是否关于零对称。

</div>

<div data-mb-exercise="ch28-ex05">

令 $h(x,y)=xy$，$\mathbb EX=\mu$、$\operatorname{Var}X=\sigma^2$。直接算不交叠的两对、共享一个下标的两对及同一对的协方差；分别计算上述三类配对的数量，核对 (28.3) 给出的精确方差。

</div>

## 延伸阅读

[Wassily Hoeffding, *A Class of Statistics with Asymptotically Normal Distribution*](https://doi.org/10.1214/aoms/1177730196) 建立了 U 统计量的系统理论，其一阶投影说明在非退化时为何出现中心极限定理。
