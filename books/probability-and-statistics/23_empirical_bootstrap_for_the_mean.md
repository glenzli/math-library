# 第二十三章　样本均值的经验自助法（Bootstrap）

仅有一组传感器读数时，经验自助法（Bootstrap）用经验分布代替未知总体分布，通过有放回重抽样近似样本均值的抽样波动。重抽样本均值应以原样本均值为中心，而非未知的总体均值。本章证明独立同分布且方差有限时，条件重抽分布能够近似均值的渐近分布，并讨论极端观测对有限样本重抽分布的影响。

## 23.1　经验分布与条件重抽样

令 $X_1,X_2,\ldots$ 独立同分布，均值 $\mu$，方差 $\sigma^2\in(0,\infty)$。对头 $n$ 个读数，从经验分布 $n^{-1}\sum_{i=1}^n\delta_{X_i}$ 有放回抽 $n$ 次，得到 $X_1^*,\ldots,X_n^*$；同值而来源不同的记录，仍按记录条数给相同权重。下文用 $\Pr^*,\mathbb E^*$ 表示固定原始记录后的条件概率与期望。令
$$
\bar X_n=\frac1n\sum_i X_i,\qquad
s_n^2=\frac1n\sum_i(X_i-\bar X_n)^2,\qquad
T_n^*=\sqrt n(\bar X_n^*-\bar X_n).
$$
条件下 $\mathbb E^*X_i^*=\bar X_n$、$\operatorname{Var}^*(X_i^*)=s_n^2$，各重抽独立，因此 $T_n^*$ 条件均值为零，条件方差为 $s_n^2$。$s_n^2$ 用的是经验分布的方差，分母是 $n$。这种用经验分布替代未知总体的办法称为非参数 bootstrap，可见 [Efron 的原论文](https://doi.org/10.1214/aos/1176344552)（1979）。

## 23.2　样本均值的条件中心极限定理

我们证明对几乎每条原始样本序列，固定该序列后的 $T_n^*$ 弱收敛到 $N(0,\sigma^2)$。由大数律，$\bar X_n\to\mu$ 且 $s_n^2\to\sigma^2$，几乎处处成立。还有一个可直接看出的小量：
$$
\frac{\max_{i\le n}|X_i-\bar X_n|}{\sqrt n}\longrightarrow0
\quad\text{几乎处处}.
\tag{23.1}
$$
对每个 $\epsilon>0$，$\sum_n\Pr(|X_n|>\epsilon\sqrt n)<\infty$，因为 $\mathbb E X_1^2<\infty$，而 $\sum_n\mathbf1_{\{X_1^2>\epsilon^2n\}}\le X_1^2/\epsilon^2$。由 Borel–Cantelli 并取可数个 $\epsilon\downarrow0$ 得 $|X_n|/\sqrt n\to0$。要取前缀最大值，先把有限个早期读数拿开；后面的 $i\le n$ 一旦满足 $|X_i|\le\epsilon\sqrt i$，自然也不超过 $\epsilon\sqrt n$。再扣掉有界的 $\bar X_n$ 就得到 (23.1)。

固定同时满足这些性质的一条样本路径。单次重抽的标准小量 $U_n=(X_1^*-\bar X_n)/\sqrt n$ 的最大绝对值趋于零，且 $\mathbb E^*U_n=0,\mathbb E^*U_n^2=s_n^2/n$。对任意固定 $t\in\mathbb R$，一致的二阶泰勒展开给
$$
\mathbb E^*e^{itU_n}=1-\frac{t^2s_n^2}{2n}+o(1/n).
$$
余项可用 $\mathbb E^*U_n^2$ 乘一个趋于零的系数来控制，因而不用三阶矩。条件独立性给 $T_n^*$ 的特征函数为这一项的 $n$ 次方，趋于 $e^{-t^2\sigma^2/2}$。由特征函数连续性定理，得到所述条件弱收敛；这与对原均值使用的有限方差中心极限定理有同一个极限。

## 23.3　自助样本的方差与标准化

定义 $s_n^{*2}=n^{-1}\sum_i(X_i^*-\bar X_n^*)^2$。先固定原表中心 $\bar X_n$。在同一条样本路径下，若 $D_n=\max_{i\le n}|X_i-\bar X_n|$，则
$$
\operatorname{Var}^*\!\left(\frac1n\sum_{i=1}^n(X_i^*-\bar X_n)^2\right)
\le\frac{\mathbb E^*(X_1^*-\bar X_n)^4}{n}
\le\frac{D_n^2}{n}s_n^2\longrightarrow0.
$$
这里第四次幂只是有限经验分布的一次计算，没有假设总体有第四阶矩。这个平均的条件均值是 $s_n^2\to\sigma^2$；改用重抽均值作中心时，再减去 $(\bar X_n^*-\bar X_n)^2$，后者由条件方差 $s_n^2/n$ 得到条件概率收敛于零。所以 $s_n^*\to\sigma$ 在条件概率下成立，而 $T_n^*/s_n^*$ 的条件弱极限是标准正态。若某个重抽样本的方差恰为零，先任意定义该比值；这个事件的条件概率趋于零。

也可直接用未标准化的 $T_n^*$。取其**精确条件分布**的 $p$ 分位点 $q_{p,n}^*$（分位点定义为使分布函数不低于 $p$ 的那些点的下确界），则对固定 $0<p<1$，它几乎处处趋于 $N(0,\sigma^2)$ 的相应分位点。因为极限分布函数连续且严格上升，可在极限分位点左右选两值夹逼。由此得到基本区间
$$
\left[\bar X_n-\frac{q_{1-\alpha/2,n}^*}{\sqrt n},
      \bar X_n-\frac{q_{\alpha/2,n}^*}{\sqrt n}\right].
$$
将“区间包含 $\mu$”改写成两个分位点夹住 $\sqrt n(\bar X_n-\mu)$，再用普通中心极限定理和分位点趋于常数，得覆盖概率趋于 $1-\alpha$。有限样本条件分布可以离散，计算时若再用有限次模拟近似分位点，还会多一层模拟误差；这里没有承诺区间在小样本下刚好覆盖。

## 习题

<div data-mb-exercise="ch23-ex01">

**23.1** 给定数据 $(2,4,6)$，计算经验均值、经验方差，以及 $\operatorname{Var}^*(\bar X_3^*)$ 与 $\operatorname{Cov}^*(X_1^*,\bar X_3^*)$。

</div>

<div data-mb-exercise="ch23-ex02">

**23.2** 给定原数据 $(0,0,3)$。写出 $\bar X_3^*$ 的精确条件分布，并核对 $T_3^*$ 的条件均值与方差。

</div>

<div data-mb-exercise="ch23-ex03">

**23.3** 每个 $n$ 给一张人为构造的表，其中 $n-1$ 项为零，剩余一项是 $\sqrt n$。求这张表的经验方差和 $T_n^*$ 的条件极限；说明为什么这不与正文的结论矛盾。

</div>

<div data-mb-exercise="ch23-ex04">

**23.4** 把原记录逐项改成 $Y_i=c+dX_i$，其中 $d\ne0$，并用相同的重抽下标生成两套重抽记录。比较未标准化与用重抽标准差标准化后的两套中心化量。$d<0$ 时发生什么变化？

</div>

<div data-mb-exercise="ch23-ex05">

**23.5** 设 $n=100,\bar X_n=10$，$T_n^*$ 的条件 $5\%$ 与 $95\%$ 分位点分别是 $-1.3$ 与 $1.7$。算出基本区间；这些数能直接证明这批记录的区间具有精确的有限样本覆盖率吗？

</div>
