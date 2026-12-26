# 第一章　整数的乘法怎样进入 Dirichlet 级数

平方倒数的和 $1+1/2^2+1/3^2+\cdots$ 可以从素数出发重排。只用素数 $2$ 和 $3$，先得到由 $2^i3^j$ 的平方倒数组成的那部分和。逐个添入其他素数，才能恢复全部正整数。把指数 $2$ 换成复变量之后，需要判断哪些重排有充分的收敛保证，还要说明有限乘积的极限为什么不会变成零。

## 1.1 绝对收敛给出统一的半平面控制

写 $s=\sigma+it$，其中 $\sigma=\operatorname{Re}s$。对 $x>0$，固定记号 $x^{-s}=\exp(-s\log x)$，这里 $\log x$ 是实对数。所以 $|x^{-s}|=x^{-\sigma}$，且 $(xy)^{-s}=x^{-s}y^{-s}$。对复数序列 $a(n)$（$n\ge1$），考虑 Dirichlet 级数
$$
D_a(s)=\sum_{n=1}^{\infty}a(n)n^{-s}.
$$

**命题 1.1（绝对与局部一致收敛）。** 若 $D_a$ 在某个 $s_0$ 绝对收敛，设 $\sigma_0=\operatorname{Re}s_0$，则它在闭半平面 $\operatorname{Re}s\ge\sigma_0$ 绝对且一致收敛，并在开半平面 $\operatorname{Re}s>\sigma_0$ 上全纯。

**证明。** 绝对收敛的假设正是 $\sum_{n\ge1}|a(n)|n^{-\sigma_0}<\infty$。若 $\operatorname{Re}s\ge\sigma_0$，则 $|a(n)n^{-s}|\le |a(n)|n^{-\sigma_0}$，与虚部无关。Weierstrass 判别法由此给出绝对和一致收敛。每个有限部分和都是整函数，在开半平面的每个紧集上一致收敛，所以其极限全纯。这里用到全纯函数序列的局部一致极限定理。参阅 [Cornell 复分析讲义〈Series and Products〉中的 Weierstrass 定理](https://pi.math.cornell.edu/~dmehrle/notes/old/complexanalysis1.pdf#page=41)。

例如若 $|a(n)|\le C n^\kappa$，其中 $C\ge0$、$\kappa\in\mathbb R$ 固定，则在 $\operatorname{Re}s>\kappa+1$ 上绝对且局部一致收敛。对这个开半平面里的任一紧集，取 $\operatorname{Re}s$ 的最小值作比较指数，就得到这一紧集上的一致收敛。特别地，
$$
\zeta(s)=\sum_{n=1}^\infty n^{-s}
$$
在 $\operatorname{Re}s>1$ 上定义全纯函数。它的绝对收敛区恰是这个开半平面，因为 $\sum n^{-\sigma}$ 在且仅在 $\sigma>1$ 时收敛。

## 1.2 两个级数的乘积按整数的因子重组

若 $a,b$ 是定义在正整数上的复值函数，定义它们的 **Dirichlet 卷积**为
$$
(a*b)(n)=\sum_{d\mid n}a(d)b(n/d).
$$
这里 $d$ 遍历正因子，和总是有限的。

**定理 1.2（乘积与卷积）。** 在 $D_a(s),D_b(s)$ 都绝对收敛的每个点 $s$，$D_{a*b}(s)$ 也绝对收敛，且
$$
D_a(s)D_b(s)=D_{a*b}(s).
\tag{1.1}
$$

**证明。** 令 $\sigma=\operatorname{Re}s$。乘积的双重级数绝对收敛，因为
$$
\sum_{m,n\ge1}|a(m)b(n)(mn)^{-s}|
=\left(\sum_{m\ge1}|a(m)|m^{-\sigma}\right)
 \left(\sum_{n\ge1}|b(n)|n^{-\sigma}\right)<\infty.
$$
因此可以按 $k=mn$ 对所有项分组。每组的系数是 $\sum_{m\mid k}a(m)b(k/m)=(a*b)(k)$，给出 (1.1)。分组后的级数也绝对收敛，因为每组的绝对值不超过组内各项绝对值之和。

**例 1.1。** 若 $a(n)=b(n)=1$，则 $(a*b)(n)$ 为正因子个数。用 $d(n)$ 表示这一数目，便有 $\zeta(s)^2=\sum_{n\ge1}d(n)n^{-s}$（$\operatorname{Re}s>1$）。例如 $6$ 的四个正因子 $1,2,3,6$ 来自 $(1,6),(2,3),(3,2),(6,1)$ 四种有序乘积，故 $6^{-s}$ 的系数为 $4$。

## 1.3 先取有限素数乘积，再证明极限非零

**定理 1.3（Euler 乘积及非消失）。** 对 $\sigma=\operatorname{Re}s>1$，有
$$
\zeta(s)=\prod_{p\ {\rm prime}}(1-p^{-s})^{-1},
\qquad
|\zeta(s)|\ge \exp\big(-(\zeta(\sigma)-1)\big)>0 .
\tag{1.2}
$$
这里无限乘积是按素数上限 $Y\to\infty$ 取有限乘积的极限，这个极限在 $\operatorname{Re}s>1$ 上局部一致。

**证明。** 令 $Y\ge2$ 为整数。每个 $|p^{-s}|=p^{-\sigma}<1$，因此有限个 Euler 因子可各自展开成绝对收敛的等比级数。乘起来，再按素因子分解的唯一性重组，得到
$$
\prod_{p\le Y}(1-p^{-s})^{-1}
=\sum_{\substack{n\ge1\\ n\text{ 的每个素因子都}\le Y}}n^{-s}.
\tag{1.3}
$$
$n=1$ 对应所有指数都为零。右边漏掉的整数都大于 $Y$，因此
$$
\left|\zeta(s)-\prod_{p\le Y}(1-p^{-s})^{-1}\right|
\le \sum_{n>Y}n^{-\sigma}
\le \frac{Y^{1-\sigma}}{\sigma-1}.
\tag{1.4}
$$
最后一步用递减函数 $x^{-\sigma}$ 的积分比较。若 $\sigma\ge1+\delta$，其中 $\delta>0$，右边至多为 $Y^{-\delta}/\delta$。所以有限乘积在任意这样的闭半平面上一致趋于 $\zeta$。

为证明非消失，对每个有限乘积取模。由 $|1-p^{-s}|\le 1+p^{-\sigma}\le \exp(p^{-\sigma})$，可得
$$
\left|\prod_{p\le Y}(1-p^{-s})^{-1}\right|
\ge\exp\left(-\sum_{p\le Y}p^{-\sigma}\right)
\ge\exp\big(-(\zeta(\sigma)-1)\big).
$$
右端与 $Y$ 无关且严格为正。令 $Y\to\infty$，用绝对值的连续性得到 (1.2) 的下界。

这个乘积公式可与 [NIST DLMF，§27.4，式 (27.4.3)](https://dlmf.nist.gov/27.4.E3) 对照。

## 习题

[本章题解](SOLUTIONS.md#第一章)

<div data-mb-exercise="ch01-ex01">

**1.1。** 求 $\sum_{n\ge1}n^{2-s}$ 的绝对收敛区。对任意 $\delta>0$，在 $\operatorname{Re}s\ge3+\delta$ 上给出截断到正整数 $N$ 时的一致误差界。

</div>

<div data-mb-exercise="ch01-ex02">

**1.2。** 对 $\operatorname{Re}s>2$，把 $\zeta(s-1)\zeta(s)$ 写成 Dirichlet 级数，并求 $12^{-s}$ 的系数。

</div>

<div data-mb-exercise="ch01-ex03">

**1.3。** 设 $\mu(1)=1$。当 $n$ 有平方素因子时置 $\mu(n)=0$，当 $n$ 是 $k$ 个不同素数之积时置 $\mu(n)=(-1)^k$。用卷积证明 $\sum_{n\ge1}\mu(n)n^{-s}=1/\zeta(s)$（$\operatorname{Re}s>1$）。

</div>

<div data-mb-exercise="ch01-ex04">

**1.4。** 在 $\operatorname{Re}s>1$ 上，去掉 Euler 乘积的 $p=2$ 因子后所得函数为何？用奇整数的 Dirichlet 级数写出它，并说明它在此半平面为何非零。

</div>

<div data-mb-exercise="ch01-ex05">

**1.5。** 证明对 $\operatorname{Re}s\ge2$ 有 $|\zeta(s)|\ge e^{-1}$，且截到素数上限 $Y$ 的乘积误差至多为 $1/Y$。在 $s=2$、$Y=3$ 时计算有限乘积的值。

</div>
