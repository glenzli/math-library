# 第四十四章　Stieltjes 型 Padé 逼近与 Gauss–Radau 夹逼

由 Taylor 系数构造的有理式未必在原函数的解析区间内无极点。对于具有正测度积分表示的 Stieltjes 型函数，相关 Padé 逼近可写为简单分式的正权和，极点位于负实轴。进一步可在全部正实参数上确定相应误差的方向。Gauss 求积对应下界，附加节点零的 Gauss–Radau 求积对应上界。本章利用正测度下的求积精确性导出这些有理逼近及其误差符号。

## 44.1 正矩与 Gaussian 有理式

设 $\mu$ 是 $[0,1]$ 上有限正测度，支撑为无限集。令 $m_k=\int t^k\,d\mu(t)$ 并考虑

$$
F(z)=\int_0^1 \frac{d\mu(t)}{1+zt}.
$$

在 $|z|<1$ 内可逐项积分，Taylor 系数为 $(-1)^k m_k$。令 $t_j,w_j$（$1\le j\le n$）是 $\mu$ 的 $n$ 点 [Gauss 求积](08_gaussian_quadrature_and_orthogonal_polynomials.md)，节点在开区间内，权重为正，能精确积分次数不超过 $2n-1$ 的多项式。于是

$$
G_n(z)=\sum_{j=1}^{n}\frac{w_j}{1+zt_j}
$$

具有分子次数至多 $n-1$、分母次数 $n$ 且分母常数项一。逐项展开分式，由求积对各矩的精确性可知 $G_n$ 在原点与 $F$ 匹配系数到 $2n-1$ 次，故是 $[n-1/n]_F$。其所有极点都在负实轴，对正实参数，每个分式的分母均大于零。

## 44.2 剩余项为什么是正的

令 $p_n(t)=\prod_{j=1}^n(t-t_j)$。固定 $z>0$，$\xi=-1/z$ 不会等于任何节点，且

$$
A_z(t)=\frac{1-p_n(t)^2/p_n(\xi)^2}{1+zt}
$$

为次数至多 $2n-1$ 的多项式，因为分子能被 $t-\xi$ 整除。在各节点上 $A_z(t_j)=(1+zt_j)^{-1}$，由求积的精确性 $\int A_z\,d\mu=G_n(z)$。因此误差有恒等式

$$
F(z)-G_n(z)=
\frac{1}{p_n(-1/z)^2}
   \int_0^1\frac{p_n(t)^2}{1+zt}\,d\mu(t)>0.
$$

严格不等式来自测度的支撑不包含于有限个节点组成的集合。$z=0$ 时求积同样精确，可直接由常数函数的求积精确性得出，而不在误差恒等式中代入 $-1/z$。将分母改写为 $z^{-2n}\prod_j(1+zt_j)^2$，还得到当 $z\downarrow0$ 时，误差首项为 $z^{2n}\int p_n^2\,d\mu$。该系数是求积首个未精确匹配的矩误差。

## 44.3 从另一个测度得到上界

定义测度 $\sigma$，令 $d\sigma=t\,d\mu$，则 $F(z)=m_0-zF_\sigma(z)$。设 $\tilde t_j,\tilde w_j$ 为 $\sigma$ 的 $n$ 点 Gauss 节点和权，记 $G_{n,\sigma}(z)=\sum_j\tilde w_j/(1+z\tilde t_j)$。将下界乘以负系数 $-z$ 并加上 $m_0$，得到上界：

$$
U_n(z)=m_0-zG_{n,\sigma}(z),\qquad
G_n(z)<F(z)<U_n(z)\quad(z>0).
$$

$U_n$ 具有分子、分母次数均至多 $n$；由于 $F_\sigma-G_{n,\sigma}$ 从 $2n$ 次开始，乘上 $z$ 后匹配到 $2n$ 次，因而是 $[n/n]_F$，并且在 $z=0$ 两边都等于 $m_0$。这也是含节点零的 [Gauss–Radau 求积](25_gauss_radau_lobatto_and_signed_remainders.md)。将 $U_n$ 拆成

$$
U_n(z)=w_0+
           \sum_{j=1}^n\frac{\tilde w_j/\tilde t_j}{1+z\tilde t_j},
\qquad
w_0=m_0-\sum_{j=1}^n\tilde w_j/\tilde t_j.
$$

为证明该求积公式对 $\mu$ 精确到 $2n$ 次，将次数不超过 $2n$ 的任意多项式写成 $B(t)=B(0)+tC(t)$，再利用关于 $\sigma$ 的 Gauss 求积计算 $C$ 的积分。取 $B(t)=\prod_j(1-t/\tilde t_j)^2$，该求积公式的值为 $w_0$。左边是一个非负多项式的正积分，故 $w_0>0$。由此既确定了两端误差的方向，也证明了上界的正权表示。

例如 $\mu$ 是 $[0,1]$ 上 Lebesgue 测度时，$F(z)=\log(1+z)/z$。一点 Gauss 求积的节点为 $1/2$，而对 $\sigma$ 的一步节点为 $2/3$。在 $z=1$，由这两条一点规则导出 $2/3<\log 2<7/10$；无须预先求得 $\log 2$ 的近似值。

## 44.4 习题

<div data-mb-exercise="ch44-ex01">

**1. 给对数夹区间。** 对均匀测度重算 $G_1,U_1$。给出 $z\ge0$ 时两者的间隔以及 $z=1$ 的区间。

</div>

<div data-mb-exercise="ch44-ex02">

**2. 一步区间宽度读出方差。** 用一般的 $m_0,m_1,m_2$ 写出第一对界的精确差值，说明分子的常数为何严格为正，并解释它对应的归一化方差。

</div>

<div data-mb-exercise="ch44-ex03">

**3. 两个原子可以直接还原。** 令 $\mu=(\delta_{1/4}+\delta_{3/4})/2$。由两项分式直接求 $[1/2]_F$，并说明为何此处 $F-G_2$ 可以为零而不违反本章的不等式。

</div>

<div data-mb-exercise="ch44-ex04">

**4. 两边第一次出错的次数。** 分别给出 $F(z)-G_n(z)$ 和 $U_n(z)-F(z)$ 在 $z\downarrow0$ 时的首项，用两个节点多项式的平方积分表示常数。

</div>

<div data-mb-exercise="ch44-ex05">

**5. 固定参数的几何收敛。** 固定 $z>0$，把 $(1+zt)^{-1}$ 在 $t=1/2$ 周围写成几何级数，求一个随 $n$ 几何衰减的上界来控制区间宽度 $U_n(z)-G_n(z)$。

</div>

[本章习题解答](SOLUTIONS.md#第四十四章)
