# 第九十二章　中性不动点的 Schröder 方程、形式线性化与共振

前几章讨论了吸引、超吸引及抛物不动点的局部坐标。本章研究乘子位于单位圆上的情形，从 Schröder 方程的形式幂级数递推入手区分非共振与共振条件，并证明单位根乘子下解析线性化的充要条件。形式级数的可解性与实际收敛性是不同的问题，后一问题与递推分母的大小有关。

## 92.1 Schröder 方程的形式系数

设 $f$ 为零点附近全纯函数，$f(0)=0$，且

$$
f(z)=\lambda z+\sum_{n\ge2}a_nz^n,\qquad |\lambda|=1.
$$

寻求归一化形式坐标 $h(z)=z+\sum_{n\ge2}b_nz^n$，使其满足

$$
h(f(z))=\lambda h(z).
$$

先将此方程视为形式幂级数恒等式。比较两端的第 $n$ 次系数，得

$$
(\lambda^n-\lambda)b_n
=-a_n-\sum_{j=2}^{n-1}b_j[z^n]f(z)^j.
$$

右端仅依赖此前的 $b_j$ 以及截至 $n$ 次的映射 $f$ 的系数。其中 $[z^n]f^j$ 对 $j\ge2$ 不依赖于 $a_n$，因为若乘积中一个因子取该项，其余 $j-1$ 个因子的次数至少为一，总次数严格大于 $n$。

因此，若 $\lambda$ 不是单位根，则 $\lambda^n-\lambda\ne0$ 对全部 $n\ge2$ 成立，递推唯一确定归一化形式解。由于 $h$ 的一次项系数为一，其形式复合逆存在。若该级数具有正收敛半径，则所得解析函数 $h$ 在原点附近满足方程，由解析反函数定理得到其局部逆，从而将 $f$ 共轭于旋转 $z\mapsto\lambda z$。形式复合逆的存在本身并不能保证相关级数的收敛性。

## 92.2 共振相容条件及线性化障碍

若 $\lambda$ 的阶为 $q$，即 $\lambda^q=1$，且不存在更小的正整数满足此条件，则当 $n\equiv1\pmod q$ 时，递推中的系数 $\lambda^n-\lambda$ 为零。该阶等式不能通过除法确定新系数，而成为此前系数必须满足的相容条件。

例如设

$$
f(z)=\lambda z+z^{q+1}.
$$

当 $2\le n\le q$，各 $a_n=0$ 且没有共振，递推知 $b_n=0$。在 $n=q+1$ 处，左边为零，而右边为 $-1$，相容性失败。因此这个映射连形式线性化也没有（$q=1$ 时直接在二次项失败）。

上述不相容是精确的代数障碍。若解析坐标 $h$ 将映射线性化为 $q$ 阶旋转，则有 $h\circ f^{\circ q}=h$，而 $h$ 局部单叶，故 $f^{\circ q}=\operatorname{id}$。上述例子不可能满足该条件。

## 92.3 有限阶映射的平均线性化

反过来，假定 $\lambda^q=1$，且 $f^{\circ q}(z)=z$ 作为零点附近的全纯函数恒等成立。定义

$$
h(z)=\frac1q\sum_{j=0}^{q-1}\lambda^{-j}f^{\circ j}(z),
$$

其中 $f^{\circ0}$ 为恒等函数。所有有限次迭代在一个充分小的公共邻域上全纯。由于 $(f^{\circ j})'(0)=\lambda^j$，故 $h(0)=0,h'(0)=1$。把自变量换为 $f(z)$，

$$
h(f(z))=\frac{\lambda}{q}\sum_{k=1}^{q}\lambda^{-k}f^{\circ k}(z)
=\lambda h(z),
$$

最后一步使用 $k=q$ 项等于 $k=0$ 项。由解析反函数定理，这就是实际的局部线性化。因此对单位根乘子，解析线性化当且仅当对应的有限次迭代为恒等。形式线性化在单位根情形也有同一充要条件：若有形式坐标，由其形式复合逆可推出 $f^{\circ q}=\operatorname{id}$ 的形式恒等式；因 $f$ 全纯，该恒等式亦在某个原点邻域内解析成立。反之，有限平均构造已经给出收敛的归一化形式解。归一化解不一定唯一：若 $h$ 是一个解，则将 $h$ 后复合 $u\mapsto u+\eta u^{q+1}$（$\eta\in\mathbb C$）仍为归一化解，因为该映射与 $u\mapsto\lambda u$ 交换。

## 92.4 非共振乘子与小分母

若 $\lambda=e^{2\pi i\alpha}$ 且 $\alpha$ 无理，则各递推分母虽非零，却可能任意接近零。确切地说，

$$
|\lambda^n-\lambda|=|e^{2\pi i(n-1)\alpha}-1|
=2|\sin(\pi(n-1)\alpha)|.
$$

设 $\|t\|_{\mathbb R/\mathbb Z}$ 表示实数到最近整数的距离，就有

$$
4\|(n-1)\alpha\|_{\mathbb R/\mathbb Z}
\le|\lambda^n-\lambda|
\le2\pi\|(n-1)\alpha\|_{\mathbb R/\mathbb Z},
$$

这是因为 $\sin(\pi s)$ 在 $0\le s\le1/2$ 时介于 $2s$ 和 $\pi s$ 之间。分母的大小与转角的有理逼近精度直接相关。对无理转角，仅知各递推分母非零，并不能像[吸引点的 Koenigs 构造](88_koenigs_local_linearization_and_attracting_iterates.md)那样推出解析收敛。下一章将构造一个无理乘子及相应全纯函数，使唯一归一化形式解的收敛半径为零。

## 92.5 习题

<div data-mb-exercise="ch92-ex01">

将 $f(z)=\lambda z+a_2z^2+a_3z^3+O(z^4)$ 与 $h=z+b_2z^2+b_3z^3+\cdots$ 逐项复合，求 $b_2,b_3$，并给出相应的非共振条件。

</div>

<div data-mb-exercise="ch92-ex02">

证明若 $\lambda$ 不是单位根，归一化形式线性化解唯一，并解释当其收敛时为什么确实给出局部全纯坐标。

</div>

<div data-mb-exercise="ch92-ex03">

取 $\lambda=-1$、$f(z)=-z+az^2+bz^3+O(z^4)$，求到三阶的共振相容条件，说明为何三阶系数无法任意给定。

</div>

<div data-mb-exercise="ch92-ex04">

若 $\lambda^q=1$ 且 $f^{\circ q}=\operatorname{id}$，重新验证有限平均公式并计算其在零点的导数。

</div>

<div data-mb-exercise="ch92-ex05">

证明 92.4 中递推分母模的双边估计，并说明当 $\lambda^{n_j-1}$ 非常接近一时，形式系数递推可能产生何种收敛障碍。

</div>

[本章习题解答](SOLUTIONS.md#第九十二章)
