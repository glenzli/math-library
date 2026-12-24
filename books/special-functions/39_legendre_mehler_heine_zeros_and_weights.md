# 第三十九章　Legendre 的 Mehler–Heine 极限：端点零点和 Gaussian 权重

在区间的中部，Legendre 多项式的零点以近似均匀的角步长排开。到了 $x=1$ 附近，角变量与坐标之间多了一次平方关系，最靠近端点的几个零点不能再直接用固定角度的余弦近似。本章把角坐标放大到 $1/n$ 尺度，显示出普通 Bessel 函数 $J_0$。取 $n+1/2$ 而不取 $n$，还能消掉第一个误差项。这个修正会同时反映在极端零点的位置和 Gaussian 求积权重上。

## 39.1 在复圆盘里放大端点

令 $\ell_n=n+1/2$、$F_n(z)=P_n(\cos(z/\ell_n))$。上一章的积分表示因两边关于 $\theta$ 都是整函数，同样适用于复角 $\theta=z/\ell_n$。固定 $R>0$，以下估计在 $|z|\le R$ 且 $0\le u\le\pi$ 上一致。令 $c=\cos u$，对足够大的 $n$，$w_\theta(u)=\cos\theta+i\sin\theta\,c$ 一致接近一，可以取近零的对数。展开得

$$
\log w_\theta(u)
=i\theta c-\tfrac12\theta^2(1-c^2)+O_R(\ell_n^{-3}) .
$$

代入 $n=\ell_n-1/2$，指数化可得

$$
w_\theta(u)^n=
e^{izc}\left[1+\frac1{\ell_n}
  \left(-\frac{izc}{2}-\frac{z^2(1-c^2)}2\right)
  +O_R(\ell_n^{-2})\right].
$$

首项的平均就是

$$
J_0(z)=\frac1\pi\int_0^\pi e^{iz\cos u}\,du .
$$

只需把指数按幂级数展开并使用偶次余弦矩，就读出 [Bessel 正则级数](04_bessel_equation_regular_series.md) 的 $m=0$ 情形。因此不需要把极限函数另作定义。

## 39.2 半阶平移消掉第一个修正

$\ell_n^{-1}$ 项表面上有两个不同来源：$n$ 和 $\ell_n$ 不同，以及对数的二阶项。把整项合起来：

$$
e^{iz\cos u}\left(-\frac{iz\cos u}{2}
                   -\frac{z^2\sin^2u}{2}\right)
=-\frac{iz}{2}\frac{d}{du}\bigl(\sin u\,e^{iz\cos u}\bigr).
$$

两端的 $\sin u$ 为零，积分后恰好没有一阶修正。于是

$$
P_n(\cos(z/\ell_n))=J_0(z)+O_R(\ell_n^{-2})\qquad (|z|\le R).
$$

这给出端点处的 Mehler–Heine 极限和一个有用的精度修正。在略大的圆盘上先用该一致界，再按 Cauchy 公式求导，也能得到 $F_n'(z)=J_0'(z)+O_R(\ell_n^{-2})$。这是下一步识别零点数目所需的导数信息；只有函数值收敛时，不足以直接排除同一个小区间里多出的成对零点。

## 39.3 用简单零点追踪最大的几个节点

记 $j_{0,k}$ 为 $J_0$ 的第 $k$ 个正零点，[第八章](08_bessel_positive_zeros_and_orthogonality.md) 说明这些零点简单。固定 $k$，选 $R$ 位于第 $k$ 与第 $k+1$ 个正零点之间。给 $[0,R]$ 中的每个零点取不相交的小邻域，其中导数不为零且符号固定。在其余闭集上 $|J_0|$ 有正下界。函数值与导数的一致收敛保证：其余部分没有 $F_n$ 零点，每个邻域里因两端异号而恰有一个。随 $z$ 增大，$\cos(z/\ell_n)$ 在这一段单调下降，所以这些点对应 $P_n$ 最大的 $k$ 个零点。

若 $x_{n,k}$ 是从大到小第 $k$ 个 $P_n$ 零点，设 $z_{n,k}=\ell_n\arccos x_{n,k}$。在小邻域内 $|J_0'|$ 有正下界，而 $|J_0(z_{n,k})|=O(\ell_n^{-2})$，故均值定理给 $z_{n,k}=j_{0,k}+O_k(\ell_n^{-2})$。代回余弦展开，

$$
x_{n,k}=1-\frac{j_{0,k}^2}{2\ell_n^2}+O_k(\ell_n^{-4}).
$$

误差常数允许依赖 $k$，所以这里只追踪固定编号的端点节点，不能把结论原样移到随 $n$ 增长的节点编号上。求积权重同样在端点以 $\ell_n^{-2}$ 为尺度，常数由 $J_0'$ 在对应零点的值给出，见本章最后一题。

## 39.4 习题

<div data-mb-exercise="ch39-ex01">

**1. 积分确实给出同一个 Bessel 函数。** 逐项积分 $\pi^{-1}\int_0^\pi e^{iz\cos u}\,du$ 写出系数，并从级数验证 $J_0'(z)=-J_1(z)$。

</div>

<div data-mb-exercise="ch39-ex02">

**2. 如果不选半阶呢？** 固定实常数 $a$，把角度取作 $z/(n+a)$。比较它与 $z/(n+1/2)$ 的结果，求出 $P_n(\cos(z/(n+a)))$ 的第一个 $1/n$ 修正，并说明选择 $a=1/2$ 的独特性。

</div>

<div data-mb-exercise="ch39-ex03">

**3. 导数也有同一精度。** 已知在每个闭圆盘上 $|F_n(z)-J_0(z)|\le C_R\ell_n^{-2}$。不直接微分积分中的误差项，用 Cauchy 公式求 $|z|\le R$ 时导数差的上界。

</div>

<div data-mb-exercise="ch39-ex04">

**4. 左边端点与节点间距。** 设 $x_{n,k}$ 为从右端数的固定第 $k$ 个零点。写出从左端数的第 $k$ 个零点的渐近式，并计算 $\ell_n^2(x_{n,k}-x_{n,k+1})$ 的极限。

</div>

<div data-mb-exercise="ch39-ex05">

**5. Gaussian 权重的端点尺度。** 已知在 $[-1,1]$ 上对 $dx$ 的 Gauss–Legendre 权为 $w_{n,k}=2/[(1-x_{n,k}^2)P_n'(x_{n,k})^2]$。用 $F_n'(z)$ 重写分母，并求固定 $k$ 的 $\ell_n^2 w_{n,k}$ 的极限。

</div>

[本章习题解答](SOLUTIONS.md#第三十九章)
