# 第三十七章　随机和的项变成向量，几种平均还会互相接近吗

把实数换成一组函数或者向量，再随机改它们的符号，就无法直接把和的高次幂逐项展开。最先遇到的难处甚至不是这些向量之间如何夹角，而是一般 Banach 范数里根本没有夹角可以用。我们仍能控制不同阶的平均：先在一个只有正负两点的空间里做一次简单计算，再用乘积测度将估计复制到任意多位符号。复制时不需要了解向量的坐标，只要用到平均不增大范数。

## 37.1 给符号加一点随机扰动

在均匀概率空间 $\Xi_N=\{-1,1\}^N$ 中，固定 $0\le\rho\le1$。给定 $x$，独立选 $y_i=x_i$ 的概率为 $(1+\rho)/2$、$y_i=-x_i$ 的概率为 $(1-\rho)/2$。记 $T_\rho f(x)$ 为这样得到的 $f(y)$ 的平均。对于 $N=1$，$f(x)=a+bx$ 的像是 $a+\rho bx$。在一般的立方体上，令 $w_J(x)=\prod_{j\in J}x_j$，独立性给
$$
 T_\rho w_J=\rho^{|J|}w_J.
 \tag{37.1}
$$
这里的 $T_\rho$ 不是选取部分坐标的投影，而是一个真正的带非负权的平均；下一步会同时利用它的阶数缩放和这种平均性质。

**引理 37.1（二点超收缩）。** 对实标量函数 $f$，整数 $m\ge1$，当 $0\le\rho\le(2m-1)^{-1/2}$ 时，
$$
 \|T_\rho f\|_{L^{2m}(\Xi_1)}\le\|f\|_{L^2(\Xi_1)}.
 \tag{37.2}
$$
若要对二点空间上的所有 $f$ 都成立，这个 $\rho$ 的上限不能增大。

**证明。** 对 $f=a+bx$，左边的 $2m$ 次方展开为 $\sum_{j=0}^m\binom{2m}{2j}\rho^{2j}a^{2m-2j}b^{2j}$。而
$$
 \frac{\binom{2m}{2j}}{\binom mj}
   =\prod_{k=0}^{j-1}\frac{2m-2k-1}{2j-2k-1}
   \le(2m-1)^j.
$$
所以左侧逐项不超过 $(a^2+b^2)^m$，就是右侧的 $2m$ 次方。若取 $f=1+bx$ 并令 $b\to0$，两侧 $2m$ 次方的二次项系数分别是 $m(2m-1)\rho^2$ 与 $m$。当 $\rho$ 超过给定上限时，足够小的非零 $b$ 会使命题失败。$\square$

## 37.2 估计能张量化，常数不随符号位数累积

**定理 37.2（有限立方体上的偶阶估计）。** 在任意 $\Xi_N$，若 $m\ge1$、$\rho\le(2m-1)^{-1/2}$，则对实标量函数
$$
 \|T_\rho f\|_{2m}\le\|f\|_2.
 \tag{37.3}
$$

**证明。** 写 $q=2m$。说明两个坐标块 $x,y$ 的估计怎样合在一起：各块的算子分别记为 $T_x,T_y$，总算子是 $T_xT_y$。先对每个固定 $y$ 使用 $T_x$ 的估计，再交换混合范数的次序：
$$
 \|T_xT_y f\|_{L^q_{x,y}}
 \le\|T_y f\|_{L^q_y(L^2_x)}
 \le\|T_y f\|_{L^2_x(L^q_y)}
 \le\|f\|_{L^2_{x,y}}.
$$
中间的不等式是把 $\|\mathbb E_x|H(x,\cdot)|^2\|_{L^{q/2}_y}$ 用三角不等式控制，再取平方根。最后对固定 $x$ 使用 $T_y$ 的估计。由二点情形起步、逐块归纳即得，过程中并没有多乘一份维数常数。$\square$

原思路见 [Bonami 关于 Fourier 系数的论文](https://www.numdam.org/articles/10.5802/aif.357/)。这里采用的是从 $2$ 到偶数阶的一个版本，不需要一般两指数的参数定理。

## 37.3 把估计放到 Banach 值随机和上

在实 Banach 空间 $X$ 中取任意有限个 $x_1,\ldots,x_N$，令 $S(\varepsilon)=\sum_j\varepsilon_jx_j$，记
$$
 \mathcal M_p(S)=\bigl(\mathbb E\|S(\varepsilon)\|_X^p\bigr)^{1/p}.
$$
由三角不等式，Banach 值平均满足 $\|T_\rho S(\varepsilon)\|_X\le T_\rho(\|S\|_X)(\varepsilon)$。又因为 $T_\rho S=\rho S$，所以 (37.3) 给
$$
 \mathcal M_{2m}(S)\le\sqrt{2m-1}\,\mathcal M_2(S).
 \tag{37.4}
$$
对一般 $p\ge2$ 用相邻的较大偶数阶即可。对 $1\le p<2$，令 $\theta=p/(4-p)$，由标量 Hölder 插值和 $m=2$ 的 (37.4) 有
$$
 \mathcal M_2\le\mathcal M_p^\theta\mathcal M_4^{1-\theta},
 \qquad
 \mathcal M_p\ge3^{-(2-p)/p}\mathcal M_2.
 \tag{37.5}
$$
另一方向 $\mathcal M_p\le\mathcal M_2$ 来自概率测度上的范数单调性。于是任意两个固定有限阶的矩在常数倍内相近，这一结论称作向量值 Kahane–Khintchine 不等式；这里不要求给出全部最优常数。与[第三十五章的标量结论](35_rademacher_sums_and_khintchine_geometry.md)不同的是，现在右边的 $\mathcal M_2$ 也是 Banach 范数下的随机矩，不可以直接换成 $\bigl(\sum_j\|x_j\|_X^2\bigr)^{1/2}$。能否换、需要哪个指数，是下一章的主题。

同样的正平均论证还可用于只含同一阶 $k$ 的 Walsh 向量和：由 (37.1)，此时缩放因子为 $\rho^k$，所以 $2m$ 矩至多为 $(2m-1)^{k/2}$ 倍的二阶矩。若一份 Banach 值和同时含不同阶，不能把整个和都简化成同一个缩放倍数。

## 习题

<div data-mb-exercise="ch37-ex01">

**37.1　两位立方体的三个尺度。** 在 $\Xi_2$ 上取 $f(x)=2+x_1-3x_2+5x_1x_2$。给出 $T_\rho f$，再计算其二阶矩，并解释为什么只有两个次数一的项被乘上相同的一次尺度。

</div>

<div data-mb-exercise="ch37-ex02">

**37.2　不用一般公式核对六阶。** 对 $m=3$，展开 $\mathbb E|a+\rho b\varepsilon|^6$，用 $\rho=1/\sqrt5$ 证明 (37.2) 并指出哪一个系数恰好与右边相等。

</div>

<div data-mb-exercise="ch37-ex03">

**37.3　从四阶拿到一阶。** 给任意 Banach 值一阶 Rademacher 和，用 $\mathcal M_4\le\sqrt3\,\mathcal M_2$ 与 Hölder 直接得到 $\mathcal M_1\ge\mathcal M_2/3$。为什么这个推理不需要空间内有内积？

</div>

<div data-mb-exercise="ch37-ex04">

**37.4　多种阶数的标量对照。** 若实标量 $f=\sum_{|J|\le k}c_Jw_J$，证明 $\|f\|_{2m}\le(2m-1)^{k/2}\|f\|_2$。提示：先用 $T_\rho$ 将另一个 Walsh 多项式映到 $f$，再用标量正交性估计前者。

</div>

<div data-mb-exercise="ch37-ex05">

**37.5　和的范数可以是常值。** 在 $\ell^\infty(\Xi_N)$ 中令 $x_j$ 的 $\eta$ 分量等于 $\eta_j$。证明对每个符号向量 $\varepsilon$，$\|\sum_j\varepsilon_jx_j\|_\infty=N$。于是所有有限阶矩都相等，但系数的欧氏范数 $\big(\sum_j\|x_j\|_\infty^2\big)^{1/2}$ 仅为 $\sqrt N$。

</div>

[本章习题解答](SOLUTIONS.md#第三十七章)
