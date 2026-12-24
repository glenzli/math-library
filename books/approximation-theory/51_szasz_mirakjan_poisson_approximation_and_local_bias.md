# 第五十一章　Szász–Mirakjan 算子与 Poisson 局部逼近

Bernstein 多项式把二项分布的非负概率当作插值权重，不过它们的采样点只能留在有界区间上。如果把分布改成 Poisson，就能在整条正半轴以同样的预期点作平均。现在采样波动会随评价位置增大：一个固定点附近的局部收敛，不能被直接当作所有非负实数上的一致收敛。首先应弄清概率核的中心与方差，再决定评价误差的范围。

## 51.1 非负权重把一次函数原样保留

对正整数 $n$、$x\ge0$ 定义

$$
(S_nf)(x)=\sum_{k=0}^\infty e^{-nx}\frac{(nx)^k}{k!}f(k/n).
$$

在 $x=0$，按概率约定只有 $k=0$ 的权为一。若 $f$ 连续且至多多项式增长，则固定 $x$ 的和绝对收敛。令 $K$ 服从均值 $nx$ 的 Poisson 分布，记 $Y=K/n$，那么 $(S_nf)(x)=\mathbb E f(Y)$。尤其 $S_n1=1$、$\mathbb E Y=x$，所以 $S_n$ 为正线性并再现一次函数。

用生成函数 $\mathbb E z^K=e^{nx(z-1)}$，在 $z=1$ 求导可得下降阶乘矩 $\mathbb E K(K-1)\cdots(K-r+1)=(nx)^r$。将普通幂展开成下降阶乘，再平移到均值，得到

$$
\mathbb E(Y-x)^2=x/n,\qquad
\mathbb E(Y-x)^4=3x^2/n^2+x/n^3.
$$

两个矩的尺度不同，分别控制典型距离与较远点上的二次误差。

## 51.2 固定有界区间的一致收敛

设 $f$ 在 $[0,\infty)$ 连续有界。对评价点 $0\le x\le R$、$0<\delta\le1$，按 $|Y-x|<\delta$ 与其补集拆分。近处用 $[0,R+1]$ 上的连续模 $\omega_{f,R+1}$ 控制，远处用方差估计 $\Pr(|Y-x|\ge\delta)\le x/(n\delta^2)$。因此

$$
\sup_{0\le x\le R}|S_nf(x)-f(x)|
\le\omega_{f,R+1}(\delta)
+\frac{2\|f\|_\infty R}{n\delta^2}.
$$

先选小的 $\delta$ 再让 $n\to\infty$，即有任意紧区间上的一致收敛。若 $f$ 是全半轴上 Lipschitz、常数 $L$，则无须拆远近，直接

$$
|S_nf(x)-f(x)|\le L\mathbb E|Y-x|\le L\sqrt{x/n}.
$$

从而即使这个 $f$ 不全局有界，局部误差也依然可控；这里只用到一次增长与 Poisson 矩存在。

## 51.3 光滑函数的首阶偏差

设 $f\in C^2[0,\infty)$，且 $f''$ 有界并一致连续。它至多二次增长。用 Taylor 公式，把 $f(Y)$ 展开到评价点 $x$：

$$
f(Y)=f(x)+f'(x)(Y-x)+\frac12f''(x)(Y-x)^2+\rho(x,Y)(Y-x)^2.
$$

余项系数在 $|Y-x|\le\delta$ 时满足 $|\rho|\le\omega_{f''}(\delta)/2$，全局满足 $|\rho|\le\|f''\|_\infty$。取期望后，一阶项因均值抵消，二阶项给 $xf''(x)/(2n)$。余项乘 $n$ 后可估为

$$
n\mathbb E|\rho|(Y-x)^2
\le \tfrac12 x\,\omega_{f''}(\delta)
+\frac{\|f''\|_\infty}{\delta^2}\left(\frac{3x^2}{n}+\frac{x}{n^2}\right).
$$

后一项用了四次矩来控制远处的二次尾量。对 $0\le x\le R$，先令 $n\to\infty$ 再令 $\delta\downarrow0$，得到

$$
n(S_nf(x)-f(x))\longrightarrow \tfrac12 x f''(x)
$$

在每个固定紧区间上一致成立。这是此核的 Voronovskaya 首阶偏差。评价点零处方差本来就是零，所以首阶偏差也为零，不能从零处的取等反推出 $f''(0)=0$。

## 51.4 一个有界连续函数仍可能不全局一致

取 $f(x)=\cos x$。生成函数在 $z=e^{i/n}$ 代入给

$$
(S_n f)(x)=\operatorname{Re}\exp(nx(e^{i/n}-1)).
$$

选择 $x_n=2\pi n$，则 $f(x_n)=1$。在指数里，实部 $2\pi n^2(\cos(1/n)-1)\to-\pi$，虚部 $2\pi n^2\sin(1/n)=2\pi n+O(n^{-1})$。因此 $(S_nf)(x_n)\to e^{-\pi}$，误差不趋零。$f$ 甚至全局一致连续、有界；失败来自采样方差 $x_n/n$ 不再消失。要在无穷远也要求同一条收敛结论，需要给函数或误差不同的权重；下一章会说明怎样做。

## 51.5 习题

<div data-mb-exercise="ch51-ex01">

利用 Poisson 下降阶乘矩，分别求 $S_n(t^2)(x)$ 和 $S_n(t^3)(x)$ 的精确值。比较它们的首阶偏差与 51.3 公式。

</div>

<div data-mb-exercise="ch51-ex02">

对 Poisson 参数 $\mu$，直接用下降阶乘矩求 $\mathbb E(K-\mu)^4$，然后核对本章的四次距离矩。

</div>

<div data-mb-exercise="ch51-ex03">

设 $f$ 在正半轴满足 $|f(t)-f(x)|\le L|t-x|^\beta$，$0<\beta\le1$。用方差给出 $|S_nf(x)-f(x)|$ 的估计，并指出评价点在无穷远时为何不能直接得到统一误差。

</div>

<div data-mb-exercise="ch51-ex04">

将 51.4 的评价点改为 $x_n=2\pi c n$，其中 $c$ 为正整数。证明对应的误差趋于 $1-e^{-\pi c}$，并求对全半轴一致范数误差的下极限界。

</div>

<div data-mb-exercise="ch51-ex05">

在 51.3 的假设下，若对每个有限 $R>0$ 都有 $\sup_{0\le x\le R}|S_nf(x)-f(x)|=o(1/n)$，证明 $f$ 必为仿射函数。反过来是否成立？

</div>

[本章习题解答](SOLUTIONS.md#第五十一章)
