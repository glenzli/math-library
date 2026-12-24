# 第六十二章　布尔立方体 Fourier 变换、噪声算子与超收缩性

有限 Fourier 分析的另一类重要实例是离散立方体 $\{-1,1\}^n$。在每个坐标独立随机翻转时，频率越高的字符受到的衰减越强。这里不再只是计算变换的能量，而是考察噪声算子如何把二阶矩控制提升为四阶矩控制。我们将证明一个精确常数的 Bonami 型超收缩定理，并由此得到低次数函数的四阶矩界。

## 62.1 字符、次数与噪声

在 $\Omega_n=\{-1,1\}^n$ 上取均匀概率测度。记 $\mathbb E f=2^{-n}\sum_x f(x)$，$\|f\|_p=(\mathbb E|f|^p)^{1/p}$。本章先讨论实值函数。对 $S\subseteq\{1,\ldots,n\}$ 定义字符

$$
\chi_S(x)=\prod_{i\in S}x_i,\quad \chi_\varnothing=1.
$$

因为 $\chi_S\chi_T=\chi_{S\triangle T}$，独立性及各坐标均值零表明 $\mathbb E[\chi_S\chi_T]=\mathbf1_{S=T}$。共有 $2^n$ 个字符，等于函数空间维数，因此它们构成正交归一基。写

$$
f(x)=\sum_S\widehat f(S)\chi_S(x),\quad
\widehat f(S)=\mathbb E[f\chi_S],\quad
\|f\|_2^2=\sum_S|\widehat f(S)|^2.
$$

次数为不超过 $k$ 意味着所有 $|S|>k$ 的系数均为零。

对 $\rho\in[0,1]$，定义噪声算子

$$
T_\rho f(x)=\mathbb E[f(x_1\eta_1,\ldots,x_n\eta_n)],
$$

其中 $\eta_i$ 独立，$\mathbb P(\eta_i=1)=(1+\rho)/2$、$\mathbb P(\eta_i=-1)=(1-\rho)/2$。于是 $\mathbb E\eta_i=\rho$，从而 $T_\rho\chi_S=\rho^{|S|}\chi_S$。故在 Fourier 基下 $T_\rho$ 为实对角算子，关于 $L^2$ 内积自伴，且 $T_\rho T_\sigma=T_{\rho\sigma}$。$\rho=0$ 时只保留均值，$\rho=1$ 时为恒等算子。噪声越强（$\rho$ 越小），高次数项衰减越显著。

## 62.2 从一坐标到任意维数的二到四超收缩

**定理（Bonami 型不等式）。** 对任意实值 $f:\Omega_n\to\mathbb R$ 与 $0\le\rho\le1/\sqrt3$，都有

$$
\|T_\rho f\|_4\le\|f\|_2.
$$

先看一坐标。写 $f(x)=a+bx$，则 $T_\rho f=a+\rho bx$，于是

$$
\|T_\rho f\|_4^4=a^4+6\rho^2a^2b^2+\rho^4b^4
\le (a^2+b^2)^2=\|f\|_2^4.
$$

不等式来自 $6\rho^2\le2$ 及 $\rho^4\le1$。

对高维，按最后一坐标唯一分解 $f(x',x_n)=a(x')+x_nb(x')$，其中 $a,b$ 均定义在 $\Omega_{n-1}$，并有 $\|f\|_2^2=\|a\|_2^2+\|b\|_2^2$。记 $g=T_\rho a$、$h=T_\rho b$（两者的噪声作用在前 $n-1$ 个坐标），则 $T_\rho f=g+\rho x_nh$。先对 $x_n$ 取期望，得到

$$
\|T_\rho f\|_4^4=\mathbb E_{x'}(g^4+6\rho^2g^2h^2+\rho^4h^4).
$$

由归纳假设，$\mathbb E g^4\le\|a\|_2^4$、$\mathbb E h^4\le\|b\|_2^4$；Cauchy–Schwarz 又给出 $\mathbb E g^2h^2\le\|a\|_2^2\|b\|_2^2$。代入并比较系数，就得到

$$
\|T_\rho f\|_4^4\le
\|a\|_2^4+2\|a\|_2^2\|b\|_2^2+\|b\|_2^4=\|f\|_2^4.
$$

归纳完成。这里的关键是常数不因坐标数而增加，且整个二到四估计只用一个一维多项式不等式及乘积结构。

门槛 $1/\sqrt3$ 是精确的。若 $\rho>1/\sqrt3$，取一坐标的 $f=1+\varepsilon x_1$，则

$$
\|T_\rho f\|_4^4-\|f\|_2^4
=(6\rho^2-2)\varepsilon^2+(\rho^4-1)\varepsilon^4.
$$

二次项系数严格为正，故足够小的非零 $\varepsilon$ 使差为正。即使只有一个坐标，超过此门槛也不能对所有 $f$ 成立。

## 62.3 低次数函数的矩控制

若实值 $f$ 的次数不超过 $k$，取 $\rho=1/\sqrt3$ 并令

$$
g=\sum_{|S|\le k}\rho^{-|S|}\widehat f(S)\chi_S.
$$

则 $T_\rho g=f$。由 Parseval 及定义，

$$
\|g\|_2^2=\sum_{|S|\le k}3^{|S|}|\widehat f(S)|^2
\le3^k\|f\|_2^2.
$$

应用超收缩得 $\|f\|_4\le3^{k/2}\|f\|_2$，特别地 $\mathbb E f^4\le9^k(\mathbb E f^2)^2$。对于非零 $f$，这个矩比较还给出如下非消失估计。令 $Y=f^2$ 与 $0<\theta<1$，则

$$
\mathbb E Y\le\theta\mathbb E Y+
\sqrt{\mathbb E Y^2}\sqrt{\mathbb P(Y>\theta\mathbb E Y)}.
$$

这是把期望拆成 $Y\le\theta\mathbb EY$ 和其补集并对后者用 Cauchy–Schwarz。因此

$$
\mathbb P\bigl(|f|>\sqrt\theta\|f\|_2\bigr)
\ge(1-\theta)^2\,9^{-k}.
$$

它说明次数受限的函数，其 $L^2$ 能量不能仅集中于任意少的点上，尽管维数可能非常高。

## 62.4 对偶估计与低频能量

由噪声算子的自伴性及 Hölder 不等式，当 $\rho\le1/\sqrt3$ 时，

$$
\|T_\rho f\|_2=
\sup_{\|h\|_2\le1}|\mathbb E[fT_\rho h]|
\le\|f\|_{4/3}.
$$

因此对实值的集合指标函数 $f=\mathbf1_A$，记 $\alpha=\mathbb P(A)$，可得

$$
\sum_S3^{-|S|}|\widehat{\mathbf1_A}(S)|^2
=\|T_{1/\sqrt3}\mathbf1_A\|_2^2
\le\alpha^{3/2}.
$$

尤其对任意整数 $k\ge0$，低次数项满足

$$
\sum_{|S|\le k}|\widehat{\mathbf1_A}(S)|^2\le3^k\alpha^{3/2}.
$$

这在 $\alpha$ 很小时比全能量 $\alpha$ 的界更有内容，体现低次数结构与集合大小之间的关系。它没有要求集合形状是子立方体，也没有假设集合具有某种几何连通性。

## 62.5 习题

<div data-mb-exercise="ch62-ex01">

在二坐标立方体上展开 $f(x_1,x_2)=2+x_1-3x_2+4x_1x_2$，计算 $T_{1/2}f$ 及二者的 $L^2$ 范数平方。

</div>

<div data-mb-exercise="ch62-ex02">

证明任意维数上的二到四超收缩不等式。另证明只要要求对所有维数和实值函数成立，$\rho\le1/\sqrt3$ 就是必要条件。

</div>

<div data-mb-exercise="ch62-ex03">

设 $f=\sum_{i=1}^n a_ix_i$，精确计算 $\mathbb E f^4$ 并证明 $\|f\|_4\le3^{1/4}\|f\|_2$。说明常数在维数不受限制时不可缩小。

</div>

<div data-mb-exercise="ch62-ex04">

对任意非零、次数不超过 $k$ 的实值函数 $f$，证明 $\mathbb P(|f|>\|f\|_2/\sqrt2)\ge 1/(4\cdot9^k)$。

</div>

<div data-mb-exercise="ch62-ex05">

令 $A$ 为前 $r$ 个坐标全等于一的子立方体（$0\le r\le n$），求其指标函数的 Fourier 系数及 $\|T_\rho\mathbf1_A\|_2^2$，并核对 $\rho=1/\sqrt3$ 时的对偶界。

</div>

[本章习题解答](SOLUTIONS.md#第六十二章)
