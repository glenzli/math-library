# 第四十五章　Cantor 测度不衰减的频率与 Rajchman 测度

无原子测度的平方 Fourier 平均趋零，但哪几个读数没有变小，平均并不告诉我们。可以用三进制的独立数字把这种差异做成一个完全可算的例子：测度不在任何一点留下质量，也全落在一个零长度集合上，却在每个三的幂次频率上给出同样的非零读数。比较这个例子和普通密度，能引出更强的逐频衰减条件，并说明这个条件在加权、限制和卷积时如何保留。

## 45.1 用独立数字定义测度

取独立随机变量 $B_k$ 等概率取零和一，令

$$
X=\sum_{k\ge1}\frac{2 B_k}{3^k},\qquad
\mu=\operatorname{Law}(2\pi X\bmod 2\pi).
$$

$X$ 的第 $k$ 个三进制数字为零或二。前 $K$ 位的任一选定组合把 $X$ 限制在一段长 $3^{-K}$ 的区间中。这些区间的并长为 $(2/3)^K$，故全体可能值落在 Lebesgue 零测集上。如果两组数字在第 $k$ 位第一次不同，这一位相差 $2\cdot3^{-k}$，其后数字最多抵消 $3^{-k}$。因此对每个 $x$，它至多来自一组数字列；该事件包含在每个对应的前 $K$ 位事件中，而后者概率为 $2^{-K}$。这证明 $X$ 的分布没有原子。圆周识别只把零和一并在一起，也不会制造正质量。

## 45.2 乘积公式指出了例外频率

利用部分和独立性，再对 $K\to\infty$ 使用支配收敛，

$$
\widehat\mu(n)=\prod_{k\ge1}\frac{1+e^{-4\pi i n/3^k}}2
             =e^{-\pi i n}\prod_{k\ge1}\cos(2\pi n/3^k).
$$

注意乘积里只把相位取出去，仍须判断余弦乘积是否为零。对 $n=1$，第一项余弦为 $-1/2$，$k\ge2$ 的项全为正，且 $\sum_{k\ge2}[1-\cos(2\pi/3^k)]<\infty$。因 $\log(1-u)$ 在 $u$ 接近零时由常数乘 $|u|$ 控制，尾乘积收敛到正数，故 $\widehat\mu(1)>0$。

更直接的自相似关系是 $3X=2 B_1+X'$，其中 $X'$ 与 $X$ 同分布。由于 $e^{-2\pi i n\,2B_1}=1$ 对整数 $n$ 成立，

$$
\widehat\mu(3n)=\widehat\mu(n).
$$

所以 $\widehat\mu(3^j)=\widehat\mu(1)\ne0$。这些读数没有消失，但平方平均仍趋零，因为 $\mu$ 没有原子。这同 [Wiener 原子判据](44_wiener_square_averages_and_atomic_mass.md) 完全相容：判据只要求超过某阈值的频率密度为零，例如三的幂在 $[-N,N]$ 中只有对数级个数。

## 45.3 逐频衰减在换权之后是否保留

对圆周有限复测度，若 $\widehat\lambda(n)\to0$（$|n|\to\infty$），称 $\lambda$ 是 Rajchman 测度。有 $L^1$ 密度的测度都是这一类：三角多项式的系数只有有限支撑，任意 $L^1$ 密度可用它们作 $L^1$ 逼近，而每个 Fourier 系数的误差都不超过该 $L^1$ 距离。Wiener 判据给出每份 Rajchman 测度都没有原子，刚才的 Cantor 测度则说明逆命题不成立。

设 $\lambda$ 是 Rajchman 测度、$h\in L^1(|\lambda|)$。先取 $h(t)=e^{ikt}$，此时 $\widehat{h\lambda}(n)=\widehat\lambda(n-k)$ 显然仍趋零。于是三角多项式权有同样性质。一般的 $h$ 可在 $L^1(|\lambda|)$ 中用三角多项式逼近：有限 Borel 测度的正则性先允许连续函数逼近简单函数，再用 [Fejér 一致逼近](05_fejer_sums_and_uniform_convergence.md) 换成三角多项式。若 $P$ 是这样的多项式，则对所有 $n$，

$$
|\widehat{h\lambda}(n)-\widehat{P\lambda}(n)|
\le\int |h-P|\,d|\lambda|.
$$

先令 $|n|\to\infty$，再让逼近误差趋零，得到 $h\lambda$ 是 Rajchman。特别地，限制到任意可测集后仍成立，不必假设该集合的边界平滑。更一般地，若 $\nu\ll|\lambda|$，从极分解 $d\lambda=u\,d|\lambda|$ 得到 $\nu=h\lambda$，其中 $h=\overline u\,d\nu/d|\lambda|$，所以 $\nu$ 也是 Rajchman。另一个保留性质来自 $\widehat{\lambda*\nu}(n)=\widehat\lambda(n)\widehat\nu(n)$：一个因子趋零，另一个因子有界，卷积便逐频衰减。

## 45.4 习题

<div data-mb-exercise="ch45-ex01">

**1. 乘三不改变整数频率读数。** 不用余弦乘积，只用首位数字和尾部同分布性证明 $\widehat\mu(3n)=\widehat\mu(n)$。说明哪一步需要 $n$ 为整数。

</div>

<div data-mb-exercise="ch45-ex02">

**2. 为什么没有乘成零。** 分别求 $\widehat\mu(1)$ 与 $\widehat\mu(2)$ 的符号。说明每一个余弦因子非零仍不足以直接完成证明，补上尾乘积的论证。

</div>

<div data-mb-exercise="ch45-ex03">

**3. 零长度不等于原子。** 给出一个长度趋零但具有全部 Cantor 测度的有限区间并；再独立用数字前缀说明单个点测度为零。用平方平均判据总结这一例在平均和点态上的差别。

</div>

<div data-mb-exercise="ch45-ex04">

**4. 限制与总变差极限。** 证明 Rajchman 测度限制到任意可测集后仍是 Rajchman；若 $\nu_j$ 都是 Rajchman 且 $|\nu_j-\nu|(\mathbb T)\to0$，证明 $\nu$ 也是。

</div>

<div data-mb-exercise="ch45-ex05">

**5. 一串例外被抵消以后。** 令 $\rho$ 为 $\mu$ 与其平移 $\pi$ 所得测度的等权混合。说明 $\widehat\rho(3^j)=0$，但 $\rho$ 仍不是 Rajchman。找出一串未被抵消的频率。

</div>

[本章习题解答](SOLUTIONS.md#第四十五章)
