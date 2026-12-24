# 第四十四章　Wiener 的平方平均：从频率中精确读出原子

有限测度的 Fourier 系数不一定逐点趋零：最简单的例子是一个点质量，其系数始终有相同的模。但仅仅看到部分系数不衰减，还不能断定测度含有原子。要稳定地区分质量是否集中在单点上，可以把频率读数先平方，再取长区间平均。本章证明，平均保留下来的正好是各原子质量绝对值的平方和。引入三角权重甚至不必改变结论，原因是两个权重所对应的空间核都在非零位移处消失。

## 44.1 对角线留下了什么

令 $\mu$ 为圆周 $\mathbb T=\mathbb R/(2\pi\mathbb Z)$ 上的有限复 Borel 测度，约定

$$
\widehat\mu(n)=\int_{\mathbb T}e^{-int}\,d\mu(t).
$$

任取另一份有限复测度 $\nu$，使用 $\overline\nu$ 表示测度的复共轭。有限求和与 Fubini 定理给出

$$
\frac1{2N+1}\sum_{|n|\le N}\widehat\mu(n)\overline{\widehat\nu(n)}
=\iint \frac{\sum_{|n|\le N}e^{-in(t-s)}}{2N+1}\,d\mu(t)\,d\overline\nu(s).
$$

核是单位复数的平均，模至多一。若 $t=s$（按圆周识别），核为一；若 $t\ne s$，几何级数的分子有界，分母随 $N$ 增加，核趋零。相对于有限测度 $|\mu|\otimes|\nu|$ 可用支配收敛，所以极限只来自对角线。

对每个固定的 $s$，用 $\mu$ 积分对角线指示函数就得到 $\mu(\{s\})$。有限复测度的非零点质量至多可数，因为绝对值之和不超过总变差。于是对角线读数等于

$$
\sum_{t\in\mathbb T}\mu(\{t\})\overline{\nu(\{t\})}.
$$

这也解释了为何两份测度的原子若不在同一个位置，长频率平均会把交叉项消掉。取 $\nu=\mu$，就得到通常的 Wiener 原子判据：

$$
\lim_{N\to\infty}\frac1{2N+1}\sum_{|n|\le N}|\widehat\mu(n)|^2
=\sum_{t\in\mathbb T}|\mu(\{t\})|^2.
$$

没有原子恰好等价于这个平方平均趋零。这个断言比“所有大频率系数都很小”弱；系数很大的频率可以一直出现，只要它们在格点中的比例趋零。

## 44.2 换一种平均，或换到实线

[Fejér 核](02_dirichlet_and_fejer_kernels.md) 再除以它在零点的高度，变成

$$
L_N(t)=\frac1{N^2}\left|\sum_{k=0}^{N-1}e^{-ikt}\right|^2
=\frac1N\sum_{|n|<N}(1-|n|/N)e^{-int}.
$$

这个核在零点为一、处处介于零和一之间，在每个其他点趋零。用同一个对角线证明可得三角权重的版本：将平方系数改作 $\frac1N\sum_{|n|<N}(1-|n|/N)|\widehat\mu(n)|^2$，极限仍是同一个平方和。这里使用的归一化不同于把 Fejér 核的积分归一为一；我们需要的是在零位移高度恰为一。

对实线有限复测度，令 $\widehat\mu(\xi)=\int e^{-i\xi x}\,d\mu(x)$。用频率区间 $[-R,R]$ 的平均，核改为

$$
\frac1{2R}\int_{-R}^R e^{-i\xi(x-y)}\,d\xi=
\begin{cases}
1,&x=y,\\
\sin(R(x-y))/(R(x-y)),&x\ne y.
\end{cases}
$$

它仍有同样的模界和点态极限。因此 $\frac1{2R}\int_{-R}^R|\widehat\mu(\xi)|^2\,d\xi$ 的极限是 $\sum_x|\mu(\{x\})|^2$。从圆周到实线，起作用的仍是同一个性质：归一化的振荡平均识别对角线。

## 44.3 从平方平均判断例外频率

若 $\mu$ 无原子，记 $E_\epsilon=\{n\in\mathbb Z:|\widehat\mu(n)|\ge\epsilon\}$，其中 $\epsilon>0$。由平均内各项非负，

$$
\frac{\#(E_\epsilon\cap[-N,N])}{2N+1}
\le \frac1{\epsilon^2(2N+1)}\sum_{|n|\le N}|\widehat\mu(n)|^2\longrightarrow0.
$$

反过来，若每个这样的集合都具有零对称密度，则将和分成 $E_\epsilon$ 与其补集；前一部分用 $|\widehat\mu|\le|\mu|(\mathbb T)$ 控制，后一部分平方至多为 $\epsilon^2$，得到平方平均趋零。下一章会看到，零密度并不排除很显眼的一串例外频率。

## 44.4 习题

<div data-mb-exercise="ch44-ex01">

**1. 奇偶频率怎样把原子分开。** 设 $\mu=a\delta_0+b\delta_\pi$，$a,b$ 可为复数。求 Fourier 系数以及平方平均；再比较把两份质量都移到零点的情形。

</div>

<div data-mb-exercise="ch44-ex02">

**2. 固定的密度加上一个尖峰。** 在圆周上令 $d\mu=(1+\cos t)\,dt/(2\pi)+c\,d\delta_u$。写出全部 Fourier 系数，并求平方平均极限。

</div>

<div data-mb-exercise="ch44-ex03">

**3. 实线上的有限频率修正。** 对 $\mu=a\delta_x+b\delta_y$（$x\ne y$），直接求实线平方平均在有限 $R>0$ 时的值，说明交叉项随哪一个距离变化。

</div>

<div data-mb-exercise="ch44-ex04">

**4. 一个阈值够不够。** 若 $\frac1{2N+1}\#\{n:|n|\le N,\ |\widehat\mu(n)|\ge1\}\to0$，是否就能断定 $\mu$ 没有原子？再说明为什么要求每个正阈值都成立就够了。

</div>

<div data-mb-exercise="ch44-ex05">

**5. 读取一个指定原子的质量。** 固定 $u\in\mathbb T$，不把系数平方，求 $\frac1{2N+1}\sum_{|n|\le N}e^{inu}\widehat\mu(n)$ 的极限。为何这个式子保留了质量的复相位？

</div>

[本章习题解答](SOLUTIONS.md#第四十四章)
