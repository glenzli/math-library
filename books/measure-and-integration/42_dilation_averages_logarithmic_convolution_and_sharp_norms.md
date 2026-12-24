# 第四十二章　换到对数坐标：尺度平均的精确范数

上一章用 $f(tx)$ 写出 Hardy 平均，发现最坏输入在对数坐标里几乎是长段常数。把尺度 $t$ 从均匀分布换成任意正权之后，同一思路仍能给出精确范数。关键是将乘法缩放变成加法平移；这样既能解释前后两种 Hardy 平均的不同阈值，也能看出带符号的组合为什么未必取到三角不等式的上界。

## 42.1 对数坐标把幂权变成通常的长度

固定 $1\le p<\infty$、$\beta\in\mathbb R$，令 $\gamma=(\beta+1)/p$。给定 $(0,\infty)$ 上在紧集有限的正 Borel 测度 $\nu$，对非负 Borel 函数定义
$$
 A_\nu f(x)=\int_{(0,\infty)}f(tx)\,d\nu(t).
 \tag{42.1}
$$
允许积分在个别位置为无穷。令
$$
 (Uf)(s)=e^{\gamma s} f(e^s),\qquad
 \mu(B)=\int_{\{t:\log t\in B\}} t^{-\gamma}\,d\nu(t)
$$
（$B\subset\mathbb R$ 为 Borel 集）。由于 $x=e^s$ 时 $x^\beta\,dx=e^{(\beta+1)s}ds$，$U$ 是从加权 $L^p$ 到无权 $L^p(\mathbb R)$ 的等距同构，其逆是 $(U^{-1}g)(x)=x^{-\gamma}g(\log x)$。把式（42.1）代入 $U$，得到
$$
 (UA_\nu f)(s)=\int_{\mathbb R}(Uf)(s+u)\,d\mu(u).
 \tag{42.2}
$$
在正测度情形，非负函数的式（42.2）即使积分为无穷也成立。若修改了 $f$ 的一个零集上的值，仍在几乎处处得到同一输出：在对数坐标中，对每个固定的 $u$，零集的平移仍是零集，随后对 $s,u$ 使用 Tonelli 定理交换积分即可。以下也可直接以 Borel 代表计算。

## 42.2 正的尺度权：范数等于对数核的总质量

**定理 42.1（正尺度平均的范数）。** 算子 $A_\nu$ 在 $L^p((0,\infty),x^\beta dx)$ 上有界，当且仅当
$$
 M_\gamma=\int_{(0,\infty)}t^{-\gamma}\,d\nu(t)<\infty .
$$
有界时，其精确范数为 $M_\gamma$。

**证明。** 在式（42.2）中，平移是无权 $L^p$ 的等距映射。由 Minkowski 不等式，若 $\mu(\mathbb R)=M_\gamma<\infty$，则对非负输入输出范数至多为 $M_\gamma$ 倍输入范数；对实或复输入先用绝对值控制。这样也保证积分对一般 $L^p$ 函数几乎处处绝对可积。

求下界时，在对数坐标中取 $g_L=\mathbf1_{[-L,L]}$。固定 $R>0$，若 $L>R$ 且 $|s|\le L-R$，则对每个 $u\in[-R,R]$，$g_L(s+u)=1$。因 $\mu$ 非负，舍去其他 $u$ 只会减小输出，于是
$$
 \frac{\left\|\int g_L(\,\cdot+u)\,d\mu(u)\right\|_p}{\|g_L\|_p}
 \ge \mu([-R,R])\left(1-\frac{R}{L}\right)^{1/p}.
$$
先令 $L\to\infty$，再令 $R\to\infty$，得下界 $M_\gamma$。若该值无穷，则上述非负测试已排除有界性。把这些测试函数用 $U^{-1}$ 换回原变量，得到的是 $x^{-\gamma}$ 乘以一个越来越长的对数截断，这与[上一章](41_weighted_hardy_averages_sharp_norms_and_endpoints.md)的最优常数构造一致。

例如 Hardy 平均 $H$ 取 $d\nu=\mathbf1_{(0,1)}dt$，所以有界要求 $\gamma<1$。反过来的平均
$$
 Kf(x)=\int_x^\infty f(y)\,\frac{dy}{y}
      =\int_1^\infty f(tx)\,\frac{dt}{t}
$$
取 $d\nu=\mathbf1_{[1,\infty)}dt/t$，因而有界恰当 $\gamma>0$，范数为 $1/\gamma=p/(\beta+1)$。两个算子一个向小尺度累积、一个向大尺度累积，积分端点不同，所以要求的幂权阈值也不同。在无权的 $1<p<\infty$ 情形，$K$ 还是与 $H$ 对偶的算子：Tonelli 交换积分后，对非负测试函数有 $\int Hf(x)g(x)dx=\int f(y)Kg(y)dy$；两侧有界以后推广到绝对可积配对。

## 42.3 带符号时，正质量下界换成 Fourier 乘子

若 $\nu$ 带符号，设加权的对数核 $\mu$ 是有限复或实符号测度。对 $p=2$，使用 Plancherel 定理，可以算出精确范数：
$$
 \|A_\nu\|_{2,\beta}=
 \sup_{\xi\in\mathbb R}
 \left|\int_{\mathbb R}e^{i\xi u}\,d\mu(u)\right|.
 \tag{42.3}
$$
这里 $\mu$ 和 $\gamma=(\beta+1)/2$ 的定义与上文相同。为证明式（42.3），在对数坐标中先取 $g\in L^1\cap L^2$，因为 $\mu$ 有限，可以交换 Fourier 积分和核积分；当 Fourier 变换按 $e^{-i\xi s}$ 取号时，$g(s+u)$ 的变换是 $e^{i\xi u}\widehat g(\xi)$。因此式（42.2）在频域就是乘以连续有界的函数 $m(\xi)=\int e^{i\xi u}\,d\mu(u)$。Plancherel 给出上界，再由稠密性推广到 $L^2$。对任意低于 $\sup|m|$ 的正数，连续性保证某个正长度、有界的频率区间上 $|m|$ 都超过该数；取 $\widehat g$ 为该区间的指标函数即可给出下界。若 $m$ 恒为零，上界本已给精确值零。

例如在 $L^2(dx/x)$ 上，$\gamma=0$。对
$$
 Af(x)=f(x)+f(ex)-f(e^2x),
$$
核是 $\delta_0+\delta_1-\delta_2$，总变差为 $3$；但乘子为 $1+e^{i\xi}-e^{2i\xi}=e^{i\xi}(1-2i\sin\xi)$，最大模为 $\sqrt5<3$。在这个例子中，取长平台不会把每个带符号项都变成正贡献，正核的精确总质量公式不能照搬。

## 习题

<div data-mb-exercise="ch42-ex01">

**42.1** 在无权 $L^2(0,\infty)$ 上，求 $Af(x)=f(x)+3f(2x)+2f(x/2)$ 的精确算子范数。指出为何这里的三角不等式上界确实是锐的。

</div>

<div data-mb-exercise="ch42-ex02">

**42.2** 对实数 $\delta$，令
$$
 Af(x)=\int_1^\infty t^{-\delta} f(tx)\,\frac{dt}{t}.
$$
求它在 $L^p(x^\beta dx)$ 上的有界条件和有界时的精确范数，包括等号边界。

</div>

<div data-mb-exercise="ch42-ex03">

**42.3** 固定 $0<\eta<1$，令 $Af=\int_\eta^1 f(t\,\cdot)\,dt/t$。分别求 $\beta=-1$ 与 $\beta\ne-1$ 时的精确范数，并检查第二个常数在 $\beta\to-1$ 时是否接到第一个。

</div>

<div data-mb-exercise="ch42-ex04">

**42.4** 在 $L^2(dx/x)$ 上求 $Af(x)=f(x)-f(ex)$ 的精确范数。是否所有符号核都会使范数严格小于总变差？

</div>

<div data-mb-exercise="ch42-ex05">

**42.5** 在 $L^p(dx/x)$（$1\le p<\infty$）上取
$$
 A_\eta f=\frac1{\log(1/\eta)}\int_\eta^1 f(t\,\cdot)\,\frac{dt}{t}.
$$
证明 $\eta\uparrow1$ 时 $A_\eta f\to f$ 对每个固定的 $f$ 成立。在 $p=2$ 时，证明这不是算子范数收敛。

</div>

[本章习题解答](SOLUTIONS.md#第四十二章)
