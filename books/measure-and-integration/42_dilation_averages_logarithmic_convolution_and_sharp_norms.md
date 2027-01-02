# 第四十二章　尺度平均的对数共轭与算子范数

上一章利用 $f(tx)$ 的尺度平均表示 Hardy 算子，并用截断幂函数确定精确范数。本章将关于尺度参数 $t$ 的积分推广为正 Borel 测度积分，通过对数坐标中的等距共轭把尺度变换转化为平移，证明正尺度平均的精确范数公式。对于有限符号核，利用 Fourier 乘子确定 Hilbert 空间中的精确范数，并说明总变差上界未必最优。

## 42.1 加权空间的对数等距共轭

固定 $1\le p<\infty$、$\beta\in\mathbb R$，令 $\gamma=(\beta+1)/p$。给定 $(0,\infty)$ 上在紧集有限的正 Borel 测度 $\nu$，对非负 Borel 函数定义
$$
 A_\nu f(x)=\int_{(0,\infty)}f(tx)\,d\nu(t).
 \tag{42.1}
$$
允许积分取扩展非负实值。令
$$
 (Uf)(s)=e^{\gamma s} f(e^s),\qquad
 \mu(B)=\int_{\{t:\log t\in B\}} t^{-\gamma}\,d\nu(t)
$$
（$B\subset\mathbb R$ 为 Borel 集）。由于 $x=e^s$ 时 $x^\beta\,dx=e^{(\beta+1)s}ds$，$U$ 是从加权 $L^p$ 到无权 $L^p(\mathbb R)$ 的等距同构，其逆是 $(U^{-1}g)(x)=x^{-\gamma}g(\log x)$。将式（42.1）代入 $U$，得到
$$
 (UA_\nu f)(s)=\int_{\mathbb R}(Uf)(s+u)\,d\mu(u).
 \tag{42.2}
$$
在正测度情形，非负函数的式（42.2）即使积分为无穷也成立。若修改了 $f$ 的一个零集上的值，所得输出仍几乎处处相同：在对数坐标中，对每个固定的 $u$，零集的平移仍是零集，随后对 $s,u$ 运用 Tonelli 定理。以下也可直接以 Borel 代表计算。

## 42.2 正尺度平均的精确算子范数

**定理 42.1（正尺度平均的范数）。** 算子 $A_\nu$ 在 $L^p((0,\infty),x^\beta dx)$ 上有界，当且仅当
$$
 M_\gamma=\int_{(0,\infty)}t^{-\gamma}\,d\nu(t)<\infty .
$$
有界时，其精确范数为 $M_\gamma$。

**证明。** 在式（42.2）中，平移是无权 $L^p$ 的等距映射。由 Minkowski 不等式，若 $\mu(\mathbb R)=M_\gamma<\infty$，则对非负输入输出范数至多为 $M_\gamma$ 倍输入范数；对实或复输入先用绝对值控制。此估计也保证积分对一般 $L^p$ 函数几乎处处绝对可积。

为证明下界，在对数坐标中取 $g_L=\mathbf1_{[-L,L]}$。固定 $R>0$，若 $L>R$ 且 $|s|\le L-R$，则对每个 $u\in[-R,R]$，$g_L(s+u)=1$。因 $\mu$ 非负，将积分限制在上述 $u$ 的范围可得非负下界，于是
$$
 \frac{\left\|\int g_L(\,\cdot+u)\,d\mu(u)\right\|_p}{\|g_L\|_p}
 \ge \mu([-R,R])\left(1-\frac{R}{L}\right)^{1/p}.
$$
先令 $L\to\infty$，再令 $R\to\infty$，得下界 $M_\gamma$。若该值无穷，则上述非负测试已排除有界性。将这些测试函数经 $U^{-1}$ 换回原变量，得到的是 $x^{-\gamma}$ 乘以在对数坐标中区间长度趋于无穷的截断函数，这与[上一章](41_weighted_hardy_averages_sharp_norms_and_endpoints.md)的最优常数构造一致。

例如 Hardy 平均 $H$ 取 $d\nu=\mathbf1_{(0,1)}dt$，所以有界要求 $\gamma<1$。共轭 Hardy 平均
$$
 Kf(x)=\int_x^\infty f(y)\,\frac{dy}{y}
      =\int_1^\infty f(tx)\,\frac{dt}{t}
$$
取 $d\nu=\mathbf1_{[1,\infty)}dt/t$，因而有界恰当 $\gamma>0$，范数为 $1/\gamma=p/(\beta+1)$。两个算子的尺度积分区间不同，故有界性对应不同的指数条件。在无权的 $1<p<\infty$ 情形，$K$ 为 $H$ 的伴随算子：Tonelli 交换积分后，对非负测试函数有 $\int Hf(x)g(x)dx=\int f(y)Kg(y)dy$；利用两算子在相应共轭指数空间中的有界性，可推广至绝对可积的配对。

## 42.3 有限符号核的 Fourier 乘子与精确范数

若 $\nu$ 为局部有限的实或复测度，并且 $\int_{(0,\infty)}t^{-\gamma}\,d|\nu|(t)<\infty$，则其加权对数核 $\mu$ 为有限实或复测度。对 $p=2$，在复值空间（实测度时也可限制到实值空间）上，使用 Plancherel 定理得到算子范数：
$$
 \|A_\nu\|_{2,\beta}=
 \sup_{\xi\in\mathbb R}
 \left|\int_{\mathbb R}e^{i\xi u}\,d\mu(u)\right|.
 \tag{42.3}
$$
这里 $\mu$ 和 $\gamma=(\beta+1)/2$ 的定义与上文相同。为证明式（42.3），在对数坐标中先取 $g\in L^1\cap L^2$，因为 $\mu$ 有限，可以交换 Fourier 积分和核积分；采用 Fourier 变换约定 $e^{-i\xi s}$，此时 $g(s+u)$ 的变换是 $e^{i\xi u}\widehat g(\xi)$。因此式（42.2）在频域对应乘子算子，其乘子为连续有界的函数 $m(\xi)=\int e^{i\xi u}\,d\mu(u)$。Plancherel 给出上界，再由稠密性推广到 $L^2$。对任意低于 $\sup|m|$ 的正数，连续性保证存在一个正长度的有界频率区间，使其中 $|m|$ 都超过该数；在复值 $L^2$ 上，取 $\widehat g$ 为该区间的指标函数即可给出下界。若 $\mu$ 是实符号测度且限制输入为实函数，则 $m(-\xi)=\overline{m(\xi)}$；可改取该区间与其反射区间之并的指标函数作为 $\widehat g$，它具有 共轭对称性，其逆 Fourier 变换为实值，仍给出相同的下界。若 $m$ 恒为零，由上界直接得范数为零。

例如在 $L^2(dx/x)$ 上，$\gamma=0$。对
$$
 Af(x)=f(x)+f(ex)-f(e^2x),
$$
核是 $\delta_0+\delta_1-\delta_2$，总变差为 $3$；但乘子为 $1+e^{i\xi}-e^{2i\xi}=e^{i\xi}(1-2i\sin\xi)$，最大模为 $\sqrt5<3$。在这个例子中，各项的符号可能引起抵消。因此正核的总质量范数公式不能直接推广到符号核。

## 习题

<div data-mb-exercise="ch42-ex01">

**42.1** 在无权 $L^2(0,\infty)$ 上，求 $Af(x)=f(x)+3f(2x)+2f(x/2)$ 的精确算子范数。证明三角不等式所得上界为最优常数。

</div>

<div data-mb-exercise="ch42-ex02">

**42.2** 对实数 $\delta$，令
$$
 Af(x)=\int_1^\infty t^{-\delta} f(tx)\,\frac{dt}{t}.
$$
求它在 $L^p(x^\beta dx)$ 上的有界条件和有界时的精确范数，包括等号边界。

</div>

<div data-mb-exercise="ch42-ex03">

**42.3** 固定 $0<\eta<1$，令 $Af=\int_\eta^1 f(t\,\cdot)\,dt/t$。分别求 $\beta=-1$ 与 $\beta\ne-1$ 时的精确范数，并验证第二个常数在 $\beta\to-1$ 时是否趋于第一个。

</div>

<div data-mb-exercise="ch42-ex04">

**42.4** 在 $L^2(dx/x)$ 上求 $Af(x)=f(x)-f(ex)$ 的精确范数。是否所有符号核都会使范数严格小于总变差？

</div>

<div data-mb-exercise="ch42-ex05">

**42.5** 在 $L^p(dx/x)$（$1\le p<\infty$）上取
$$
 A_\eta f=\frac1{\log(1/\eta)}\int_\eta^1 f(t\,\cdot)\,\frac{dt}{t}.
$$
证明 $\eta\uparrow1$ 时 $A_\eta f\to f$ 在 $L^p(dx/x)$ 范数下对每个固定的 $f$ 成立。在 $p=2$ 时，证明这不是算子范数收敛。

</div>

[本章习题解答](SOLUTIONS.md#第四十二章)
