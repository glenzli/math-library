# 第五十四章　Poisson 求和、周期化与格点求积

实线的 Fourier 变换连续地记录各个频率；如果把函数每隔固定距离平移并叠在一起，得到周期函数，其频率却只取离散的整倍数。把这两个描述连接起来，可以得到一条精确的格点求和恒等式，并解释为什么对足够光滑且迅速衰减的函数，无穷梯形求积的误差能比任意固定幂次下降得更快。

## 54.1 将迅速衰减的函数叠成周期函数

沿用 [第六章](06_real_line_fourier_transform_and_convolution.md) 的 Fourier 约定

$$
\widehat f(\xi)=\int_{\mathbb R} f(x)e^{-2\pi i x\xi}\,dx.
$$

设 $f$ 属于 Schwartz 类，即 $f$ 光滑且对任意非负整数 $m,r$，$|x|^m|f^{(r)}(x)|$ 有界。任给间距 $h>0$，定义

$$
P_h f(x)=\sum_{n\in\mathbb Z}f(x+nh).
$$

对 $x\in[0,h]$ 及充分大的 $|n|$，有 $|x+nh|\ge h(|n|-1)$，故级数及各阶导数级数都在该区间绝对一致收敛。移项可见它以 $h$ 为周期。

这个周期函数的第 $k$ 个 Fourier 系数是

$$
\begin{aligned}
c_k&=\frac1h\int_0^h \sum_n f(x+nh)e^{-2\pi i kx/h}\,dx\\
&=\frac1h\sum_n\int_{nh}^{(n+1)h}f(u)e^{-2\pi i ku/h}\,du
=\frac1h\widehat f(k/h).
\end{aligned}
$$

交换和与积分由一致收敛或绝对可积性保证；换元时 $e^{2\pi i kn}=1$，因此所有格点区间上的积分恰好合为一次实线积分。

## 54.2 Poisson 求和的移位与调制形式

Schwartz 函数的 Fourier 变换也迅速衰减；特别由反复分部积分可得 $|\widehat f(\xi)|\le C_M(1+|\xi|)^{-M}$，每个整数 $M>0$ 都有适当常数。故上节所得 Fourier 系数绝对可和，级数一致收敛。由周期 Fourier 系数唯一性（例如 [第五章](05_fejer_sums_and_uniform_convergence.md) 的 Fejér 逼近），得到

$$
\sum_n f(x+nh)=\frac1h\sum_k\widehat f(k/h)e^{2\pi i kx/h}.
$$

特别令 $x=0$，

$$
h\sum_n f(nh)=\sum_k\widehat f(k/h).
$$

若需要在格点项上附带相位，取 $g(y)=e^{-2\pi i a y}f(y)$，由调制规则 $\widehat g(\xi)=\widehat f(\xi+a)$。将 Poisson 恒等式用到 $g$，再乘 $e^{2\pi i ax}$，得到

$$
\sum_n f(x+nh)e^{-2\pi i an h}
=\frac1h\sum_k\widehat f(k/h+a)e^{2\pi i(k/h+a)x}.
$$

这个形式区分了格点的空间平移和采样项的相位调制，两边的相位均可从同一变换约定直接推出。

## 54.3 Gaussian 的格点倒数关系

对 $g_a(x)=e^{-\pi a x^2}$，$a>0$，由 Gaussian Fourier 变换与伸缩规则

$$
\widehat g_a(\xi)=a^{-1/2}e^{-\pi \xi^2/a}.
$$

在间距一的 Poisson 求和公式中代入这个函数，就得到

$$
\sum_{n\in\mathbb Z}e^{-\pi a n^2}
=a^{-1/2}\sum_{k\in\mathbb Z}e^{-\pi k^2/a}.
$$

当 $a$ 很小时，左边需要许多项才衰减；右边的非零格点项则非常小。两边是同一个值，因而也提供了互换大、小参数的计算方式。

例如在 $a\ge1$ 时，对 $n\ge1$ 用 $n^2\ge n$ 得

$$
0\le\sum_{n\in\mathbb Z}e^{-\pi a n^2}-1
\le\frac{2e^{-\pi a}}{1-e^{-\pi a}}.
$$

若 $a<1$，将此估计用于倒数参数再乘 $a^{-1/2}$ 即得相应精确主项与尾界。

## 54.4 无穷梯形求积的频率误差

利用 $\widehat f(0)=\int_\mathbb R f$，移位求和公式给出积分误差的精确表达式

$$
h\sum_n f(x+nh)-\int_{\mathbb R}f(u)\,du
=\sum_{k\ne0}\widehat f(k/h)e^{2\pi i kx/h}.
$$

当 $0<h\le1$，若已知 $|\widehat f(\xi)|\le C_M(1+|\xi|)^{-M}$ 且 $M>1$，则

$$
\left|h\sum_n f(x+nh)-\int_{\mathbb R}f\right|
\le2C_M h^M\sum_{k=1}^\infty k^{-M}.
$$

右边与位移 $x$ 无关；Schwartz 情形可以逐个选择任意整数 $M>1$，因此误差比任何固定幂次更快地下降。常数随 $M$ 改变，所以这并不自动给指数衰减。若数值计算只取有限格点，还需要另外控制被截去的空间尾和，不能只估上式的无穷格点误差。

## 54.5 习题

<div data-mb-exercise="ch54-ex01">

证明 Schwartz 周期化的所有阶导数级数在一个周期上绝对一致收敛，并说明为何可以逐项计算 Fourier 系数。

</div>

<div data-mb-exercise="ch54-ex02">

独立计算调制后的移位 Poisson 公式。检查 $a=1/(2h)$ 时格点上的交错符号及频谱上的半格移动。

</div>

<div data-mb-exercise="ch54-ex03">

由 Gaussian 的格点倒数关系，给出 $a=1/16$ 时该无穷和与四的差的明确上界。

</div>

<div data-mb-exercise="ch54-ex04">

若 $|\widehat f(\xi)|\le C(1+|\xi|)^{-4}$，写出不依赖格点位移的无穷梯形误差四次上界。如何用一个简单积分比较给出不含无穷级数的常数？

</div>

<div data-mb-exercise="ch54-ex05">

令 $f(x)=e^{-\pi x^2}$。比较格点间距 $h$ 与 $h/2$ 的无穷梯形误差的明确上界，并解释有限格点截断仍需什么条件。

</div>

[本章习题解答](SOLUTIONS.md#第五十四章)
