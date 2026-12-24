# 第七十九章 Theta 的 Poisson 模变换与 Eta 乘积渐近

上一章通过 Jacobi 三重积将 theta 级数与无限乘积连接起来。然而当 nome $q$ 接近一时，级数衰减缓慢，直接计算无限乘积也会遇到大量接近零的小因子。本章使用 Gaussian 的 Fourier 变换及 Poisson 求和，将参数 $t=-\log q/\pi$ 转换为倒数 $1/t$；大、小参数之间的转换给出三种 theta 常数的精确模变换。最后结合 theta 常数的乘积恒等式，推导 Dedekind eta 在虚轴上的变换和 $q$-Pochhammer 积趋于一时的指数级渐近。

## 79.1 Gaussian 的周期化 Poisson 公式

采用 Fourier 变换约定 $\widehat f(\xi)=\int_{\mathbb R}f(x)e^{-2\pi i\xi x}dx$。已知或可由 Gaussian 积分与微分方程推导

$$
\widehat{e^{-\pi t x^2}}(\xi)=t^{-1/2}e^{-\pi\xi^2/t},\qquad t>0.
$$

对实数 $y$ 考虑 $H(y)=t^{-1/2}\sum_{k\in\mathbb Z}e^{-\pi(y-k)^2/t}$。级数在 $y$ 的紧实区间绝对一致收敛，$H$ 为连续的一周期函数。其第 $n$ 个 Fourier 系数通过对 $[0,1]$ 积分并把平移区间拼接为实轴，等于

$$
\widehat H(n)=\int_{\mathbb R}t^{-1/2}e^{-\pi x^2/t}e^{-2\pi i n x}dx=e^{-\pi t n^2}.
$$

这些系数绝对可和，故其 Fourier 级数一致收敛并等于 $H$（由连续周期函数 Fourier 系数唯一性）。得到 Poisson 公式

$$
\sum_{n\in\mathbb Z}e^{-\pi t n^2}e^{2\pi i n y}
=t^{-1/2}\sum_{k\in\mathbb Z}e^{-\pi(k-y)^2/t}.
$$

写 $q=e^{-\pi t}$、$z=\pi y$，就是

$$
\theta_3(z;q)=t^{-1/2}\sum_{k\in\mathbb Z}\exp\left[-\frac{(z-\pi k)^2}{\pi t}\right].
$$

两边关于 $z$ 都是整函数，因为复变量在紧集上时，实部增长的线性项或虚部有界项不会破坏关于指标的二次指数衰减。因此在实轴得到的等式可由恒等定理延伸至所有复 $z$。

## 79.2 三个 theta 常数的模变换

定义

$$
T_3(t)=\sum_{n\in\mathbb Z}e^{-\pi t n^2},\quad
T_2(t)=\sum_{n\in\mathbb Z}e^{-\pi t(n+1/2)^2},\quad
T_4(t)=\sum_{n\in\mathbb Z}(-1)^ne^{-\pi t n^2}.
$$

这分别是 nome $e^{-\pi t}$ 对应的 $\theta_3(0),\theta_2(0),\theta_4(0)$。将 Poisson 公式分别取 $y=0,1/2$，得

$$
T_3(t)=t^{-1/2}T_3(1/t),\qquad
T_4(t)=t^{-1/2}T_2(1/t).
$$

后式交换 $t$ 与 $1/t$ 即给 $T_2(t)=t^{-1/2}T_4(1/t)$。这三个等式均含严格正的常数：前两者的正性或直接由和式得到，$T_4$ 的正性由其与 $T_2$ 的变换得到；它也可由三重积正因子得到。

因此当 $t\downarrow0$，把倒数参数处的指数和首项展开，有

$$
\begin{aligned}
T_3(t)&=t^{-1/2}[1+2e^{-\pi/t}+O(e^{-4\pi/t})],\\
T_2(t)&=t^{-1/2}[1-2e^{-\pi/t}+O(e^{-4\pi/t})],\\
T_4(t)&=2t^{-1/2}e^{-\pi/(4t)}[1+O(e^{-2\pi/t})].
\end{aligned}
$$

第一与第二式由整数平方的最小几个值 $0,1,4$ 确定；第三式由半整数方值 $1/4,9/4,\ldots$ 的最前两项确定。对充分小 $t$，余项可由几何主控求和，例如 $n\ge2$ 时 $n^2\ge4+(n-2)$，所以首两式的余项为 $O(e^{-4\pi/t})$。这里 $T_2$ 与 $T_4$ 名称对应的奇偶符号不可交换，否则小参数行为会完全不同。

另由 theta 级数逐项微分（$t$ 远离零时一致绝对收敛）得热方程

$$
\partial_t\theta_3(z;e^{-\pi t})=\frac{\pi}{4}\partial_z^2\theta_3(z;e^{-\pi t}).
$$

从 Gaussian 周期化表达看，这是实轴上的周期热核形式：空间角变量采用周期 $\pi$、时间扩散系数为 $\pi/4$。

## 79.3 eta 乘积的倒数变换

定义实正的虚轴 eta 值

$$
\eta(t)=e^{-\pi t/12}\prod_{n=1}^\infty(1-e^{-2\pi tn}),\qquad t>0.
$$

记 $q=e^{-\pi t}$。第78章 theta 常数乘积给

$$
\begin{aligned}
T_2(t)&=2q^{1/4}\prod_{n\ge1}(1-q^{2n})(1+q^{2n})^2,\\
T_3(t)&=\prod_{n\ge1}(1-q^{2n})(1+q^{2n-1})^2,\\
T_4(t)&=\prod_{n\ge1}(1-q^{2n})(1-q^{2n-1})^2.
\end{aligned}
$$

利用
$\prod_{n\ge1}(1+q^{2n})\prod_{n\ge1}(1-q^{4n-2})=1$，这是将 $\prod_{n\ge1}(1-q^{2n})$ 按奇偶下标拆分、再使用 $1-q^{4n}=(1-q^{2n})(1+q^{2n})$ 得到。正因子乘积均绝对收敛且非零，故这些比值与重排合法。将三式相乘即得

$$
T_2(t)T_3(t)T_4(t)=2 q^{1/4}\prod_{n\ge1}(1-q^{2n})^3=2\eta(t)^3.
$$

另一方面由模变换，三种常数的乘积在 $t$ 与 $1/t$ 之间乘以 $t^{-3/2}$。因此

$$
2\eta(t)^3=t^{-3/2}2\eta(1/t)^3.
$$

两边实正，取正三次根得

$$
\boxed{\eta(t)=t^{-1/2}\eta(1/t).}
$$

我们在本章只证明了这条在纯虚参数上的 eta 变换；完整复模参数的变换律还包含解析平方根及相位选择，并不由当前实值恒等式自动覆盖。

## 79.4 q-Pochhammer 积的精确指数渐近

在 $t\to\infty$ 时，$\eta(t)=e^{-\pi t/12}(1+O(e^{-2\pi t}))$。因每个 $e^{-2\pi tn}$ 很小，其总和 $O(e^{-2\pi t})$，用对数或积差估计即可证明无限乘积的修正界。由倒数变换，在 $t\downarrow0$，

$$
\eta(t)=t^{-1/2}e^{-\pi/(12t)}[1+O(e^{-2\pi/t})].
$$

将 $q\uparrow1$ 写为 $q=e^{-\epsilon}$、$\epsilon\downarrow0$，令 $t=\epsilon/(2\pi)$。注意 $(q;q)_\infty=e^{\pi t/12}\eta(t)$，故

$$
\boxed{(e^{-\epsilon};e^{-\epsilon})_\infty
=\sqrt{\frac{2\pi}{\epsilon}}
\exp\left(-\frac{\pi^2}{6\epsilon}+\frac{\epsilon}{24}\right)
\left[1+O(e^{-4\pi^2/\epsilon})\right].}
$$

这提供了精确的主要指数、平方根前因子以及指数小的相对误差。若只从每个因子 $1-q^n$ 趋零进行分析，无法直接得到这个指数常数。

## 79.5 习题

<div data-mb-exercise="ch79-ex01">

利用 Gaussian Fourier 变换和一周期化函数，详细证明 79.1 的 Poisson 公式，包括 Fourier 系数的拼接积分及相应级数的收敛性。

</div>

<div data-mb-exercise="ch79-ex02">

从 $y=0,1/2$ 的 Poisson 值推导三个 theta 常数在 $t$ 与 $1/t$ 之间的变换关系，并核对在 $t=1$ 时 $T_2(1)=T_4(1)$。

</div>

<div data-mb-exercise="ch79-ex03">

给出 $T_2(t)$、$T_4(t)$ 当 $t\downarrow0$ 的首两项，并用几何级数严格估计尾部。

</div>

<div data-mb-exercise="ch79-ex04">

从 theta 常数的三重积证明 $T_2T_3T_4=2\eta^3$，再由模变换导出 eta 倒数律。

</div>

<div data-mb-exercise="ch79-ex05">

对 $\epsilon\downarrow0$，从 eta 倒数变换独立推导 $(e^{-\epsilon};e^{-\epsilon})_\infty$ 的精确渐近；进一步写出其对数展开及指数小余项。

</div>

[本章习题解答](SOLUTIONS.md#第七十九章)
