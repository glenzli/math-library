# 第六十章　一维高斯和怎样记住二维周期格

上一章使用格点上的正规乘积构造 sigma 函数。另一方面，如果周期格已经化成 $1,\tau$ 的标准形状（$\operatorname{Im}\tau>0$），也可以沿一个方向做 Fourier 展开，再用另一个方向的平移关系固定 Fourier 系数。Jacobi theta 函数正由这样的高斯型级数得到：它在复变量 $z$ 上是整函数，虽然不是双周期函数，却具有适合消去的准周期乘子。利用辐角原理可以完整描述它的零点格，而 Poisson 求和又解释了交换两个基本周期时高斯和为什么有特殊的变换公式。本章选取最常用的偶 theta 级数和奇 theta 级数，建立其全纯性、准周期、零点与热方程，并证明一个基本的模参数交换恒等式。

## 60.1 两个 theta 级数与正规收敛

令 $\tau\in\mathbb H=\{\tau\in\mathbb C:\operatorname{Im}\tau>0\}$，记归一格为 $\Lambda_\tau=\mathbb Z+\tau\mathbb Z$。定义
$$
 \Theta(z,\tau)=\sum_{n\in\mathbb Z}
        \exp(\pi i n^2\tau+2\pi i nz),
$$
以及
$$
 \vartheta(z,\tau)=-i\sum_{n\in\mathbb Z}(-1)^n
        \exp\bigl(\pi i(n+\tfrac12)^2\tau+
                   2\pi i(n+\tfrac12)z\bigr).
$$
本章使用完整周期 $1,\tau$，因而变量 $z$ 是以周期一为尺度的坐标。若采用传统变量 $\pi z$，这两个函数分别对应常见记号 $\theta_3$ 与 $\theta_1$。在固定 $\tau$ 时，把奇级数的 $n$ 与 $-n-1$ 两项配对还可写成
$$
 \vartheta(z,\tau)=
 2\sum_{n=0}^\infty(-1)^n e^{\pi i(n+1/2)^2\tau}
                \sin\bigl((2n+1)\pi z\bigr).
$$

**命题 60.1（全纯性与热方程）。** 两个级数在 $\mathbb C\times\mathbb H$ 的每个紧集上正规收敛，定义关于两变量的全纯函数。$\Theta$ 为 $z$ 的偶函数，$\vartheta$ 为奇函数，并且二者都满足
$$
 \partial_\tau U=\frac1{4\pi i}\partial_z^2 U.
$$

**证明。** 在任意这样的紧集上，$\operatorname{Im}\tau$ 有正下界 $\delta$，$|\operatorname{Im}z|$ 有有限上界 $M$。对偶级数的第 $n$ 项，其模长不超过
$$
 e^{-\pi\delta n^2+2\pi M|n|}.
$$
这一高斯衰减足以控制所有有界次数的 $n$ 的多项式倍数，故级数及各阶逐项导数一致绝对收敛。奇级数只需以 $n+1/2$ 替换整数变量，结论相同。由全纯函数项级数的局部一致收敛定理得到全纯性。偶性来自 $\Theta$ 中 $n\mapsto-n$ 重新编号；奇性来自 $\vartheta$ 中 $n\mapsto-n-1$ 重新编号。最后以偶级数为例，对第 $n$ 项取 $\partial_\tau$ 产生因子 $\pi i n^2$，对 $z$ 求两次导数产生 $-4\pi^2n^2$；乘 $1/(4\pi i)$ 恰得相同因子。奇级数也是同样的计算，所以逐项微分给热方程。

如果把 $\tau=it$ 限定在正虚轴、$t>0$，那么链式法则给 $\partial_tU(z,it)=i\partial_\tau U(z,it)=(1/(4\pi))\partial_z^2U(z,it)$。在实变量 $z$ 上，这正是周期热方程（奇级数的空间反周期对应把周期取为二）。因此高斯级数与热演化并非表面上的相似：其 Fourier 模态衰减是热方程的直接谱结构。

## 60.2 准周期关系与零点计数

**命题 60.2（两个基本方向的准周期）。** 两函数满足
$$
 \begin{aligned}
 \Theta(z+1,\tau)&=\Theta(z,\tau),\\
 \Theta(z+\tau,\tau)&=e^{-\pi i\tau-2\pi iz}\Theta(z,\tau),\\
 \vartheta(z+1,\tau)&=-\vartheta(z,\tau),\\
 \vartheta(z+\tau,\tau)&=-e^{-\pi i\tau-2\pi iz}\vartheta(z,\tau).
 \end{aligned}
$$

**证明。** 平移一时，偶级数的每项多出 $e^{2\pi in}=1$；奇级数则多出 $e^{2\pi i(n+1/2)}=-1$。平移 $\tau$ 时，偶级数的指数中 $n^2\tau+2n\tau=((n+1)^2-1)\tau$，同时将 $nz$ 改写为 $(n+1)z-z$，再取 $n+1$ 为新求和指标，得到第二式。对于奇级数做同样配平方和重新编号，但因 $(-1)^n$ 在指标增一时改变符号，便额外产生一个负号。全部重新编号都合法，由命题 60.1 的绝对收敛性已得到保证。

这两个函数都不是普通椭圆函数，因为平移 $\tau$ 的因子依赖于 $z$，它们可以整而非恒常。准周期却仍足以通过辐角原理确定每个基本胞中的零点数。

**定理 60.3（两个 theta 函数的零点格）。** $\vartheta(\cdot,\tau)$ 的零点恰为 $\Lambda_\tau$ 的格点，均为简单零点；$\Theta(\cdot,\tau)$ 的零点恰为
$$
 \frac{1+\tau}{2}+\Lambda_\tau,
$$
也均为简单零点。

**证明。** 两函数都不是恒零：例如 $\Theta$ 在实区间 $[0,1]$ 上的第零 Fourier 系数为一；对于 $\vartheta$，将其乘 $e^{-\pi i z}$ 后成为周期一的 Fourier 级数，其第零系数为 $-i e^{\pi i\tau/4}\ne0$。这些系数可以用正规收敛级数逐项积分读取。

令 $U$ 为任一上述非零整函数，$g(z)=U'(z)/U(z)$。由准周期公式（求导符号指 $z$ 导数），有
$$
 g(z+1)=g(z),\qquad g(z+\tau)=g(z)-2\pi i.
$$
取不含边界零点的逆时针基本平行四边形 $Q$。一组沿 $\tau$ 方向的对边积分抵消；另一组沿一方向的对边积分则因第二式给出
$$
 \int_{\partial Q}g(z)\,dz=2\pi i.
$$
例如底边沿 $z_0$ 到 $z_0+1$，顶边为平移 $\tau$ 后的反向边，其和为 $\int_{z_0}^{z_0+1}(g(z)-g(z+\tau))dz=2\pi i$。由辐角原理，每个这样的基本胞内恰有一个零点（按重数计）。平移的非零指数乘子保证零点在格平移下保持。

由于 $\vartheta$ 是奇函数，$\vartheta(0,\tau)=0$，因此该零点类已经用完全部零点计数，所有零点都简单且属于该格类。对于 $\Theta$，令 $z=(1+\tau)/2$，级数项化为 $(-1)^n e^{\pi i(n^2+n)\tau}$，而指标 $-n-1$ 的项与之符号相反，故这些项两两抵消、级数和为零。每个基本胞同样只有这一个简单零点类，因此得到声明的全部零点。

这两种 theta 函数的差别已由零点位置和准周期乘子决定，稍后可以在相同零点结构下构造其他表示形式，再利用整的双周期比函数说明各表示的比例为常数。

## 60.3 Poisson 求和怎样交换两个基本周期

对 $\Theta$，还有一个把 $\tau$ 变为 $-1/\tau$（并相应改变 $z$）的恒等式。它来自高斯函数 Fourier 变换的特殊结构，而不是逐项简单重排就能得到的。

**定理 60.4（Jacobi 的周期交换变换）。** 对 $\tau\in\mathbb H$ 及 $z\in\mathbb C$，
$$
 \Theta(z/\tau,-1/\tau)
 =\sqrt{-i\tau}\,e^{\pi i z^2/\tau}\Theta(z,\tau),
$$
其中平方根取右半平面中与正实轴正值相容的全纯分支（$-i\tau$ 的实部严格为正）。

**证明。** 先取 $\tau=it$、$t>0$，在实直线变量 $x$ 上令
$$
 f(x)=e^{-\pi t x^2+2\pi i zx}.
$$
即使 $z$ 为复数，高斯衰减仍压倒实轴上的指数增长，所以 $f$ 为 Schwartz 函数。采用 Fourier 变换约定 $\widehat f(k)=\int_{\mathbb R}f(x)e^{-2\pi i kx}dx$，标准高斯积分给
$$
 \widehat f(k)=t^{-1/2}e^{-\pi(k-z)^2/t}.
$$
可先对实 $z$ 使用高斯 Fourier 变换，再将两边作为 $z$ 的整函数，用恒等定理得到复变量版本；被积函数的局部一致可积性由高斯衰减保证。

为说明此处 Poisson 求和的使用，考察周期化函数 $F(x)=\sum_{n\in\mathbb Z}f(x+n)$，高斯衰减使所有逐项求导级数局部一致收敛，函数为光滑周期一函数。它的第 $k$ 个 Fourier 系数，按区间平移并求和等于 $\widehat f(k)$。这些系数也是高斯型衰减，因此 Fourier 级数绝对一致收敛并表示 $F$（由 Fourier 系数的唯一性）。在 $x=0$ 处便得到
$$
 \sum_{n\in\mathbb Z}f(n)=\sum_{k\in\mathbb Z}\widehat f(k).
$$
代入此 $f$ 得
$$
 \Theta(z,it)
 =t^{-1/2}e^{-\pi z^2/t}
       \sum_{k\in\mathbb Z}e^{-\pi k^2/t+2\pi kz/t}.
$$
最后的和恰为 $\Theta(z/(it),i/t)$，移项得定理在 $\tau=it$ 上成立。对于固定复数 $z$，公式两边都是关于 $\tau\in\mathbb H$ 的全纯函数：右边所用平方根分支已指定，左边的 $-1/\tau$ 仍在上半平面内，而命题 60.1 确保级数全纯。由恒等定理（正虚轴在域内有聚点），公式延拓到整个上半平面。

这个恒等式把一个虚部很小的参数换成虚部可能更大的参数。在纯虚参数 $\tau=it$ 下，交换变为 $t\mapsto1/t$；当 $t$ 极小时，原高斯级数收敛较慢，而变换后的高斯级数衰减更快。这在特殊函数的解析计算中具有直接用途。

## 习题

<div data-mb-exercise="ch60-ex01">

**60.1　奇性与热方程的逐项核对。** 从 $\vartheta$ 的双边指数级数出发，配对 $n$ 和 $-n-1$，推导正弦级数形式并验证热方程的系数 $1/(4\pi i)$。

</div>

<div data-mb-exercise="ch60-ex02">

**60.2　两个周期方向的次序是否相容。** 分别计算 $\Theta(z+1+\tau,\tau)$ 与 $\vartheta(z+1+\tau,\tau)$ 的乘子，检查先平移一再平移 $\tau$，与次序颠倒时是否一致。

</div>

<div data-mb-exercise="ch60-ex03">

**60.3　从零点类读出导数非零。** 证明 $\vartheta'(0,\tau)\ne0$，并说明 $\Theta((1+\tau)/2,\tau)=0$ 时其 $z$ 导数也不为零。要是这两个零点中的一个是二重零点，哪个计数关系会被违反？

</div>

<div data-mb-exercise="ch60-ex04">

**60.4　纯虚参数的高斯和互换。** 设 $S(t)=\sum_{n\in\mathbb Z} e^{-\pi t n^2}$（$t>0$）。利用定理 60.4 求 $S(t)$ 与 $S(1/t)$ 的关系，并给出在 $t=1$ 时该关系所能推出的结论；进一步求 $\lim_{t\downarrow0}\sqrt t\,S(t)$。

</div>

<div data-mb-exercise="ch60-ex05">

**60.5　关于参数平移的直接关系。** 证明 $\Theta(z,\tau+1)=\Theta(z+1/2,\tau)$ 与 $\vartheta(z,\tau+1)=e^{\pi i/4}\vartheta(z,\tau)$。解释为何这里不需要 Poisson 求和，而上一节的周期交换变换却需要另一种论证。

</div>

[本章习题解答](SOLUTIONS.md#第六十章)
