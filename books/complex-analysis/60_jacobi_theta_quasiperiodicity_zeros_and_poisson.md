# 第六十章　Jacobi theta 准周期、零点与 Poisson 交换

上一章利用格点上的正规乘积构造了 sigma 函数。若周期格归一化为 $1,\tau$ 的形式（$\operatorname{Im}\tau>0$），亦可沿第一周期方向作 Fourier 展开，并由第二周期方向的准周期关系确定 Fourier 系数。Jacobi theta 函数由相应的高斯型级数定义，在变量 $z$ 上为整函数，并满足准周期关系。其零点可由辐角原理刻画，交换两个基本周期时的变换公式则可由 Poisson 求和导出。本章建立偶 theta 函数与奇 theta 函数的全纯性、准周期性、零点结构、热方程和基本模变换公式。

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
本章采用完整周期 $1,\tau$，故变量 $z$ 以周期一为尺度。若采用传统变量 $\pi z$，这两个函数分别对应常见记号 $\theta_3$ 和 $\theta_1$。固定 $\tau$，将奇级数中的 $n$ 与 $-n-1$ 两项配对，即得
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

令 $\tau=it$，其中 $t>0$。链式法则给出 $\partial_tU(z,it)=i\partial_\tau U(z,it)=(1/(4\pi))\partial_z^2U(z,it)$。若将 $z$ 限制为实变量，此式即周期热方程（奇级数具有空间反周期性，故可取周期为二）。相应高斯级数的 Fourier 系数由热方程各 Fourier 模态的指数衰减规律确定。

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

**证明。** 平移一时，偶级数的每项乘以 $e^{2\pi in}=1$，奇级数的每项乘以 $e^{2\pi i(n+1/2)}=-1$。平移 $\tau$ 时，在偶级数的指数中利用 $n^2\tau+2n\tau=((n+1)^2-1)\tau$，并将 $nz$ 改写为 $(n+1)z-z$，以 $n+1$ 为新求和指标，即得第二式。对奇级数作相同的配方和重新编号，由于 $(-1)^n$ 在指标增一时改变符号，乘子中另有一个负号。所有重新编号均由命题 60.1 的绝对收敛性保证合法。

沿 $\tau$ 方向的平移乘子依赖于 $z$，故这两个函数不是关于该格的椭圆函数；全纯性并不蕴含常值性。由准周期关系及辐角原理，仍可确定每个基本胞内的零点数。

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

由 $\vartheta$ 的奇性知 $\vartheta(0,\tau)=0$。这个零点类的所有平移点均为零点，而每个基本胞的零点总重数为一，所以全部零点均属于此格类，且皆为简单零点。对 $\Theta$，取 $z=(1+\tau)/2$，其级数项为 $(-1)^n e^{\pi i(n^2+n)\tau}$；指标 $-n-1$ 的对应项符号相反，故绝对收敛的级数两两抵消，取值为零。结合每个基本胞的零点计数，即得该函数全部零点及重数。

上述零点及准周期关系可用于比较函数的不同表示：具有相同零点重数和准周期乘子的整函数之商是双周期整函数，故为常数。

## 60.3 Poisson 求和与 Jacobi 模变换

对 $\Theta$，下述恒等式涉及模参数 $\tau$ 到 $-1/\tau$ 的变换以及变量 $z$ 的相应缩放。证明利用高斯函数的 Fourier 变换及 Poisson 求和。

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

为推导此处的 Poisson 求和公式，考察周期化函数 $F(x)=\sum_{n\in\mathbb Z}f(x+n)$。由高斯衰减知各阶导数级数局部一致收敛，故所得函数光滑且周期为一。平移各积分区间并求和，得到其第 $k$ 个 Fourier 系数为 $\widehat f(k)$。这些系数亦具有高斯型衰减，故 Fourier 级数绝对一致收敛，且由 Fourier 系数唯一性知其和为 $F$。在 $x=0$ 处即得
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

在纯虚参数 $\tau=it$ 下，模参数交换对应 $t\mapsto1/t$。当 $t$ 很小时，原 theta 级数衰减较慢，而变换后的高斯系数衰减较快。因此该恒等式也可用于改进此类参数范围内的级数求值。

## 习题

<div data-mb-exercise="ch60-ex01">

**60.1　奇性与热方程的逐项核对。** 从 $\vartheta$ 的双边指数级数出发，配对 $n$ 和 $-n-1$，推导正弦级数形式并验证热方程的系数 $1/(4\pi i)$。

</div>

<div data-mb-exercise="ch60-ex02">

**60.2　准周期乘子的相容性。** 分别计算 $\Theta(z+1+\tau,\tau)$ 与 $\vartheta(z+1+\tau,\tau)$ 的乘子，验证先平移一再平移 $\tau$ 与相反顺序的结果一致。

</div>

<div data-mb-exercise="ch60-ex03">

**60.3　零点单重性与非零导数。** 证明 $\vartheta'(0,\tau)\ne0$，并说明 $\Theta((1+\tau)/2,\tau)=0$ 时其 $z$ 导数亦非零。指出若其中一个零点具有二重重数，将违反哪一个零点计数关系。

</div>

<div data-mb-exercise="ch60-ex04">

**60.4　高斯和的模变换。** 设 $S(t)=\sum_{n\in\mathbb Z} e^{-\pi t n^2}$（$t>0$）。利用定理 60.4 求 $S(t)$ 与 $S(1/t)$ 的关系，说明在 $t=1$ 时该关系的含义，并求 $\lim_{t\downarrow0}\sqrt t\,S(t)$。

</div>

<div data-mb-exercise="ch60-ex05">

**60.5　关于参数平移的直接关系。** 证明 $\Theta(z,\tau+1)=\Theta(z+1/2,\tau)$ 与 $\vartheta(z,\tau+1)=e^{\pi i/4}\vartheta(z,\tau)$。解释为何这里不需要 Poisson 求和，而上一节的周期交换变换却需要另一种论证。

</div>

[本章习题解答](SOLUTIONS.md#第六十章)
