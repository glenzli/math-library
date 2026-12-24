# 第七十六章　Bessel 转折点的 Airy 核：为什么边缘波动尺度是立方根

离散 Bessel 核已经给出了 Plancherel 最长行的精确宏观常数二。但仅靠固定比例外侧的指数尾界，还不能理解最长行在中心 $2t$ 附近的波动。此时 Bessel 系数的 Cauchy 积分发生一个特殊的转折：将阶数写成 $m=2t+x t^{1/3}$ 后，指数中的一阶项相消，二阶项原本为零，首先留下非零的是三阶项。为严格处理这一极限，不必在振荡的单位圆积分上分割许多区域，只需把积分圆半径稍微移到 $e^{t^{-1/3}}$，便能在新的积分变量中获得统一的高斯主控，从而推出普通 Airy 函数与完整离散 Bessel 核在边缘的局部一致极限。这种统一估计还会用于无穷粒子无占用概率的极限。

## 76.1 从 Laurent 系数选取转折点圆周

回顾[离散 Bessel 核的生成函数](74_infinite_plancherel_projection_discrete_bessel_kernel.md)，
$$
 J_m(2t)=[z^m]\exp(t(z-z^{-1})),\qquad
 K_t(m,n)=\sum_{j\ge1}J_{m+j}(2t)J_{n+j}(2t).
$$
这里 $m,n$ 为整数位置，而 $t$ 是趋于无穷的正参数。记 $h=t^{-1/3}$，在 Laurent 系数的积分中取圆周半径 $e^h$，参数化为 $z=e^{h+i\theta}$。于是
$$
 J_m(2t)=\frac1{2\pi}\int_{-\pi}^{\pi}
       \exp(2t\sinh(h+i\theta)-m(h+i\theta))\,d\theta .
$$
将边缘归一化坐标记为 $x_m=h(m-2t)$，并代入 $\theta=h v$：
$$
 h^{-1}J_m(2t)=\frac1{2\pi}\int_{-\pi/h}^{\pi/h}
       \exp(2t\sinh(h(1+iv))-mh(1+iv))\,dv .
$$
固定有界 $v$，由 $\sinh w=w+w^3/6+O(w^5)$ 和 $th^3=1$，可知指数为
$$
 \frac{(1+iv)^3}{3}-x_m(1+iv)
             +O(h^2|1+iv|^5).
$$
因此若 $x_m\to x$，有界 $v$ 区间内的被积函数趋于
$\exp((1+iv)^3/3-x(1+iv))$。这正是 Airy 积分的形式；但将有限区间扩大到整个实轴还需要统一的主控。

## 76.2 统一的高斯主控与 Airy 函数极限

指数的真实部分可以在不使用局部 Taylor 展开的情况下精确写为
$$
 2t(\sinh h-h)-x_m
         -2t\sinh h(1-\cos(hv)).
$$
当 $t\ge1$ 时 $0<h\le1$，存在绝对常数 $C$ 使
$\sinh h-h\le C h^3$，故第一项有统一上界。另一方面，在整个积分区间 $|hv|\le\pi$，有 $1-\cos(hv)\ge2h^2v^2/\pi^2$（由 $1-\cos w=2\sin^2(w/2)$ 与凹函数正弦在半区间的弦下界得到）。再用 $\sinh h\ge h$，可知
$$
 \operatorname{Re}\bigl(2t\sinh(h(1+iv))-mh(1+iv)\bigr)
 \le C_0-x_m-\frac4{\pi^2}v^2 .
$$
这同时给出两个结果。

第一，定义 Airy 函数的竖直线积分表示
$$
 \operatorname{Ai}(x)=\frac1{2\pi}
 \int_{\mathbb R}\exp((1+iv)^3/3-x(1+iv))\,dv .
$$
该积分绝对收敛，因为指数实部为 $1/3-v^2-x$；对于实数 $x$，函数值为实数，由 $v$ 与 $-v$ 的共轭对称性可见。它是标准 Airy 函数的等价积分定义，本章可直接用这一定义。对每个紧区间中的 $x_m$，上述 Taylor 误差在有界 $v$ 区间一致趋零，而外部由同一高斯尾积分一致控制，因此
$$
 h^{-1}J_m(2t)-\operatorname{Ai}(x_m)\longrightarrow0
 \quad(t\to\infty)
$$
对 $x_m$ 在任意固定紧区间中的格点取一致极限。特别地，若 $m=\lfloor2t+x t^{1/3}\rfloor$，则 $x_m\to x$ 并有 $t^{1/3}J_m(2t)\to\operatorname{Ai}(x)$。

第二，直接取绝对值并积分，得到一个不依赖于紧区间上端的全局衰减界
$$
 \boxed{\displaystyle
 h^{-1}|J_m(2t)|\le C_1e^{-x_m}
          \quad(t\ge1,\ m\in\mathbb Z).}
$$
类似地，Airy 积分绝对值也给
$|\operatorname{Ai}(x)|\le C_2e^{-x}$ 对全部实数 $x$ 成立。负 $x$ 处此界很粗，但在任何固定下限以右都是可积的，特别适于边缘核的无穷尾控制。

## 76.3 从求和核到积分核

在边缘格点 $\mathcal L_t=h(\mathbb Z-2t)$ 上定义归一化核
$$
 k_t(x_m,x_n)=h^{-1}K_t(m,n).
$$
由离散 Bessel 核定义，
$$
 k_t(x_m,x_n)
 =h\sum_{j\ge1}
   [h^{-1}J_{m+j}(2t)] [h^{-1}J_{n+j}(2t)] .
$$
注意 $m+j$ 的边缘坐标是 $x_m+jh$，因此上一节的局部一致极限恰与这个求和网格相配。给定两个有限坐标 $x,y$，若 $x_m\to x,x_n\to y$，则在 $0\le jh\le R$ 的有限长度范围内，求和趋于相应 Airy 乘积积分。剩余尾部可用统一界估计：
$$
 h\sum_{jh>R}
 |h^{-1}J_{m+j}(2t)h^{-1}J_{n+j}(2t)|
 \le C_1^2 e^{-x_m-x_n}\,
       h\sum_{jh>R}e^{-2jh}.
$$
该几何级数对 $0<h\le1$ 有一个常数乘 $e^{-2R}$ 的统一上界。于是先取 $R$ 足够大，再令 $t\to\infty$，得到
$$
 \boxed{\displaystyle
 k_t(x_m,x_n)\longrightarrow
 K_{\mathrm{Ai}}(x,y)=\int_0^\infty
     \operatorname{Ai}(x+s)\operatorname{Ai}(y+s)\,ds .}
$$
同一证明给出对任意固定紧矩形内格点的局部一致极限。该积分核称为 Airy 核，它是实对称的 Gram 核，所以对任意有限点集，主子矩阵半正定。离散缩放核也为半正定，因为原离散 Bessel 核是正交投影。

还可从相同几何级数得到一个全局包络：
$$
 |k_t(x_m,x_n)|
 \le C_1^2 e^{-x_m-x_n}\frac{h}{e^{2h}-1}
 \le \frac{C_1^2}{2}e^{-x_m-x_n}.
$$
Airy 核有同样形式的包络 $|K_{\mathrm{Ai}}(x,y)|\le(C_2^2/2)e^{-x-y}$。这意味着在任一固定边缘下限 $s$ 以右，缩放核既有局部一致极限，也有统一指数可积的尾部。下一章将用它们控制无穷多个主子行列式之和，而不是只根据逐点核极限作形式代入。

## 习题

<div data-mb-exercise="ch76-ex01">

从 Laurent 系数的 Cauchy 积分出发，代入 $z=e^{h+i\theta}$、$h=t^{-1/3}$、$\theta=hv$，推导本章的缩放积分表示并核对 $x_m=h(m-2t)$ 的符号。

</div>

<div data-mb-exercise="ch76-ex02">

在 $v$ 有界时，逐项展开 $2t\sinh(h(1+iv))-mh(1+iv)$ 到三次项，说明为何 $h=t^{-1/3}$ 是能保留非零三次项的尺度。

</div>

<div data-mb-exercise="ch76-ex03">

证明对 $|w|\le\pi$ 有 $1-\cos w\ge2w^2/\pi^2$，再利用该不等式推导缩放积分在整个积分区间上的高斯主控。

</div>

<div data-mb-exercise="ch76-ex04">

从 Airy 函数的竖直线积分，计算指数的实部，证明此函数为实数（当 $x$ 为实数）且满足 $|\operatorname{Ai}(x)|\le Ce^{-x}$。

</div>

<div data-mb-exercise="ch76-ex05">

利用 Bessel 系数的统一衰减界计算缩放核的全局包络，并说明为何仅有 Bessel 系数的紧区间逐点极限不足以直接把无穷核求和变成 Airy 积分。

</div>
