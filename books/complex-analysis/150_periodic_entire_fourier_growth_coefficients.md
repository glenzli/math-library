# 第一百五十章 周期整函数的指数频谱与增长

复平面上的单周期使整函数可视为穿孔平面上的全纯函数。利用这一坐标，周期函数沿虚方向的增长可以精确转化为 Laurent 系数的衰减。与实周期 Fourier 级数不同，复整性已经保证所有有限水平带上的一致收敛；进一步的增长限制则控制频谱大小。正负频率分别由上下半平面的增长控制，因此单方向的指数型只能限制对应的一侧频谱。

## 150.1 周期商与系数

设 $f$ 是整函数，具有周期 $c\in\mathbb C\setminus\{0\}$，即 $f(z+c)=f(z)$。经旋转伸缩设 $g(\zeta)=f(c\zeta)$，则 $g$ 具有周期 $1$。指数映射 $w=e^{2\pi i\zeta}$ 的纤维恰为整数平移轨道。因此

$$
g(\zeta)=F(e^{2\pi i\zeta})
$$

定义出唯一的 $F\in\mathcal O(\mathbb C^\times)$。全纯性由指数映射的局部逆分支给出，不需要在整个穿孔平面上选取一个对数分支。

Laurent 展开 $F(w)=\sum_{n\in\mathbb Z}a_nw^n$ 在任意紧环上正规收敛，故

$$
g(\zeta)=\sum_{n\in\mathbb Z}a_ne^{2\pi i n\zeta}
$$

在任意有界水平带上绝对一致收敛（不要求实方向有界）。由 Laurent 系数积分，沿半径 $e^{-2\pi y}$ 的圆周，

$$
a_n=\int_0^1 g(x+iy)e^{-2\pi i n(x+iy)}\,dx,\qquad y\in\mathbb R.
$$

因此记 $M_y=\sup_{0\le x\le1}|g(x+iy)|$，有 $|a_n|\le M_y e^{2\pi n y}$。正频系数由下半平面的增长控制，负频系数则由上半平面的增长控制；这一符号必须分清。

## 150.2 指数型与有限频谱

**定理（双侧指数型分类）。** 设 $A_+,A_-\ge0$。若对所有 $y\ge0$ 有

$$
M_y\le C(1+y)^m e^{A_+y},\qquad M_{-y}\le C(1+y)^m e^{A_-y},
$$

其中 $C>0$、$m\ge0$，则 $a_n=0$ 除非

$$
-\frac{A_+}{2\pi}\le n\le\frac{A_-}{2\pi}.
$$

**证明。** 当 $n>A_-/(2\pi)$，取系数公式中的高度 $-y$，得到 $|a_n|\le C(1+y)^m e^{-(2\pi n-A_-)y}\to0$。当 $n<-A_+/(2\pi)$，取高度 $y$，得到同样的零系数结论。其余整数只有有限多个。反向若频谱有限且满足上述整数范围，分别对两侧估计每项的模，取 $C=\sum_n|a_n|$ 即可令 $m=0$。边界上等号的频率不必消失。

特别地，若 $f$ 全局满足 $|f(z)|\le C(1+|z|)^m e^{\tau |z|}$，则 $|c\zeta|=|c||\zeta|$。因 $0\le\operatorname{Re}\zeta\le1$ 时 $|\zeta|\le1+|\operatorname{Im}\zeta|$，可用 $A_+=A_-=\tau|c|$；故有限指数型周期整函数必为指数 Laurent 多项式。反之，有限 Fourier 级数有全局有限指数型。

更精确地，若 $g$ 非零且实际频谱的最小、最大整数为 $n_-$、$n_+$，则相应极端项支配两侧：

$$
g(x+iy)=a_{n_-}e^{2\pi i n_-(x+iy)}(1+O(e^{-2\pi y})),
\qquad y\to+\infty,
$$

误差对全部 $x\in\mathbb R$ 一致；下半平面以 $n_+$ 代替。因此最小非负全局指数型为 $2\pi\max(|n_-|,|n_+|)/|c|$。证明上界直接估计每项，反向沿 $z=\pm icy$ 取得对应的极端指数增长。

若只有亚指数增长 $M_{\pm y}\le C e^{o(y)}$（意思是两侧 $\log^+M_{\pm y}/y\to0$），系数公式立即说明所有非零频率消失，$g$ 必为常数。

## 150.3 高阶增长与系数的 Legendre 变换

设 $\rho>1$、$A>0$，并有 $M_{\pm y}\le C e^{Ay^\rho}$。对任意 $n\ne0$ 取合适一侧的高度，由系数界，

$$
|a_n|\le C\inf_{y\ge0}\exp(Ay^\rho-2\pi|n|y).
$$

最优高度 $y_*=(2\pi |n|/(A\rho))^{1/(\rho-1)}$，所以

$$
|a_n|\le C\exp\left[-(\rho-1)A
\left(\frac{2\pi |n|}{A\rho}\right)^{\rho/(\rho-1)}\right].
$$

这就是幂函数的凸共轭所产生的频谱衰减。

**反向命题。** 若数列满足 $|a_n|\le C e^{-b|n|^p}$，其中 $p>1$、$b>0$，则由这些系数组成的 Fourier 级数定义周期整函数，并满足

$$
M_{\pm y}\le C' \exp\left(B y^{p/(p-1)}\right)
$$

其中 $B,C'>0$ 仅依赖于给定常数。事实上，每项模不超过 $C e^{-b|n|^p/2}\exp(-b|n|^p/2+2\pi |n|y)$；第二因子的上界由在 $t\ge0$ 最大化 $-bt^p/2+2\pi ty$ 得到 $\exp(By^{p/(p-1)})$，而第一因子对整数可求和。Weierstrass 判别法同时确保紧集正规收敛。两个方向共同说明有限高阶增长不必具有有限频谱。

## 150.4 二阶增长的显式例子

取

$$
g(\zeta)=\sum_{n\in\mathbb Z}e^{-n^2}e^{2\pi i n\zeta}.
$$

由上节此函数整且周期为 $1$，最大模至多 $C'e^{B|\operatorname{Im}\zeta|^2}$。为了求精确增长阶，沿 $\zeta=-iy$，各项均为正实数，且

$$
-n^2+2\pi ny=\pi^2y^2-(n-\pi y)^2 .
$$

选择距离 $\pi y$ 最近的整数，得 $g(-iy)\ge e^{\pi^2y^2-1/4}$。另一方面，

$$
g(-iy)=e^{\pi^2y^2}\sum_{n\in\mathbb Z}e^{-(n-\pi y)^2}
\le C_0e^{\pi^2y^2},
$$

其中最后的和在平移参数上统一有界：先将平移参数还原到 $[-1/2,1/2]$，再用 $|n-a|\ge |n|-1/2$ 对 $n\ne0$ 求和。对任意实部，三角不等式给出同样的上界。因此其整函数增长阶为 $2$，且二次增长型为 $\pi^2$。这个例子说明“有限阶周期整函数一定是三角多项式”的说法不成立；必须使用线性指数型这一更强条件。

## 习题

<div data-mb-exercise="ch150-ex01">

不使用 Laurent 系数公式，直接通过矩形积分说明 $\int_0^1 g(x+iy)e^{-2\pi i n(x+iy)}dx$ 与 $y$ 无关。

</div>

<div data-mb-exercise="ch150-ex02">

周期 $c=2i$ 的整函数满足 $|f(z)|\le C(1+|z|)^3e^{4|z|}$。写出所有可能的频率，并给出达到允许最高频率的函数。

</div>

<div data-mb-exercise="ch150-ex03">

若周期整函数 $g$ 在上半平面有界、下半平面至多按 $e^{5\pi y}$（$y$ 为到实轴的距离）增长，证明它可以写成关于 $e^{2\pi i\zeta}$ 的至多二次多项式。

</div>

<div data-mb-exercise="ch150-ex04">

设 $|a_n|\le e^{-4|n|^3}$。证明相应周期整函数满足 $\log^+ M_{\pm y}=O(1+y^{3/2})$，给出一个明确的指数常数。

</div>

<div data-mb-exercise="ch150-ex05">

取 $g(\zeta)=\sum_{n\ge1}e^{-e^n}e^{2\pi i n\zeta}$。证明这是无限频谱的整函数，其增长阶恰为 $1$，但不是有限指数型。

</div>

[本章习题解答](SOLUTIONS.md#第一百五十章)
