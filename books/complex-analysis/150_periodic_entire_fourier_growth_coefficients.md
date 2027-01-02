# 第一百五十章 周期整函数的 Fourier 展开与增长理论

具有非零周期的整函数可通过指数商映射下降为穿孔平面上的全纯函数。本章以相应的 Laurent 展开建立周期整函数的全局 Fourier 级数，并将上下半平面的增长约束分别转化为负、正频率系数的衰减估计，进而刻画有限指数型及较高增长阶的周期整函数。

## 150.1 周期整函数的指数商表示与 Fourier 系数

设 $f$ 为整函数且有非零周期 $c\in\mathbb C\setminus\{0\}$，即 $f(z+c)=f(z)$。施以共形线性变换，令 $g(\zeta)=f(c\zeta)$，则 $g$ 以 $1$ 为周期。而指数映射 $w=e^{2\pi i\zeta}$ 的纤维正是整数平移轨道。因此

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

记 $M_y=\sup_{0\le x\le1}|g(x+iy)|$，由系数公式得 $|a_n|\le M_y e^{2\pi n y}$。故正频率系数的上界由下半平面的增长控制，而负频率系数由上半平面的增长控制。

具体地，对水平闭带 $y_1\le\operatorname{Im}\zeta\le y_2$，指数变量的模满足 $e^{-2\pi y_2}\le |w|\le e^{-2\pi y_1}$，构成穿孔平面内的紧圆环。Laurent 级数在该环带绝对一致收敛，故复合后也在整个水平带绝对一致收敛。计算 Laurent 系数时令 $w=e^{2\pi i(x+iy)}$，则 $dw=2\pi iw\,dx$，变量 $x$ 从 $0$ 至 $1$ 对应逆时针绕圆周一周，直接得到上述系数积分公式。

![图150-1](figures/150_exponential_period_quotient.svg)

图150-1　指数商映射 $w=e^{2\pi i\zeta}$ 将水平线 $\operatorname{Im}\zeta=y$ 映为半径 $e^{-2\pi y}$ 的圆周，实部增加一个周期恰逆时针绕行一周。取 $s=\log 2/(2\pi)$，高度 $s,0,-s$ 分别对应半径 $1/2,1,2$，圆半径采用准确比例。上半平面趋向穿孔 $w=0$；下半平面趋向无穷远，分别控制 Laurent 负频率与正频率系数。

## 150.2 指数型与有限频谱

**定理（双侧指数型分类）。** 设 $A_+,A_-\ge0$。若对所有 $y\ge0$ 有

$$
M_y\le C(1+y)^m e^{A_+y},\qquad M_{-y}\le C(1+y)^m e^{A_-y},
$$

其中 $C>0$、$m\ge0$，则 $a_n=0$ 除非

$$
-\frac{A_+}{2\pi}\le n\le\frac{A_-}{2\pi}.
$$

**证明。** 当 $n>A_-/(2\pi)$，取系数公式中的高度 $-y$，得到 $|a_n|\le C(1+y)^m e^{-(2\pi n-A_-)y}\to0$。当 $n<-A_+/(2\pi)$，取高度 $y$，得到同样的零系数结论。其余整数只有有限多个。反向若频谱有限且满足上述整数范围，分别对两侧估计每项的模，取 $C=\max(1,\sum_n|a_n|)$ 即可令 $m=0$。边界上等号的频率不必消失。

特别地，若 $f$ 在全平面满足 $|f(z)|\le C(1+|z|)^m e^{\tau |z|}$，则 $|c\zeta|=|c||\zeta|$。因 $0\le\operatorname{Re}\zeta\le1$ 时有 $|\zeta|\le1+|\operatorname{Im}\zeta|$，故可取 $A_+=A_-=\tau|c|$；因而有限指数型的周期整函数是指数变量的 Laurent 多项式。反之，有限 Fourier 级数具有全平面有限指数型。

更精确地，若非零 $g$ 具有有限频谱，其最小、最大频率整数分别为 $n_-$、$n_+$，则相应极端项支配两侧：

$$
g(x+iy)=a_{n_-}e^{2\pi i n_-(x+iy)}(1+O(e^{-2\pi y})),
\qquad y\to+\infty,
$$

其中余项关于所有 $x\in\mathbb R$ 一致。下半平面的相应渐近式由最大频率 $n_+$ 给出。因此最小非负全局指数型为 $2\pi\max(|n_-|,|n_+|)/|c|$。上界来自逐项估计；下界则沿直线 $z=\pm icy$ 利用相应极端项的渐近式得到。

若两个方向均为亚指数增长 $M_{\pm y}\le C e^{o(y)}$（即 $\log^+M_{\pm y}/y\to0$ 分别成立），系数公式蕴含所有非零频率的系数均为零，故 $g$ 为常数。

在有限频谱非零的情形，另一侧的相应精确式为
$$
g(x-iy)=a_{n_+}e^{2\pi i n_+(x-iy)}(1+O(e^{-2\pi y})),\qquad y\to+\infty.
$$
这是将最大（或最小）非零频率项提出所得的有限和；其余频率与该极端频率的整数差至少为一，从而余项关于实部一致为 $O(e^{-2\pi y})$。定义全局指数型为全部允许估计 $|f(z)|\le C(1+|z|)^m e^{\tau|z|}$ 中非负 $\tau$ 的下确界，则两方向中的最大增长率恰给出所述最小指数型，常函数对应零型。

## 150.3 增长估计与系数衰减的凸共轭关系

设 $\rho>1$、$A>0$，并有 $M_{\pm y}\le C e^{Ay^\rho}$。对任意 $n\ne0$ 取合适一侧的高度，由系数界，

$$
|a_n|\le C\inf_{y\ge0}\exp(Ay^\rho-2\pi|n|y).
$$

最优高度 $y_*=(2\pi |n|/(A\rho))^{1/(\rho-1)}$，所以

$$
|a_n|\le C\exp\left[-(\rho-1)A
\left(\frac{2\pi |n|}{A\rho}\right)^{\rho/(\rho-1)}\right].
$$

该系数衰减率由幂函数的凸共轭确定。

**反向命题。** 若数列满足 $|a_n|\le C e^{-b|n|^p}$，其中 $p>1$、$b>0$，则由这些系数组成的 Fourier 级数定义周期整函数，并满足

$$
M_{\pm y}\le C' \exp\left(B y^{p/(p-1)}\right)
$$

其中 $B,C'>0$ 只依赖所给常数。事实上，每项的模不超过 $C e^{-b|n|^p/2}\exp(-b|n|^p/2+2\pi |n|y)$；第二因子在 $t\ge0$ 上最大化函数 $-bt^p/2+2\pi ty$ 所得的值给出上界 $\exp(By^{p/(p-1)})$，而第一因子对整数求和收敛。由 Weierstrass 判别法，级数在各紧集上正规收敛。可见有限的较高增长阶并不蕴含有限频谱。

反向命题中的常数可以明确计算。对 $y>0$，最大化 $-bt^p/2+2\pi ty$ 的驻点为 $t_*=(4\pi y/(bp))^{1/(p-1)}$；其值为 $(p-1)b t_*^p/2$，由严格凹性是最大值。$y=0$ 时最大值为零，因此可取
$$
B=\frac{(p-1)b}{2}\left(\frac{4\pi}{bp}\right)^{p/(p-1)},\qquad
C'=C\sum_{n\in\mathbb Z}e^{-b|n|^p/2}.
$$
这也给出在任意固定紧集上的可求和一致主控列。

## 150.4 二阶周期整函数的例子

取

$$
g(\zeta)=\sum_{n\in\mathbb Z}e^{-n^2}e^{2\pi i n\zeta}.
$$

由上一节，所得函数为整函数且以 $1$ 为周期，其模的上界为 $C'e^{B|\operatorname{Im}\zeta|^2}$。为求准确的增长阶，考虑虚轴上的 $\zeta=-iy$，此处级数各项均为正实数，且

$$
-n^2+2\pi ny=\pi^2y^2-(n-\pi y)^2 .
$$

选择距离 $\pi y$ 最近的整数，得 $g(-iy)\ge e^{\pi^2y^2-1/4}$。另一方面，

$$
g(-iy)=e^{\pi^2y^2}\sum_{n\in\mathbb Z}e^{-(n-\pi y)^2}
\le C_0e^{\pi^2y^2},
$$

末式中的和关于平移参数一致有界：可将平移参数归约于 $[-1/2,1/2]$，并采用 $|n-a|\ge |n|-1/2$（$n\ne0$）估计。任意实部处，由三角不等式仍可得同一上界。故此周期整函数的增长阶为 $2$，二阶增长型为 $\pi^2$。这给出了有限阶、无限 Fourier 频谱的实例，并说明有限阶条件严格弱于线性指数型条件。

按整函数最大模 $M(r,g)=\max_{|\zeta|=r}|g(\zeta)|$ 定义阶与型时，由前述上下估计及 $|\operatorname{Im}\zeta|\le r$，取 $\zeta=-ir$ 得
$$
\pi^2r^2-\frac14\le \log M(r,g)\le \pi^2r^2+\log C_0.
$$
故 $\limsup_{r\to\infty} \frac{\log\log M(r,g)}{\log r}=2$、$\lim_{r\to\infty}r^{-2}\log M(r,g)=\pi^2$，严格给出所述二阶增长及其型。

## 习题

<div data-mb-exercise="ch150-ex01">

不使用 Laurent 系数公式，直接通过矩形积分说明 $\int_0^1 g(x+iy)e^{-2\pi i n(x+iy)}dx$ 与 $y$ 无关。

</div>

<div data-mb-exercise="ch150-ex02">

周期 $c=2i$ 的整函数满足 $|f(z)|\le C(1+|z|)^3e^{4|z|}$。写出所有可能的频率，并给出达到允许最高频率的函数。

</div>

<div data-mb-exercise="ch150-ex03">

若以 $1$ 为周期的整函数 $g$ 在上半平面有界、下半平面至多按 $e^{5\pi y}$（$y$ 为到实轴的距离）增长，证明它可以写成关于 $e^{2\pi i\zeta}$ 的至多二次多项式。

</div>

<div data-mb-exercise="ch150-ex04">

设 $|a_n|\le e^{-4|n|^3}$。证明相应周期整函数满足 $\log^+ M_{\pm y}=O(1+y^{3/2})$，给出一个明确的指数常数。

</div>

<div data-mb-exercise="ch150-ex05">

取 $g(\zeta)=\sum_{n\ge1}e^{-e^n}e^{2\pi i n\zeta}$。证明这是无限频谱的整函数，其增长阶恰为 $1$，但不是有限指数型。

</div>

[本章习题解答](SOLUTIONS.md#第一百五十章)
