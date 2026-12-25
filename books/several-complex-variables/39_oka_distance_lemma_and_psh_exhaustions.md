# 第三十九章　离边界的距离，为什么要先取负对数

同一条解析圆盘的边缘有时离域外较近，有时较远。若给每处加上同样半径的扰动，就只能使用最小的距离。复分析提供另一种做法：把半径写成非零全纯函数的模，让它在边缘按位置改变，而它在中心的模恰由边缘的几何平均控制。这样就能把边界距离变成一种可直接计算的拟凸性量。

## 39.1　用全纯指数实现一份边缘半径

给定连续实值函数 $\ell(\theta)$，$2\pi$ 周期，对任意 $\varepsilon>0$ 可找到实三角多项式 $v(\theta)$ 使
$$
    \ell(\theta)-3\varepsilon<v(\theta)<\ell(\theta)-\varepsilon .
\tag{39.1}
$$
为看清近似只用到连续性，可以令
$$
 K_N(\theta)=\frac1N\left|\sum_{j=0}^{N-1}e^{ij\theta}\right|^2 .
$$
$K_N\ge0$，按 $\mathrm d\theta/(2\pi)$ 积分为一（积分消去了交叉项），且对 $0<\eta\le|\theta|\le\pi$，等比和公式给 $K_N(\theta)\le 4/(N(2\sin(\eta/2))^2)$。因此卷积 $K_N*\ell$ 是实三角多项式，且一致趋于 $\ell$：把积分分成 $|\theta|<\eta$ 与其余部分，前一段的误差由 $\ell$ 的一致连续性控制，后一段由 $K_N$ 在该处的统一衰减和 $2\|\ell\|_\infty$ 控制。选 $N$ 使误差严格小于 $\varepsilon$，再减 $2\varepsilon$ 即得 (39.1)。

设 $v(\theta)=c+\sum_{j=1}^M(A_j\cos(j\theta)+B_j\sin(j\theta))$。对全纯多项式
$$
 b(\zeta)=c+\sum_{j=1}^M(A_j-iB_j)\zeta^j
$$
有 $\Re b(e^{i\theta})=v(\theta)$，且 $\Re b(0)=c$ 等于 $v$ 的圆周平均。因此 $a=e^b$ 处处非零，在边缘上 $|a(e^{i\theta})|=e^{v(\theta)}$，而 $|a(0)|=e^c$。有限三角级数使这里的全纯函数在闭圆盘上也连续，无须假定对任意连续边缘值取调和共轭后仍连续到边界。

## 39.2　Oka 距离引理

令 $D\subsetneq\mathbb C^n$ 为真子域，$n\ge1$，沿用[第三十六章](36_cauchy_margins_of_holomorphic_hulls.md)的 $d_D(z)=\operatorname{dist}_\infty(z,\mathbb C^n\setminus D)$。

**定理 39.1（Oka 距离引理）。** 若 $D$ 满足[第三十八章](38_continuity_principle_for_analytic_discs.md)的解析圆盘连续性原理，则 $u=-\log d_D$ 连续且 psh。更具体地，对任一闭圆盘上连续、内点全纯且整盘落在 $D$ 内的 $\gamma$，都有
$$
 \log d_D(\gamma(0))
       \ \ge\ \frac1{2\pi}\int_0^{2\pi}\log d_D(\gamma(e^{i\theta}))
                        \,\mathrm d\theta.
\tag{39.2}
$$

**证明。** $d_D$ 连续且正，且因为域是真子集而处处有限。于是令 $\ell(\theta)=\log d_D(\gamma(e^{i\theta}))$，并用 39.1 节选 $a=e^b$。给定任意 $\xi\in\mathbb C^n$ 满足 $\|\xi\|_\infty<1$，考虑
$$
 \Gamma_t(\zeta)=\gamma(\zeta)+t a(\zeta)\xi,\qquad 0\le t\le1.
$$
初始整盘在 $D$。在边缘上，由 (39.1) 得
$$
 \|t a(e^{i\theta})\xi\|_\infty
     <d_D(\gamma(e^{i\theta})),
$$
故边缘对每个 $t$ 都留在 $D$；圆盘族连续，满足连续性原理的条件。于是 $\gamma(0)+a(0)\xi$ 对每个这样的 $\xi$ 都属于 $D$。这是以 $\gamma(0)$ 为心、半径 $|a(0)|$ 的整个开多圆盘，故 $d_D(\gamma(0))\ge|a(0)|$。取对数得到下界
$$
 \log d_D(\gamma(0))\ge \Re b(0)
     =\frac1{2\pi}\int_0^{2\pi}v(\theta)\,\mathrm d\theta .
$$
再令 $\varepsilon\downarrow0$，由 (39.1) 得 (39.2)。取其中的仿射圆盘并变号，就是连续 psh 函数 $u$ 定义所需的次平均不等式。$\square$

## 39.3　边界与无穷远分别控制

对于真子域，设
$$
 \psi(z)=\max\{-\log d_D(z),\ \log(1+\|z\|_2^2)\}.
\tag{39.3}
$$
若 $D$ 满足连续性原理，则第一项连续且 psh，第二项是第七章例 7.3 的光滑 psh 函数。两连续 psh 函数的最大值仍 psh：在任意仿射圆盘的中心选达到最大值的那一项，用它的次平均不等式，再把边缘的被积函数增大为两项的最大值即可。若 $\psi(z)\le c$，则 $d_D(z)\ge e^{-c}$，同时 $\|z\|_2^2\le e^c-1$。前者避免趋近补集，后者避免往无穷远走。于是闭次水平集在环境中闭且有界，且不碰补集，确为 $D$ 内紧集。若 $D=\mathbb C^n$，直接取第二项就是穷竭。

因此连续性原理与连续 psh 穷竭互相推出，反向是第三十八章用次水平集的证明。由第三十七章，任意全纯域也满足连续性原理，继而是拟凸的。至于反过来由 psh 穷竭构造全局全纯函数，从而证明所有拟凸域全纯凸，是 Levi 问题的另一个方向；本章的圆盘论证并未提供这一方向。

## 习题

<div data-mb-exercise="ch39-ex01">

**练习 39.1。** 对各半径为 $a_j>0$ 的多圆盘 $\prod_{j=1}^n\{|z_j|<a_j\}$，计算 $d_D(z)$，写出 $-\log d_D(z)$ 的最大值形式。直接用次平均不等式验证它 psh，提示：$x\mapsto-\log(a_j-x)$ 对 $0\le x<a_j$ 递增且凸。

</div>

<div data-mb-exercise="ch39-ex02">

**练习 39.2。** 在 $D=\mathbb C\setminus\{0\}$ 上，单用 $-\log d_D$ 为什么不是穷竭？写出 (39.3) 在此例中的闭次水平集，说明它为何是域内紧集（可以为空）。

</div>

<div data-mb-exercise="ch39-ex03">

**练习 39.3。** 在去心双圆盘 $D=\{0<\|(z,w)\|_\infty<1\}$ 中，取 $0<b<a<1/2$，$\gamma(\zeta)=(a\zeta,b)$。计算 $-\log d_D$ 在盘心和边缘的值，检验次平均不等式是否成立。

</div>

<div data-mb-exercise="ch39-ex04">

**练习 39.4。** 若 $v(\theta)=c+A\cos\theta+B\sin(2\theta)$，写出 39.1 节所造的 $a$，核对它在边缘的模与盘心的模。若要求边缘半径处处再乘 $e^{-s}$，$s>0$，盘心半径如何变化？

</div>

<div data-mb-exercise="ch39-ex05">

**练习 39.5。** 对真子域，记 $d_2$ 为到补集的欧氏距离。求 $-\log d_D$ 与 $-\log d_2$ 之差的统一界。证明在定理 39.1 的假设下，$-\log d_2$ 也 psh；不要从差值有界直接推断次调和性。

</div>

[本章习题解答](SOLUTIONS.md#第三十九章)
