# 第四十九章　第二类完全椭圆积分与 Legendre 恒等式

第一类完全椭圆积分给一个倒平方根平均，第二类则给同一个平方根的平均。它们不是彼此无关的两个函数：对参数求导之后，会在同一类积分之间产生一阶关系。再将参数 $m$ 与互补参数 $1-m$ 配对，某些项的变化竟会完全相消，形成一个与参数无关的常数。证明这个关系不需要先知道任意边界处的复杂展开，只需要正确控制最后取极限的乘积。

## 49.1 两类积分的参数微分关系

仍用参数 $0<m<1$，记 $D(\theta)=1-m\sin^2\theta$，定义

$$
K(m)=\int_0^{\pi/2}D(\theta)^{-1/2}\,d\theta,\qquad
E(m)=\int_0^{\pi/2}D(\theta)^{1/2}\,d\theta.
$$

在 $m$ 的任意紧内区间上，$D$ 有统一正下界，所以可以在积分中按 $m$ 求导。首先

$$
E'(m)=-\tfrac12\int_0^{\pi/2}\frac{\sin^2\theta}{\sqrt D}\,d\theta
=\frac{E(m)-K(m)}{2m}.
$$

为了将 $K'(m)=\tfrac12\int\sin^2\theta D^{-3/2}\,d\theta$ 写回两类函数，考虑 $G(\theta)=\sin\theta\cos\theta/\sqrt D$。其两端均为零，且令 $s=\sin^2\theta$，

$$
G'(\theta)=\frac{1-2s+ms^2}{D^{3/2}}
=\frac{1-s}{\sqrt D}-\frac{(1-m)s}{D^{3/2}}.
$$

故积分得到 $\int(1-s)D^{-1/2}=(1-m)\int sD^{-3/2}$。结合 $E-(1-m)K=\int(D-(1-m))/\sqrt D=m\int (1-s)/\sqrt D$，得

$$
K'(m)=\frac{E(m)-(1-m)K(m)}{2m(1-m)}.
$$

两式中的导数均按参数 $m$ 取，而非模数 $\sqrt m$。

## 49.2 第一类的二阶方程

将上一节第二式写成 $E=2m(1-m)K'+(1-m)K$，再按 $m$ 求导并代入 $E'=(E-K)/(2m)$，整理可得

$$
m(1-m)K''+(1-2m)K'-\frac14K=0.
$$

这与 [第四十三章](43_zero_balanced_hypergeometric_log_and_transition.md) 中第一类椭圆积分的 Gauss 超几何表示相符。本章是从积分微分关系得出方程，不需要先用超几何函数的解析延拓。还要注意，方程在 $m=0,1$ 处退化；式子在开区间合法并不自动给端点处的所有导数。

## 49.3 互补参数的组合不随参数变化

为简化符号，写 $K=K(m),E=E(m),C=K(1-m),D=E(1-m)$。考虑

$$
L(m)=KD+EC-KC.
$$

按参数微分并分组，有 $L'=K'(D-C)+C'(E-K)+KD'+E'C$。使用上一节关系及互补参数的链式负号，第一组化为

$$
K'(D-C)+KD'
=\frac{(E-K)(D-C)}{2m(1-m)}.
$$

第二组则是

$$
C'(E-K)+E'C
=-\frac{(E-K)(D-C)}{2m(1-m)}.
$$

两者相消，故 $L(m)$ 是常数。为定出该常数，改写 $L=KD+(E-K)C$，令 $m\downarrow0$。直接由积分与支配收敛，$K,E\to\pi/2$，$D=E(1-m)\to\int_0^{\pi/2}\cos\theta\,d\theta=1$。

这里 $C=K(1-m)$ 会发散，不能直接将 $(E-K)C$ 中的第一因子写成零再乘无穷。实际在 $0<m\le1/2$ 时，

$$
|E-K|=m\int_0^{\pi/2}\frac{\sin^2\theta}{\sqrt{1-m\sin^2\theta}}\,d\theta=O(m),
\qquad
C\le\frac{\pi}{2\sqrt m}.
$$

故该乘积趋零，得到 Legendre 互补关系

$$
K(m)E(1-m)+E(m)K(1-m)-K(m)K(1-m)=\frac\pi2.
$$

这里的常数来自一个可靠的有限端点极限，不依赖于事先知道 $K$ 的完整对数发散展开。

## 49.4 对称参数给一个有用的数值交叉检查

当 $m=1/2$，两个互补参数相同，Legendre 关系给

$$
E(1/2)=\tfrac12 K(1/2)+\frac{\pi}{4K(1/2)}.
$$

因此在这个特定参数点，可先用 [Gauss 平均算法](48_complete_elliptic_integrals_and_gauss_agm.md) 精确夹住 $K$，再将它与第二类积分的独立计算交叉核对。若对不同的 $m$ (而不是互补或相同的这个参数) 随意套用上述简化式，就失去了 Legendre 关系中真正需要的配对。

## 49.5 习题

<div data-mb-exercise="ch49-ex01">

在 $m\downarrow0$ 时，用二项展开及 $\sin^2,\sin^4$ 的积分，分别求 $K(m),E(m)$ 至 $m^2$ 的系数，并核对 49.1 中 $E'$ 的第一项。

</div>

<div data-mb-exercise="ch49-ex02">

从 $G(\theta)=\sin\theta\cos\theta/\sqrt{1-m\sin^2\theta}$ 独立计算其导数，核对积分为零如何推出 $K'$ 公式。

</div>

<div data-mb-exercise="ch49-ex03">

由一阶微分关系逐步消去 $E$，验证 49.2 的二阶方程。指出计算中哪些分母要求参数在开区间内。

</div>

<div data-mb-exercise="ch49-ex04">

在 Legendre 关系的端点定常数步骤中，写出 $|E(m)-K(m)|\le C_0 m$ 与 $K(1-m)\le\pi/(2\sqrt m)$ 的一个明确证明，给出二者乘积趋零的量级。

</div>

<div data-mb-exercise="ch49-ex05">

令 $m=1/2$，由 Legendre 关系求 $E(1/2)$ 关于 $K(1/2)$ 的表达式。若程序分别计算两类积分，写出一个可以用来检查两输出相容性的实数代数残差。

</div>

[本章习题解答](SOLUTIONS.md#第四十九章)
