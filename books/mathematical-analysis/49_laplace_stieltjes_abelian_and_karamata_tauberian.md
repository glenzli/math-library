# 第四十九章　Laplace 尾部与累积质量：什么时候能从变换反推原来的增长

一个不在任何有限范围内耗尽的正测度，可以用 $e^{-st}$ 压低远处的质量，使积分在每个 $s>0$ 时仍然有限。当 $s$ 变小，变换便开始看见越来越大的尺度。正则变动给出从累积质量到小参数变换的正向公式。本章还证明反方向：在正测度条件下，足够多的缩放读数可排除局部振荡，从而还原原来累积质量的首项。

## 49.1 从累积质量读小参数的 Laplace 变换

设 $\mu$ 为 $[0,\infty)$ 上局部有限的正 Borel 测度，$U(x)=\mu([0,x])$，并假定
$$
                 Z(s)=\int_{[0,\infty)} e^{-st}\,d\mu(t)
$$
对每个 $s>0$ 有限。对 $x>0$，用 $e^{-t/x}=\int_{t/x}^\infty e^{-v}\,dv$ 及 Tonelli 定理，得到
$$
                        Z(1/x)=\int_0^\infty e^{-v}U(xv)\,dv .
 \tag{49.1}
$$
公式从非负积分交换直接得到，因此不会漏掉集中在零点的质量。

**定理 49.1（Abel 方向）。** 若 $U$ 最终为正且正则变动，指数为 $\rho\ge0$，则
$$
                       Z(1/x)\sim \Gamma(\rho+1)U(x).
 \tag{49.2}
$$

**证明。** 将式（49.1）除以 $U(x)$。对固定 $v>0$，核内的比值趋于 $v^\rho$。用 [上一章](48_regular_variation_dyadic_bounds_and_karamata_integrals.md) 的二进尺度界，在 $xv\ge x_0$ 的部分，靠近零可用 $C v^{\rho-\varepsilon}$ 支配，远处可用 $C e^{-v}v^{\rho+\varepsilon}$ 支配。选 $\varepsilon<\rho+1$，这些界可积。其余 $0\le v<x_0/x$ 部分因 $U(xv)\le U(x_0)$，贡献至多 $x_0U(x_0)/(xU(x))\to0$。所以极限为 $\int_0^\infty e^{-v}v^\rho dv=\Gamma(\rho+1)$。

## 49.2 反方向：缩放后的每个整数时刻都给一个矩

**定理 49.2（正测度的 Karamata 型 Tauber 方向）。** 设 $\rho\ge0$，$L$ 最终为正且慢变，$A>0$。若
$$
               Z(s)\sim A s^{-\rho}L(1/s) \quad(s\downarrow0),
 \tag{49.3}
$$
则
$$
                    U(x)\sim\frac{A}{\Gamma(\rho+1)}x^\rho L(x).
 \tag{49.4}
$$

**证明。** 记 $V(x)=x^\rho L(x)$。将测度按 $t\mapsto t/x$ 缩放并除以 $V(x)$，得到测度 $\eta_x$（故 $\eta_x([0,1])=U(x)/V(x)$）。再乘 $e^{-t}$ 并用 $y=e^{-t}$ 推到 $[0,1]$ 上，得到有限正测度 $\sigma_x$。对整数 $k\ge0$，
$$
 \int_{[0,1]}y^k\,d\sigma_x(y)
  =\int_{[0,\infty)}e^{-(k+1)t}\,d\eta_x(t)
  =\frac{Z((k+1)/x)}{V(x)}
  \longrightarrow \frac{A}{(k+1)^\rho}.
 \tag{49.5}
$$
最后一步使用慢变性 $L(x/(k+1))/L(x)\to1$。$k=0$ 已经保证总质量趋于 $A$，所以这列有限测度的总质量统一受控（只需考虑充分大的 $x$）。

先辨认这些极限矩来自哪份正测度。若 $\rho>0$，令 $\eta$ 在 $t\ge0$ 上有密度 $A t^{\rho-1}/\Gamma(\rho)$；若 $\rho=0$，令 $\eta=A\delta_0$。两种情形都满足
$$
                   \int_{[0,\infty)}e^{-(k+1)t}\,d\eta(t)
                      =\frac{A}{(k+1)^\rho}.
$$
将 $e^{-t}d\eta(t)$ 同样推到 $y=e^{-t}$，得到 $\sigma$。由式（49.5），$\sigma_x$ 对每个多项式的积分趋于 $\sigma$ 的相应积分。任一连续函数在 $[0,1]$ 上可被多项式一致逼近，而测度总质量有界，所以连续测试也全部收敛。

最后才取回原来的累计区间。设 $c=e^{-1}$，则
$$
 \frac{U(x)}{V(x)}
     =\int_{[0,1]}\frac{\mathbf1_{[c,1]}(y)}{y}\,d\sigma_x(y),
 \tag{49.6}
$$
在 $y=0$ 处补零。该函数有界，且只在 $c$ 处跳跃；$\sigma$ 在 $c$ 无原子，因为对应于 $\eta$ 的 $t=1$。乘连续的 $1/\max(c,y)$，用两个连续斜坡在 $c$ 两边夹住指标函数，再让斜坡宽度趋零，式（49.6）就趋于对 $\sigma$ 的同一积分。把缩放变量换回去，得到 $\eta([0,1])$。若 $\rho>0$，这等于 $A/(\rho\Gamma(\rho))=A/\Gamma(\rho+1)$；若 $\rho=0$，这等于 $A=A/\Gamma(1)$。从而得到式（49.4）。

## 49.3 为什么反方向需要正性

两个方向的常数互为倒数：质量若约为 $C x^\rho L(x)$，变换首项是 $C\Gamma(\rho+1)s^{-\rho}L(1/s)$。但反方向不能不加假设地用于带符号的增量。证明里控制近似误差时，用了正测度下「函数近似误差乘总质量」的上界；对于带符号测度，净质量可能很小，却不能控制总变差。第 4 题给出完整反例：累积函数中一个与主项同量级的正负振荡，会在 Laplace 变换中几乎完全抵消。

## 习题

<div data-mb-exercise="ch49-ex01">

**49.1** 若 $\rho>0$，令 $d\mu(t)=C\rho\,t^{\rho-1}dt$、$C>0$。直接计算 $U(x)$ 和 $Z(s)$，同时核验式（49.2）、（49.4）的常数。

</div>

<div data-mb-exercise="ch49-ex02">

**49.2** 对 $\mu=\sum_{n\ge1}\delta_n$，算 $Z(s)$ 的小参数首项，再由定理 49.2 得 $U(x)$ 的首项。与直接数整数点的结果比较。

</div>

<div data-mb-exercise="ch49-ex03">

**49.3** 改用 $\mu=\sum_{n\ge1}n^{-1}\delta_n$。利用对数级数算出 $Z(s)$，用 $\rho=0$ 的反演得到 $U(x)$ 的首项。这里 $\rho=0$ 是否意味着总质量有限？

</div>

<div data-mb-exercise="ch49-ex04">

**49.4** 令 $U(t)=t(1+\sin t)$、$t\ge0$，令 $d\mu=U'(t)\,dt$（有符号）。对 $s>0$ 计算 $Z(s)$，检查它是否有 $1/s$ 首项。再检查 $U(t)/t$ 的极限，由此说明定理 49.2 的正测度条件不能删去。

</div>

<div data-mb-exercise="ch49-ex05">

**49.5** 假设正测度的累计质量满足 $U(x)\sim C x^2(\log x)^\beta$，其中 $C>0$、$\beta\in\mathbb R$。求 $Z(s)$ 的小参数首项。反过来，若 $Z(s)\sim6s^{-2}(\log(1/s))^\beta$，则 $U(x)$ 的首项是什么？

</div>

[本章习题解答](SOLUTIONS.md#第四十九章)
