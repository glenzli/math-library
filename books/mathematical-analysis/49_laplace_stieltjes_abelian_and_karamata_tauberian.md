# 第四十九章　Laplace–Stieltjes 变换与 Karamata 型 Tauber 定理

Laplace–Stieltjes 变换以指数核对测度积分，建立累积测度的渐近增长与变换的小参数渐近行为之间的联系。本章证明正则变动条件下的 Abel 型定理和正测度情形的 Karamata 型 Tauber 定理，并说明测度正性在反向推论中的重要作用。

## 49.1　累积测度的 Abel 型定理

设 $\mu$ 为 $[0,\infty)$ 上局部有限的正 Borel 测度（故在每个 $[0,R]$ 上有限），$U(x)=\mu([0,x])$，并假定
$$
                 Z(s)=\int_{[0,\infty)} e^{-st}\,d\mu(t)
$$
对每个 $s>0$ 有限。对 $x>0$，用 $e^{-t/x}=\int_{t/x}^\infty e^{-v}\,dv$ 及 Tonelli 定理，得到
$$
                        Z(1/x)=\int_0^\infty e^{-v}U(xv)\,dv .
 \tag{49.1}
$$
该恒等式由非负积分交换得到，适用于测度在零点具有原子的情形。

**定理 49.1（Abel 型定理）。** 若 $U$ 最终为正且正则变动，指数为 $\rho\ge0$，则
$$
                       Z(1/x)\sim \Gamma(\rho+1)U(x).
 \tag{49.2}
$$

**证明。** 将式（49.1）除以 $U(x)$。因 $U$ 非降且最终为正，取足够大的 $x_0$ 使之在该点为正。对固定 $v>0$，积分核中的尺度比趋于 $v^\rho$。用 [上一章](48_regular_variation_dyadic_bounds_and_karamata_integrals.md) 的二进尺度界，将积分核在 $xv<x_0$ 处延为零，在其余部分，在 $0<v\le1$ 时可用 $C v^{\rho-\varepsilon}$ 支配，在 $v\ge1$ 时可用 $C e^{-v}v^{\rho+\varepsilon}$ 支配。选 $0<\varepsilon<\rho+1$，这些界可积。对其余 $0\le v<x_0/x$ 部分因 $U(xv)\le U(x_0)$，相应积分至多为 $x_0U(x_0)/(xU(x))\to0$（$U(x)\ge U(x_0)>0$）。由支配收敛定理，极限为 $\int_0^\infty e^{-v}v^\rho dv=\Gamma(\rho+1)$。

## 49.2　正测度的 Karamata 型 Tauber 定理

**定理 49.2（正测度的 Karamata 型 Tauber 定理）。** 设 $\rho\ge0$，$L$ 最终为正且慢变，$A>0$。若
$$
               Z(s)\sim A s^{-\rho}L(1/s) \quad(s\downarrow0),
 \tag{49.3}
$$
则
$$
                    U(x)\sim\frac{A}{\Gamma(\rho+1)}x^\rho L(x).
 \tag{49.4}
$$

**证明。** 记 $V(x)=x^\rho L(x)$。对使 $V(x)>0$ 的充分大的 $x$，将测度按 $t\mapsto t/x$ 推前并除以 $V(x)$，得到测度 $\eta_x$（即 $\eta_x(B)=\mu(xB)/V(x)$）（故 $\eta_x([0,1])=U(x)/V(x)$）。再将测度乘以权 $e^{-t}$，通过 $y=e^{-t}$ 推前至 $[0,1]$ 上，得到有限正测度 $\sigma_x$，其总质量为 $Z(1/x)/V(x)<\infty$。对整数 $k\ge0$，
$$
 \int_{[0,1]}y^k\,d\sigma_x(y)
  =\int_{[0,\infty)}e^{-(k+1)t}\,d\eta_x(t)
  =\frac{Z((k+1)/x)}{V(x)}
  \longrightarrow \frac{A}{(k+1)^\rho}.
 \tag{49.5}
$$
最后一个极限使用慢变性 $L(x/(k+1))/L(x)\to1$。$k=0$ 已经保证总质量趋于 $A$，所以这族有限测度的总质量一致有界（只需考虑充分大的 $x$）。

首先确定具有上述极限矩的候选正测度。若 $\rho>0$，令 $\eta$ 在 $t>0$ 上有密度（零点无原子） $A t^{\rho-1}/\Gamma(\rho)$；若 $\rho=0$，令 $\eta=A\delta_0$。对于 $\rho>0$，用 Gamma 积分并取变量 $u=(k+1)t$；对于 $\rho=0$，直接计算零点原子的贡献。两种情形都满足
$$
                   \int_{[0,\infty)}e^{-(k+1)t}\,d\eta(t)
                      =\frac{A}{(k+1)^\rho}.
$$
将 $e^{-t}d\eta(t)$ 同样推前至 $y=e^{-t}$，得到 $\sigma$。由式（49.5），$\sigma_x$ 对每个多项式的积分趋于 $\sigma$ 的相应积分。由《逼近论》第一章定理1.9（魏尔斯特拉斯多项式逼近定理），任一实值连续函数 $\varphi$ 在 $[0,1]$ 上可由多项式 $P$ 一致逼近。若 $\|\varphi-P\|_\infty\le\varepsilon$，则由三角不等式与多项式积分收敛性，$\limsup_{x\to\infty}|\int\varphi\,d\sigma_x-\int\varphi\,d\sigma|$ 至多为 $\varepsilon\limsup_{x\to\infty}(\sigma_x([0,1])+\sigma([0,1]))=2A\varepsilon$。令 $\varepsilon\downarrow0$ 即得全部连续测试积分收敛。

以下恢复原来的累积测度。设 $c=e^{-1}$，则
$$
 \frac{U(x)}{V(x)}
     =\int_{[0,1]}\frac{\mathbf1_{[c,1]}(y)}{y}\,d\sigma_x(y),
 \tag{49.6}
$$
在 $y=0$ 处定义为零。该函数有界，且仅在 $c$ 处不连续；$\sigma$ 在 $c$ 无原子，因为对应于 $\eta$ 的 $t=1$。取 $0<\delta<\min(c,1-c)$。令连续函数 $\ell_\delta$ 在 $[0,c]$ 为零、在 $[c,c+\delta]$ 线性增至一且此后为一；令 $u_\delta$ 在 $[0,c-\delta]$ 为零、在 $[c-\delta,c]$ 线性增至一且此后为一。两者满足 $\ell_\delta\le\mathbf1_{[c,1]}\le u_\delta$。乘以正连续函数 $1/\max(c,y)$ 并对正测度积分，应用连续测试收敛。两界对 $\sigma$ 的积分差不超过 $\sigma([c-\delta,c+\delta])/c\to0$，因为 $\sigma(\{c\})=0$。所以式（49.6）右端趋于相应函数对 $\sigma$ 的积分。由推前测度的定义，得到 $\eta([0,1])$。若 $\rho>0$，这等于 $A/(\rho\Gamma(\rho))=A/\Gamma(\rho+1)$；若 $\rho=0$，这等于 $A=A/\Gamma(1)$。从而得到式（49.4）。

## 49.3　测度正性的必要作用

两个方向的渐近常数互为倒数：若累积测度渐近等价于 $C x^\rho L(x)$，变换渐近等价于 $C\Gamma(\rho+1)s^{-\rho}L(1/s)$。但反向定理不可在无附加条件时直接推广至符号测度。证明中利用正测度的总质量控制测试函数的一致逼近误差；对于带符号测度，总质量的有界性不能保证总变差有界。习题 49.4 给出反例，其中与累积测度主阶同量级的振荡在变换的小参数首项中消失。

## 习题

<div data-mb-exercise="ch49-ex01">

**习题 49.1（幂次测度的 Gamma 常数）。** 若 $\rho>0$，令 $d\mu(t)=C\rho\,t^{\rho-1}dt$、$C>0$。直接计算 $U(x)$ 和 $Z(s)$，同时核验式（49.2）、（49.4）的常数。

</div>

<div data-mb-exercise="ch49-ex02">

**习题 49.2（整数点测度）。** 对 $\mu=\sum_{n\ge1}\delta_n$，算 $Z(s)$ 的小参数首项，再由定理 49.2 求 $U(x)$ 的渐近等价式。与直接数整数点的结果比较。

</div>

<div data-mb-exercise="ch49-ex03">

**习题 49.3（调和级数测度）。** 改用 $\mu=\sum_{n\ge1}n^{-1}\delta_n$。利用对数级数算出 $Z(s)$，应用 $\rho=0$ 的反向定理得到 $U(x)$ 的首项。这里 $\rho=0$ 是否意味着总质量有限？

</div>

<div data-mb-exercise="ch49-ex04">

**习题 49.4（符号测度的反例）。** 令 $U(t)=t(1+\sin t)$、$t\ge0$，令 $d\mu=U'(t)\,dt$（局部有限的符号测度）。对 $s>0$ 计算 $Z(s)$，检查它是否有 $1/s$ 首项。再检查 $U(t)/t$ 的极限，由此说明定理 49.2 的正测度条件不能删去。

</div>

<div data-mb-exercise="ch49-ex05">

**习题 49.5（慢变因子的变换渐近式）。** 假设正测度的累计质量满足 $U(x)\sim C x^2(\log x)^\beta$，其中 $C>0$、$\beta\in\mathbb R$。求 $Z(s)$ 的小参数首项。反过来，若 $Z(s)\sim6s^{-2}(\log(1/s))^\beta$，则 $U(x)$ 的首项是什么？

</div>

[本章习题解答](SOLUTIONS.md#第四十九章)
