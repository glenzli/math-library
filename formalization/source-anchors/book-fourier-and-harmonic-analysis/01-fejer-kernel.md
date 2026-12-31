# Fejér 核与实线 Fourier 变换

命题 #h-b239b2fd8ac70a21（Fejér 核的平方公式、归一化与尾界）：对整数 $n\ge0$，以 $F_n=(D_0+\cdots+D_n)/(n+1)$ 定义的核实值、偶且非负，等于 $|\sum_{r=0}^n e^{irt}|^2/(n+1)$。在归一化整周期上积分为 $1$。对 $0<\delta\le\pi$，在 $\delta\le|t|\le\pi$ 上的归一化积分介于 $0$ 与 $((n+1)\sin^2(\delta/2))^{-1}$ 之间。对 $2\pi$ 周期、在基本区间 Riemann 可积的复值函数，$\sigma_nf=f*F_n$，且 $\sigma_nf$ 的频率 $k$ 为 $|k|\le n$ 时的 $(1-|k|/(n+1))\widehat f(k)$；其余频率为零。

习题 #h-3755d5b1e43742ae（单频输入的 Fejér 平均和一致误差）：对 $m\in\mathbb Z$、$n\ge0$，令 $f_m(x)=e^{imx}$。求 $\sigma_n f_m$ 和全实轴上的一致误差，分别处理 $n<|m|$ 与 $n\ge|m|$，并说明 $m=0$ 的情形。

解答 #h-1ffe7a7a9ce0698e（对应 @h-3755d5b1e43742ae）：整周期正交给出 $\widehat{f_m}(k)=\mathbf{1}_{k=m}$。若 $n<|m|$，平均为零且误差上确界为 $1$。若 $n\ge|m|$，平均为 $(1-|m|/(n+1))e^{imx}$，误差上确界为 $|m|/(n+1)$。零频时函数和平均都恒为 $1$，误差为零。

定理 #h-fae252860c72ce73（实线的 Riemann–Lebesgue 引理）：若 $f\in L^1(\mathbb R;\mathbb C)$，则 $\int_{\mathbb R} f(x)e^{-2\pi i x\xi}\,dx\to0$ 当 $|\xi|\to\infty$。
