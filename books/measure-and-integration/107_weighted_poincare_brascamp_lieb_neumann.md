# 第一百零七章　加权 Neumann Poincaré 不等式与 Brascamp–Lieb 方差界

本章研究一维加权反射扩散的方差与梯度能量不等式。通过显式构造满足 Neumann 边界条件的加权 Poisson 解并证明 Bochner 型积分恒等式，推导 Brascamp–Lieb 方差界与正曲率条件下的 Poincaré 不等式。对于无凸性假设的势函数，利用密度的上下界和无权 Poincaré 不等式给出另一显式谱隙下界。

## 107.1 参考概率测度、方差及 Neumann 生成元

取 $I=[0,1]$，$V\in C^2(I)$，参考概率 $d\gamma(x)=r(x)dx$，其中 $r=Z^{-1}e^{-V}$，$Z=\int_0^1e^{-V(x)}dx$。因为区间紧，$r$ 具有严格正下界和有限上界。记 $f$ 的 $\gamma$ 均值 $\gamma(f)=\int f\,d\gamma$ 与方差
$$
\operatorname{Var}_\gamma(f)=\int (f-\gamma(f))^2d\gamma
=\min_{c\in\mathbb R}\int(f-c)^2d\gamma .
$$
本章先对实值 $C^1(I)$ 函数论证，再由稠密性推广到一阶 Sobolev 空间（权函数具有正下界及有限上界，因此加权范数与通常 $H^1$ 范数等价）。相应的加权扩散生成元是
$$
L\varphi=\varphi''-V'\varphi'=r^{-1}(r\varphi')'.
$$
设 $\varphi$ 足够光滑且 $\varphi'(0)=\varphi'(1)=0$。对 $C^1$ 测试函数 $f$ 由分部积分得
$$
\int f L\varphi\,d\gamma=-\int f'\varphi'\,d\gamma ,
$$
因为边界项 $[f r\varphi']_0^1$ 为零。因此 $-L$ 在 Neumann 边界条件下对应的二次型为 $\int|\varphi'|^2d\gamma$，常数函数在其核中。

## 107.2 显式加权 Poisson 解与积分恒等式

给定 $f\in C^1(I)$，令 $g=f-\gamma(f)$，$w$ 由公式
$$
w'(x)=\frac1{r(x)}\int_0^x g(t)r(t)dt,\qquad w(0)=0.
$$
由于密度严格正且 $r\in C^2$，故 $w$ 具有所需正则性（至少为 $C^3$）；端点有 $w'(0)=0$，而 $\int_0^1g\,d\gamma=0$ 可得 $w'(1)=0$。将上式乘以 $r$ 再微分得到 $Lw=g$。这是满足 Neumann 边界条件的 Poisson 方程，零均值为其相容条件，解中的加法常数由 $w(0)=0$ 固定。

计算 $(Lw)^2=(w''-V'w')^2$，平方积分中交叉项为
$$
-2\int_0^1V'w'w'' r\,dx=-\int_0^1V'(w'^2)'r\,dx.
$$
利用边界条件 $w'(0)=w'(1)=0$ 进行分部积分，得 $\int_0^1(V''r+V'r')w'^2dx$。而 $r'=-V'r$，故其等于 $\int_0^1(V''-V'^2)w'^2d\gamma$。合并平方展开的其余两项，
$$
\boxed{\int(Lw)^2d\gamma=\int(w'')^2d\gamma+\int V''(w')^2d\gamma.}
$$
该式为一维 Neumann 边界条件下的 Bochner 型积分恒等式，其成立不要求 $V''$ 非负；但若仅利用曲率项并舍去第一项以得到正的梯度能量下界，则需要相应的曲率正下界。

## 107.3 一维 Brascamp–Lieb 方差界

**定理。** 若 $V''(x)>0$ 在 $[0,1]$ 上成立，则对所有实值 $f\in H^1(0,1)$ 有
$$
\boxed{\operatorname{Var}_\gamma(f)\le\int_0^1\frac{(f')^2}{V''}\,d\gamma.}
$$
由于 $V''$ 连续且严格正，在紧区间上有严格正下界。若 $g=f-\gamma(f)=0$，结论成立。否则取上一节的 $w$，由 $Lw=g$ 及 Neumann 边界下的分部积分公式
$$
\operatorname{Var}_\gamma(f)=\int g^2d\gamma
=\int gLw\,d\gamma=-\int f'w'\,d\gamma.
$$
加权 Cauchy–Schwarz 不等式给出
$$
\operatorname{Var}_\gamma(f)\le
\left(\int(f')^2/V''\,d\gamma\right)^{1/2}
\left(\int V''(w')^2\,d\gamma\right)^{1/2}.
$$
由 Bochner 恒等式，$\int V''(w')^2d\gamma\le\int (Lw)^2d\gamma=\operatorname{Var}_\gamma(f)$。若方差非零，两边同除以方差的平方根并平方即得结论。特别若 $V''\ge\kappa>0$，则
$$
\operatorname{Var}_\gamma(f)\le\kappa^{-1}\int(f')^2d\gamma .
$$
利用 $C^1$（或光滑函数）在 $H^1(0,1)$ 中的稠密性，两式可推广至所有 $H^1$ 函数，因 $r,V''$ 及其逆权有界，方差与右端梯度积分均在相应范数下连续。

对有限区间上的非恒定 $f\in C^1(I)$，在上述严格正曲率条件下，第一条不等式为严格不等式：若取到等号，则 Bochner 恒等式中的 $\int(w'')^2d\gamma$ 必须为零，$w'$ 为常数，因两端为零可得 $w'=0$，于是 $g=Lw=0$，矛盾。上述严格不等式已在光滑函数类中证明，但尚不能直接得出 Poincaré 最佳常数严格小于 $1/\kappa$，因为比值的上确界未必能取到，仍需进一步的紧性及极值存在性论证。

## 107.4 无凸性假设的 Poincaré 不等式

不要求 $V''$ 具有正下界，也可利用参考密度的正下界及有限上界估计方差。记 $r_{\min}=\min r>0,\ r_{\max}=\max r<\infty$。无权 Neumann Poincaré 不等式在 $[0,1]$ 上给出
$$
\int_0^1(f-\overline f)^2dx\le\frac1{\pi^2}\int_0^1(f')^2dx,\qquad
\overline f=\int_0^1 f\,dx .
$$
对光滑函数记 $c_n=\sqrt2\int_0^1 f(x)\cos(n\pi x)dx$。由分部积分（端点的正弦值为零），$n\pi c_n=-\sqrt2\int_0^1 f'(x)\sin(n\pi x)dx$；对正弦正交归一系统应用 Bessel 不等式，得 $\sum_{n\ge1}(n\pi)^2 c_n^2\le\int_0^1(f')^2dx$。余弦 Parseval 恒等式给出左端方差为 $\sum_{n\ge1}c_n^2$，故所述无权估计成立，再由稠密性推广到 $H^1$。由加权方差的最小平方误差表达式，选无权均值作为比较常数，
$$
\begin{aligned}
\operatorname{Var}_\gamma(f)
&\le\int(f-\overline f)^2r\,dx
\le r_{\max}\int(f-\overline f)^2dx\\
&\le\frac{r_{\max}}{\pi^2}\int(f')^2dx
\le\frac{r_{\max}}{\pi^2 r_{\min}}\int(f')^2d\gamma .
\end{aligned}
$$
因为 $r_{\max}/r_{\min}=e^{\max V-\min V}$，故无论势函数是否凸，均有如下显式谱隙下界
$$
\boxed{\operatorname{Var}_\gamma(f)\le
\lambda_0^{-1}\int(f')^2d\gamma,\qquad
\lambda_0=\pi^2 e^{-\operatorname{osc}(V)}>0.}
$$
当 $V''\ge\kappa>0$ 时可取两种下界中较大的 $\max\{\kappa,\pi^2 e^{-\operatorname{osc}(V)}\}$ 作为谱隙下界。若 $V$ 常数，$\lambda_0=\pi^2$，取 $f(x)=\cos(\pi x)$ 即可达到等号，与余弦热流第一非零特征值相符。

若一个充分光滑的相对密度 $h_t$ 满足 $\partial_t h_t=Lh_t$、$h_t'$ 两端零、$\int h_t\,d\gamma=1$，则
$$
\frac{d}{dt}\int(h_t-1)^2d\gamma
=2\int(h_t-1)Lh_t\,d\gamma=-2\int(h_t')^2d\gamma .
$$
应用所得任一正的谱隙下界 $\lambda_0$，若从零时刻起具有所需正则性，则平方误差满足 $D(t)\le e^{-2\lambda_0t}D(0)$，其中 $D(t)=\int(h_t-1)^2d\gamma$；在仅有正时间光滑性时，相应地从正时间 $s$ 起得到因子 $e^{-2\lambda_0(t-s)}$。这是对充分光滑解的先验估计；下一章将从加权能量型构造相应的反射半群，并将结论推广到平方可积初始相对密度。

## 107.5 习题

<div data-mb-exercise="ch107-ex01">

构造满足 Neumann 边界条件的加权 Poisson 解 $Lw=f-\gamma(f)$，解释零均值相容条件的必要性。

</div>
<div data-mb-exercise="ch107-ex02">

证明加权 Bochner 积分恒等式，对交叉项进行分部积分并说明边界条件如何消去边界项。

</div>
<div data-mb-exercise="ch107-ex03">

证明一维 Brascamp–Lieb 方差界及 $V''\ge\kappa>0$ 时的 Poincaré 推论，说明为什么对非恒定光滑 $f$ 前一不等式严格。

</div>
<div data-mb-exercise="ch107-ex04">

由无权 Poincaré 不等式与 $r_{\min},r_{\max}$ 推导一般加权 Poincaré 界；当 $V$ 常数时核对锐性。

</div>
<div data-mb-exercise="ch107-ex05">

在光滑加权反射热流条件下，证明平方误差的耗散恒等式及指数衰减上界。若 $V(x)=\frac12x^2$，比较本章给出的两项谱隙下界。

</div>

[本章习题解答](SOLUTIONS.md#第一百零七章)
