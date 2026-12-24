# 第一百零七章 加权 Neumann Poincaré、不等式的曲率证书与 Brascamp–Lieb 界

前两章研究了零势能反射热流，借余弦谱得到了精确的平方误差衰减率。对于一般连续势能，余弦函数不再是正确的本征函数，但参考概率本身的几何仍可以通过方差与梯度能量的关系控制长期衰减。本章回到一维加权反射扩散，直接构造具有零端点导数的 Poisson 解，推导一个加权积分恒等式，由此证明带局部曲率的 Brascamp–Lieb 方差上界，也给出不要求凸势能时的明确替代 Poincaré 常数。

## 107.1 参考密度、方差与反射算子

取 $I=[0,1]$，$V\in C^2(I)$，参考概率 $d\gamma(x)=r(x)dx$，其中 $r=Z^{-1}e^{-V}$，$Z=\int_0^1e^{-V(x)}dx$。因为区间紧，$r$ 具有严格正下界和有限上界。记 $f$ 的 $\gamma$ 均值 $\gamma(f)=\int f\,d\gamma$ 与方差
$$
\operatorname{Var}_\gamma(f)=\int (f-\gamma(f))^2d\gamma
=\min_{c\in\mathbb R}\int(f-c)^2d\gamma .
$$
本章先对实值 $C^1$ 函数证明，再通过稠密性延续到一阶弱导数平方可积空间（有限正权与通常 $H^1$ 范数等价）。相应的加权扩散生成元是
$$
L\varphi=\varphi''-V'\varphi'=r^{-1}(r\varphi')'.
$$
当 $\varphi$ 足够光滑且 $\varphi'(0)=\varphi'(1)=0$，对 $C^1$ 测试 $f$ 分部积分给
$$
\int f L\varphi\,d\gamma=-\int f'\varphi'\,d\gamma ,
$$
因为边界项 $[f r\varphi']_0^1$ 为零。因此 $-L$ 在 Neumann 边界条件下对应非负二次型 $\int|\varphi'|^2d\gamma$，常数函数在其核中。

## 107.2 显式加权 Poisson 解与积分恒等式

给定 $f\in C^1(I)$，令 $g=f-\gamma(f)$，$w$ 由公式
$$
w'(x)=\frac1{r(x)}\int_0^x g(t)r(t)dt,\qquad w(0)=0.
$$
密度正且 $r\in C^2$，故 $w$ 足够光滑（至少 $C^3$）；端点有 $w'(0)=0$，而 $\int_0^1g\,d\gamma=0$ 给 $w'(1)=0$。将公式乘 $r$ 并微分即 $Lw=g$。这是以平均为零为相容条件的反射 Poisson 方程，解的加常数自由度由 $w(0)=0$ 固定。

计算 $(Lw)^2=(w''-V'w')^2$，平方积分中交叉项为
$$
-2\int_0^1V'w'w'' r\,dx=-\int_0^1V'(w'^2)'r\,dx.
$$
使用边界 $w'=0$ 进行分部积分，得 $\int_0^1(V''r+V'r')w'^2dx$。而 $r'=-V'r$，所以等于 $\int_0^1(V''-V'^2)w'^2d\gamma$。合并平方展开的另两项，
$$
\boxed{\int(Lw)^2d\gamma=\int(w'')^2d\gamma+\int V''(w')^2d\gamma.}
$$
这是一维反射边界的 Bochner 型积分恒等式。它没有假设 $V''$ 非负；但为了从中直接丢去第一项并控制梯度能量，必须对曲率项使用适当符号条件。

## 107.3 一维 Brascamp–Lieb 方差界

**定理。** 若 $V''(x)>0$ 在 $[0,1]$ 上成立，则
$$
\boxed{\operatorname{Var}_\gamma(f)\le\int_0^1\frac{(f')^2}{V''}\,d\gamma.}
$$
由于 $V''$ 连续正，在紧区间上有严格正下界。若 $g=f-\gamma(f)=0$，结论显然。否则取上一节的 $w$，由 $Lw=g$、Neumann 分部积分
$$
\operatorname{Var}_\gamma(f)=\int g^2d\gamma
=\int gLw\,d\gamma=-\int f'w'\,d\gamma.
$$
加权 Cauchy–Schwarz 给
$$
\operatorname{Var}_\gamma(f)\le
\left(\int(f')^2/V''\,d\gamma\right)^{1/2}
\left(\int V''(w')^2\,d\gamma\right)^{1/2}.
$$
由 Bochner 恒等式，$\int V''(w')^2d\gamma\le\int (Lw)^2d\gamma=\operatorname{Var}_\gamma(f)$。对非零方差约去其平方根再平方，即证定理。特别若 $V''\ge\kappa>0$，则
$$
\operatorname{Var}_\gamma(f)\le\kappa^{-1}\int(f')^2d\gamma .
$$
两式通过取 $C^1$（可用光滑函数）在 $H^1(0,1)$ 的逼近延续到所有 $H^1$ 函数，因 $r,V''$ 及其逆权有界，方差与右端梯度积分均在相应范数下连续。

注意对有限区间上的非恒定 $f$，在上述严格正曲率条件下，第一条不等式甚至严格：若取到等号，则 Bochner 恒等式中的 $\int(w'')^2d\gamma$ 必须零，$w'$ 恒为常数，因两端为零又使 $w'=0$，于是 $g=Lw=0$，矛盾。该结论先在光滑类有效；它并不自动证明 Poincaré 最佳常数严格小于 $1/\kappa$，因为序列可能无限逼近该值，进一步的紧性与极值存在性需另证。

## 107.4 不要求凸势能的可计算 Poincaré 界

即使 $V''$ 非正，仍可利用参考密度正且有界获得方差控制。记 $r_{\min}=\min r>0,\ r_{\max}=\max r<\infty$。无权 Neumann Poincaré 不等式在 $[0,1]$ 上给
$$
\int_0^1(f-\overline f)^2dx\le\frac1{\pi^2}\int_0^1(f')^2dx,\qquad
\overline f=\int_0^1 f\,dx .
$$
例如对光滑函数用余弦系列及 Parseval 即可证明（可参考第105、106章所用的余弦基；积分分部给正弦系数的梯度估计），再由稠密性推广到 $H^1$。由加权方差对常数的最小性质，选无权均值作为比较常数，
$$
\begin{aligned}
\operatorname{Var}_\gamma(f)
&\le\int(f-\overline f)^2r\,dx
\le r_{\max}\int(f-\overline f)^2dx\\
&\le\frac{r_{\max}}{\pi^2}\int(f')^2dx
\le\frac{r_{\max}}{\pi^2 r_{\min}}\int(f')^2d\gamma .
\end{aligned}
$$
因为 $r_{\max}/r_{\min}=e^{\max V-\min V}$，故不论凸性如何，总存在显式谱隙下界
$$
\boxed{\operatorname{Var}_\gamma(f)\le
\lambda_0^{-1}\int(f')^2d\gamma,\qquad
\lambda_0=\pi^2 e^{-\operatorname{osc}(V)}>0.}
$$
当 $V''\ge\kappa>0$ 时可以选择更强的 $\max\{\kappa,\pi^2 e^{-\operatorname{osc}(V)}\}$ 作为此处证得的谱隙下界。若 $V$ 常数，$\lambda_0=\pi^2$，由 $f(x)=\cos(\pi x)$ 达等号（非恒定函数），与余弦热流第一非零特征值相符。

若一个充分光滑的相对密度 $h_t$ 满足 $\partial_t h_t=Lh_t$、$h_t'$ 两端零、$\int h_t\,d\gamma=1$，则
$$
\frac{d}{dt}\int(h_t-1)^2d\gamma
=2\int(h_t-1)Lh_t\,d\gamma=-2\int(h_t')^2d\gamma .
$$
应用所得任一正的谱隙下界 $\lambda_0$，即有平方误差在正时间至少按 $e^{-2\lambda_0t}$ 衰减。这是对充分光滑解的先验估计；下一章将从加权二次型构造相应的反射半群，并将结论推广到平方可积初始相对密度。

## 习题

<div data-mb-exercise="ch107-ex01">

构造具有零端点导数的加权 Poisson 解 $Lw=f-\gamma(f)$，解释平均为零条件的必要性。

</div>
<div data-mb-exercise="ch107-ex02">

证明加权 Bochner 积分恒等式，对交叉项进行分部积分并核对两个边界值的作用。

</div>
<div data-mb-exercise="ch107-ex03">

证明一维 Brascamp–Lieb 方差界及 $V''\ge\kappa>0$ 时的 Poincaré 推论，说明为什么对非恒定光滑 $f$ 前一不等式严格。

</div>
<div data-mb-exercise="ch107-ex04">

由无权 Poincaré 不等式与 $r_{\min},r_{\max}$ 推导一般加权 Poincaré 界；当 $V$ 常数时核对锐性。

</div>
<div data-mb-exercise="ch107-ex05">

在光滑加权反射热流条件下，证明平方误差的微分耗散及指数上界。若 $V(x)=\frac12x^2$，比较本章给出的两项谱隙下界。

</div>

[本章习题解答](SOLUTIONS.md#第一百零七章)
