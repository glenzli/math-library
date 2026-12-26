# 第二章　水平薄层如何保持质量并推进前沿

把有限量的流体放到水平底面上，静压会让它向两侧扩展。流体越薄，同样的高度梯度能带过截面的物质量越少，在刚好干掉的位置更是零。这个退化使方程允许高度有有限支撑。本章构造一个可完整计算的相似剖面，确定前沿的位置和速度，并在湿区与干区相接的地方直接验证弱守恒。

## 2.1　水平薄层的弱形式

在[第一章](01_thin_layer_stress_and_flux.md)的模型中取 $a=0$，令表面压力沿 $x$ 恒定，记 $\kappa=b/(3\mu)>0$。单位横向宽度上的牛顿通量和方程为

$$
q=-\kappa h^3h_x,\qquad
h_t=\kappa(h^3h_x)_x=\frac{\kappa}{4}(h^4)_{xx},\qquad h\ge0 .
\tag{2.1}
$$

$h>0$ 时，扩散系数 $\kappa h^3$ 为正；当 $h$ 到零时，它也降到零。为允许移动前沿以及集中质量的数学初值，设 $\nu$ 是实线上的有限非负测度。称非负的 $h$ 是以 $\nu$ 为初始质量的弱解，若 $h,h^4$ 在包含初时刻的有界时空区域内可积，且对任意在 $t\ge0$ 上光滑紧支的测试函数 $\varphi(t,x)$ 有

$$
\int_0^\infty\int_{\mathbb R}
\left(h\varphi_t+\frac{\kappa}{4}h^4\varphi_{xx}\right)\,dx\,dt
+\int_{\mathbb R}\varphi(0,x)\,d\nu(x)=0 .
\tag{2.2}
$$

这个写法来自守恒方程的分部积分，把空间导数都放到测试函数上。当 $\nu$ 有密度 $h_0$ 时，末项就是 $\int h_0(x)\varphi(0,x)\,dx$。

## 2.2　相似形状、质量和前沿

**定理 2.1（质量为 $M$ 的有限支撑相似解）。** 对 $M>0$，记

$$
B=\frac{3}{10\kappa},\qquad
C_*=\int_{-1}^{1}(1-s^2)^{1/3}\,ds,\qquad
A=\left(\frac{M\sqrt B}{C_*}\right)^{6/5}.
$$

记 $r_+=\max(r,0)$。当 $t>0$ 时，

$$
h_M(t,x)=t^{-1/5}\bigl(A-Bx^2t^{-2/5}\bigr)_+^{1/3}
\tag{2.3}
$$

是 (2.2) 中 $\nu=M\delta_0$ 的弱解。它每时刻的总量都是 $M$，湿区恰为 $|x|<R(t)$，其中

$$
R(t)=\sqrt{A/B}\,t^{1/5},
\qquad R'(t)=\frac{R(t)}{5t}.
\tag{2.4}
$$

**推导相似形状。** 设 $h=t^{-\alpha}F(\xi)$，$\xi=xt^{-\beta}$。有限的非零质量恒定要求 $\alpha=\beta$；平衡方程两侧时间幂得到 $\alpha+1=4\alpha+2\beta$，所以 $\alpha=\beta=1/5$。在湿区内，(2.1) 化为

$$
-\tfrac15(F+\xi F')=\kappa(F^3F')'.
$$

取在原点正且光滑的偶剖面，$F'(0)=0$，积分常数为零，得到 $\kappa F^3F'=-\xi F/5$。在 $F>0$ 处除以 $F$，再积分得 $F^3=A-3\xi^2/(10\kappa)$。把其正实立方根在湿区外接为零，就得到 (2.3) 的候选。一方面，$F>0$ 的条件给出 (2.4)；另一方面，作 $\xi=\sqrt{A/B}\,s$ 的换元，得到

$$
\int_{\mathbb R} h_M(t,x)\,dx
=\int_{\mathbb R}F(\xi)\,d\xi
=A^{5/6}B^{-1/2}C_* .
$$

指定这个量为 $M$ 就确定了 $A$。

## 2.3　验证穿过前沿和初时刻的守恒

**验证弱解。** 当 $t>0$ 时，$h_M^4$ 在湿区端点以 $4/3$ 次幂降到零，接到干区后对 $x$ 仍连续可微。由剖面方程可在整个实线上写通量

$$
q=-\frac{\kappa}{4}(h_M^4)_x
=\frac{x}{5t}\,h_M(t,x).
\tag{2.5}
$$

两端的值都为零。对 $t>0$ 作固定积分区间的换元表示

$$
\int_{\mathbb R}h_M(t,x)\varphi(t,x)\,dx
=\int_{\mathbb R}F(\xi)\varphi(t,t^{1/5}\xi)\,d\xi .
$$

对右边求导，$\xi$ 只在固定的紧支内取值，故得到

$$
\frac{d}{dt}\int h_M\varphi\,dx
=\int_{\mathbb R}\bigl(h_M\varphi_t+q\varphi_x\bigr)\,dx .
$$

由 (2.5) 在空间上分部积分，第二项变成 $\tfrac{\kappa}{4}\int h_M^4\varphi_{xx}\,dx$。再把时间从 $\epsilon>0$ 积到测试函数消失之后。由换元，$\int h_M^4 dx=t^{-3/5}\int F^4d\xi$，在 $t=0$ 邻近可积，且 $\int h_M\,dx=M$。令 $\epsilon\downarrow0$ 时，端点项由有界收敛趋于 $M\varphi(0,0)$。故得 (2.2)，包括跨过移动前沿的守恒和点质量初值。$\square$

初始点质量是方程的一个可精确处理的初值。在需要普通的初始高度函数时，可以取任意 $T_0>0$，使用 $h_M(t+T_0,x)$，初值就是 $h_M(T_0,x)$；固定紧支内的连续剖面随时间平移在 $L^1$ 中连续。作为一组手算参数，取 $\kappa=3/10$、$M=C_*$，则 $A=B=1$。从 $t=1$ 到 $t=32$，半宽从 $1$ 变 $2$，峰高从 $1$ 变 $1/2$。[Huppert，1982](https://doi.org/10.1017/S0022112082001797)

这个解的前沿持续外移，且在前沿处通量为零。若本构允许材料在小应力下完全不剪切，可能连具有高度梯度的整段薄层也停住。[第三章](03_yield_threshold_and_bingham_flux.md)会用同一个力平衡来算这一阈值。

## 习题

<div data-mb-exercise="power-law-similarity-exponents">

**2.1　改动退化的幂次。** 把 (2.1) 换成 $h_t=\kappa(h^m h_x)_x$，其中 $m>0$。对有限非零质量的相似式 $h=t^{-\alpha}F(xt^{-\beta})$，求 $\alpha,\beta$。再仿照正文给出正剖面 $F$ 在其内部满足的 $F^m$ 公式。

</div>

<div data-mb-exercise="exact-mass-normalization-and-radius">

**2.2　准确选定质量后手算前沿。** 在 $\kappa=3/10$ 时令 $M=C_*$。写出参数 $A,B$，计算 $t=1$ 与 $32$ 的半宽、峰高，并求 $t=32$ 的右端前沿速度。

</div>

<div data-mb-exercise="positive-time-shift-initial-profile">

**2.3　从普通厚度分布开始。** 用练习 2.2 的参数，设 $g(t,x)=h_M(t+1,x)$。求 $g(0,x)$、其总量，并核对 $g(t,\cdot)$ 在 $t\downarrow0$ 时的 $L^1$ 初始值。右前沿在什么时刻首次到达 $x=2$？

</div>

<div data-mb-exercise="front-flux-and-average-speed">

**2.4　前沿那里没有通量，前沿为什么还在走？** 对一般 $M>0$ 和固定 $t>0$，从 (2.3) 求 $x\to R(t)^-$ 时 $h_M(t,x)$ 的主阶，并用 (2.5) 比较通量极限、层平均速度极限与 $R'(t)$。

</div>

<div data-mb-exercise="linear-diffusion-has-full-support">

**2.5　把厚度因子改成常数。** 用正扩散常数 $D$ 替换 (2.1) 中的 $\kappa h^3$。给定

$$
g(t,x)=\frac{M}{\sqrt{4\pi Dt}}e^{-x^2/(4Dt)} ,
$$

用直接求导和换元核对线性扩散、总量和点质量初值，比较它与 (2.3) 的支撑。

</div>

[查看习题解答](SOLUTIONS.md#第二章)
