# 第十五章　旋转双层潮波、惯性门槛与能量传播

同一个潮汐频率不只会在海面留下长波，也可以在海水密度界面上留下更短的波。旋转又给这两支波设了一道频率门槛：在无限平坦的层状海里，低于局地惯性频率的这类内部重力波不能按实波数传播。本章先把双层系统的水平运动分到两支垂直模态上，再检查平衡分量何时应与传播分量分开；最后用通量判定在半平面受迫时，向内传播与贴近边界的指数衰减有何不同。

## 15.1 相同的旋转怎样同时作用于两支波

沿用[第十四章](14_two_layer_free_surface_and_internal_wave_modes.md)的 $h,A,W,c_\pm$，但现在有两个水平坐标 $(x,y)$，流量 $v_i$ 为二维向量。令 $J(a,b)=(-b,a)$，$f\ne0$ 是固定的 Coriolis 参数。无摩擦的线性方程为
$$
\partial_t h_i+\operatorname{div}v_i=0,\qquad
\partial_t v_i+fJv_i=-\sum_j A_{ij}\nabla h_j .
$$
系数不随位置变，且同一个 $f$ 作用于两层。把 $h$ 和每个水平流量分量用同一组 $W$ 正交归一特征向量转换，每个模态便各自满足
$$
\partial_t z+\operatorname{div}q=0,\qquad
\partial_t q+fJq=-c_\pm^2\nabla z .
$$
原因是层间坐标变换与只在水平平面作用的 $J$ 交换；流量通量正是用同一垂直基来展开。这一步不是忽略界面耦合，而是已经把常系数层间作用对角化。

**定理 15.1（平衡支与两个传播速度）。** 对任一模态，记 $c=c_\pm$、$\xi=\partial_x q_y-\partial_y q_x$。$Q=\xi-fz$ 不随时间变化，且
$$
z_{tt}+f^2 z-c^2\Delta z=-fQ.
$$
对任一非零水平波数 $\boldsymbol k$，有一支零频平衡态和正、负两个非零频分支，满足 $\omega^2=f^2+c^2|\boldsymbol k|^2$。

**证明。** 取旋度时 $\operatorname{curl}(Jq)=\operatorname{div}q$，故 $\xi_t=-f\,\operatorname{div}q=fz_t$。取散度时 $\operatorname{div}(Jq)=-\xi$；再用质量式给 $z_{tt}=c^2\Delta z-f\xi$，即所述方程。非零频时间因子 $e^{-i\omega t}$ 必伴随 $Q=0$，代入波方程即得色散式。反过来在任一 $\omega\ne0$ 的色散根上，取平行波数方向的流量分量为 $\omega z/|\boldsymbol k|$，垂直方向分量由 Coriolis 方程唯一决定，代回两式即可实现该波。零频时 $q=(c^2/f)J\nabla z$，其散度为零，给出地转平衡；每个非零波数上的自由量恰是 $z$ 的一个系数。因此三支都从原三分量系统里得到，而不靠把压力方程重复计数。

## 15.2 同一潮频的传播与衰减

**推论 15.2（超惯性与次惯性）。** 对给定正频率 $\omega$，无沿岸边界且系数均匀的体波若要实波数传播，需 $\omega>|f|$；在正 $x$ 向传播时
$$
k_\pm=\frac{\sqrt{\omega^2-f^2}}{c_\pm},
\qquad
\frac{d\omega}{dk}=c_\pm\sqrt{1-\frac{f^2}{\omega^2}}.
$$
若 $0<\omega<|f|$，在 $x>0$ 的一维有界时谐解随 $x$ 按 $e^{-\kappa x}$ 衰减，$\kappa=\sqrt{f^2-\omega^2}/c_\pm$；它不带向内的周期平均能量通量。

**证明。** 对非零频时谐因子，守恒量 $Q$ 必为零。令 $z=\operatorname{Re}[Z(x)e^{-i\omega t}]$、与 $y$ 无关，则 $Z''+(\omega^2-f^2)Z/c^2=0$。超惯性时选 $Z(x)=Z_0 e^{ikx}$、$k>0$，并对色散式求导得到群速度；次惯性时取半线上的有界解 $Z_0e^{-\kappa x}$。在等号 $\omega=|f|$ 时 $k=0$，不是一个波数非零、群速度非零的传播支。

模态能量密度和通量为 $\mathcal E=(|q|^2+c^2z^2)/2$、$\mathcal F=c^2zq$；直接点乘动量方程和质量方程，因 $q\cdot Jq=0$，得 $\partial_t\mathcal E+\operatorname{div}\mathcal F=0$。对 $e^{ikx-i\omega t}$，质量式给纵向复流量振幅 $Q_x=\omega Z/k$。把 $k=i\kappa$ 代入次惯性情形则 $Q_x=-i\omega Z/\kappa$，与 $Z$ 正交相位，因此 $\overline{\mathcal F_x}=(c^2/2)\operatorname{Re}(Z\overline{Q_x})=0$。超惯性时该平均量为正，给出传播方向。

同一个超惯性潮频下，内模态的 $c_-$ 小，故波数更大、群速更小；它的界面位移不必在自由面上表现成同样显著的信号。这里的次惯性结论不排斥[第五章](05_coastal_kelvin_waves_and_deformation_radius.md)的沿岸边界俘获波；它只针对这个无沿岸约束的体波方程。若波长短到不能视为两层厚度之上的长波，也要重新检查本章的静水近似。半封闭海湾内潮的表面入射与深度结构见 [双层旋转海湾的潮汐研究](https://journals.ametsoc.org/view/journals/phoc/40/6/2010jpo4342.1.xml)。

## 习题

<div data-mb-exercise="ch15-ex01">

**习题 15.1。** 对给定非零 $\boldsymbol k$ 和 $f\ne0$，把每个模态的零频速度用 $z$ 表示，并求其 $Q$。零频态何时也有 $Q=0$？

</div>

<div data-mb-exercise="ch15-ex02">

**习题 15.2。** 写出 $\omega\ne0$ 的平面波中，沿 $\boldsymbol k$ 与垂直 $\boldsymbol k$ 的两个流量振幅之比。说明 $f\to0$ 后恢复哪两支波速。

</div>

<div data-mb-exercise="ch15-ex03">

**习题 15.3。** 潮频 $\omega=2|f|$ 时，比较内、外模态的波长和群速度，并写出群速度各自相对其非旋转长波速的比例。

</div>

<div data-mb-exercise="ch15-ex04">

**习题 15.4。** 取 $\omega=|f|/2$。求两个模态的振幅衰减长度，说明同样边界振幅下哪一支衰减得更快。

</div>

<div data-mb-exercise="ch15-ex05">

**习题 15.5。** 对 $\omega>|f|$ 的一维向右单模态波，直接从实场的周期平均能量和通量出发，证明两者之比等于群速。注意横向流量也耗占能量。

</div>
