# 第五章　旋转的浅水：哪些量振荡，哪些量留下

在一层静水上抬高一块水面后松手，最直观的反应是水向四周散开，形成波。但如果水槽一直在转，向外流的水会同时发生侧偏：水面的一部分坡度可以与绕着高处或低处流动的速度互相抵住。前几章的速度是预先给定的；这一次水面反过来驱动流动。我们要算清楚：同一份初值里，怎样分辨留在原处的平衡形状和随时间振荡的波？

## 5.1　水面的坡度和旋转的侧偏

取二维周期平面 $\mathbb T_L^2=(\mathbb R/L\mathbb Z)^2$，$L>0$，坐标为 $(x,y)$。沿用本书的无量纲模型口径。平均水深 $H>0$，重力参数 $g>0$，常数旋转系数 $f\ne0$（允许两种符号）。$U=(u,v)$ 是水平速度，$\eta$ 是相对于平均水深的高度扰动。定义逆时针直角旋转 $J(u,v)=(-v,u)$。单层、平底、无外力、无耗散的线性旋转浅水模型为
$$
\partial_t U+fJU=-g\nabla\eta,\qquad
\partial_t\eta+H\operatorname{div}U=0.
\tag{5.1}
$$
本章在该模型内计算，不把它当成对任意海面尺度均适用的方程。可以先对实三角多项式初值工作：常系数使每个初始波数都只解一个线性常微分方程，得到相同有限波数集上的光滑解。其余守恒计算也适用于有足够偏导连续性的光滑周期解。

**命题 5.1（能量和线性位涡守恒）。** 定义相对涡量 $\zeta=\partial_x v-\partial_y u$ 和线性位涡变量
$$
q=\zeta-\frac fH\eta .
$$
对 (5.1) 的光滑周期解，$\partial_t q=0$ 逐点成立，且
$$
E=\tfrac12\int_{\mathbb T_L^2}\bigl(H|U|^2+g\eta^2\bigr)\,dx\,dy
\tag{5.2}
$$
与时间无关。平均高度 $\int\eta$ 也不变。

**证明。** 对动量方程取旋度，因 $\operatorname{curl}(JU)=\operatorname{div}U$ 而 $\operatorname{curl}\nabla\eta=0$，得到 $\zeta_t=-f\operatorname{div}U$。代入连续方程恰为 $(\zeta-f\eta/H)_t=0$。求能量导数，将动量方程点乘 $HU$、连续方程乘 $g\eta$ 后积分。因 $U\cdot JU=0$，旋转项不做功；另外两项合成 $-gH\int \operatorname{div}(\eta U)=0$。积分连续方程直接得平均高度不变。证毕。

位涡这里不必记成陌生的组合：水面下降时，水平流的散开能改动相对涡量；二者按同一个散度配比变化，做差便把这部分变化消掉。符号和物理背景可对照 [James F. Price 的旋转浅水讲义，第 2 部分](https://ocw.mit.edu/courses/res-12-001-topics-in-fluid-dynamics-fall-2024/pages/essay-3-a-coriolis-tutorial/)；以下分解在本章的周期线性模型中证明。

## 5.2　给定位涡，复原唯一的静止形状

**定理 5.2（平衡与波的正交分解）。** 对任意三角多项式初值 $(U,\eta)$，存在唯一分解
$$
(U,\eta)=(U_{\mathrm b},\eta_{\mathrm b})+(U_{\mathrm w},\eta_{\mathrm w})
$$
使前者是 (5.1) 的静止解，后者的 $q_{\mathrm w}$ 为零。平衡部分只由原初值的 $q$ 决定，具体为
$$
\left(\Delta-\frac{f^2}{gH}\right)\eta_{\mathrm b}=\frac fg\,q,\qquad
U_{\mathrm b}=\frac gf J\nabla\eta_{\mathrm b}.
\tag{5.3}
$$
两部分在能量的内积 $\int[H U_1\cdot U_2+g\eta_1\eta_2]$ 下正交。初值按 (5.1) 演化后，平衡部分不变，波部分仍满足 $q_{\mathrm w}=0$。

**证明。** 静止时 $fJU_{\mathrm b}=-g\nabla\eta_{\mathrm b}$，乘以 $J$ 且用 $J^2=-I$，得 (5.3) 中的速度公式。因 $J\nabla\eta_{\mathrm b}$ 的散度为零，这也自动满足静止的连续方程。于是平衡相对涡量为 $g\Delta\eta_{\mathrm b}/f$，要求平衡部分具有原来的 $q$，恰好得到式 (5.3) 的椭圆方程。对任意允许的波数 $\xi\in(2\pi/L)\mathbb Z^2$，其乘子为 $-|\xi|^2-f^2/(gH)$，包括零波数在内都不为零，因此有唯一的三角多项式解。相减即得 $q_{\mathrm w}=0$，并由命题 5.1 知以后仍为零。最后分部积分得
$$
\int U_{\mathrm b}\cdot U_{\mathrm w}
=-\frac gf\int\eta_{\mathrm b}\zeta_{\mathrm w}.
$$
因为 $\zeta_{\mathrm w}=f\eta_{\mathrm w}/H$，乘 $H$ 后恰与高度内积 $g\int\eta_{\mathrm b}\eta_{\mathrm w}$ 抵消，故能量内积为零。证毕。

解 (5.3) 时长度 $L_D=\sqrt{gH}/|f|$ 叫变形半径。在给定同样位涡振幅的情况下，越短的波长对应越大的 $|\xi|^2+L_D^{-2}$，平衡高度的振幅就越小。它不是一段真实水波的传播路程，而是比较恢复平衡时空间变化强度和旋转强度的尺度。

## 5.3　振荡部分的频率从哪里来

令 $c=\sqrt{gH}$。对非零波数 $\xi$，取单位方向 $e_\parallel=\xi/|\xi|$ 与 $e_\perp=Je_\parallel$，把速度 Fourier 系数沿这两个方向分解为 $\widehat U_\parallel,\widehat U_\perp$。定义能量归一的复坐标
$$
A=\sqrt H\,\widehat U_\parallel,\qquad
B=\sqrt H\,\widehat U_\perp,\qquad
C=\sqrt g\,\widehat\eta .
$$
在空间 Fourier 约定 $e^{i\xi\cdot(x,y)}$ 下，式 (5.1) 逐个波数给出
$$
A'=f B-i c|\xi| C,\qquad B'=-f A,\qquad C'=-i c|\xi| A.
\tag{5.4}
$$
因此 $A''+(f^2+c^2|\xi|^2)A=0$。矩阵的特征多项式为 $\lambda(\lambda^2+f^2+c^2|\xi|^2)$（也可由 (5.4) 直接展开）；零根对应上一节的平衡解，另外两根给频率
$$
\omega_\pm(\xi)=\pm\sqrt{f^2+c^2|\xi|^2}
\quad\text{（时间因子取 }e^{-i\omega t}\text{）}.
\tag{5.5}
$$
零波数不能用 $\xi/|\xi|$ 定方向，但在任意固定坐标中 $U_t+fJU=0$、$\eta_t=0$，同样给出静止高度和两个频率为 $\pm|f|$ 的纯速度振荡。式 (5.5) 是线性惯性重力波的频率：长波时旋转占主导，且频率绝对值不小于 $|f|$；短波时 $\omega_+/|\xi|$ 趋 $c$。$f=0$ 时可另解 (5.1) 的无旋转版本，但 (5.3) 中除以 $f$ 的平衡公式不能照用。

**例 5.3（从一条水面纹路出发）。** 原来速度为零，$\eta_0=A_0\cos(kx)$（$k\ne0$ 是允许的横向波数）。初始位涡为 $-f\eta_0/H$，由 (5.3) 得 $\eta_{\mathrm b}=f^2\eta_0/(f^2+c^2k^2)$，其余高度进入惯性重力振荡。若用整条周期线观测，波不耗散，不能把“从初值投影出来的静止部分”说成“系统最终只剩静止部分”。本章的守恒量反而说明，两者在这个周期无耗散模型中一直共存。

## 习题

[查看本章题解](SOLUTIONS.md#第五章)

<div data-mb-exercise="ch05-ex01">

**练习 5.1（从完整厚度方程取一次项）。** 从理想模型 $U_t+(U\cdot\nabla)U+fJU=-g\nabla h$、$h_t+\operatorname{div}(hU)=0$ 出发。代入 $h=H+\epsilon\eta$、$U=\epsilon W$，其中 $0<\epsilon$ 为扰动幅度。除以 $\epsilon$ 后标明被舍去的项，指出线性化的未知量以及何种光滑有界假设使这些项为 $O(\epsilon)$。

</div>

<div data-mb-exercise="ch05-ex02">

**练习 5.2（整体转动不要求水面有坡度）。** 对空间均匀初值 $U_0=(u_0,v_0)$、$\eta_0=h_0$，解出 $(U(t),\eta(t))$。分别指出平衡部分和波部分，核验速度大小恒定。

</div>

<div data-mb-exercise="ch05-ex03">

**练习 5.3（静止释放后保留下来的比例）。** 求例 5.3 的总高度在所有时刻的显式公式，并分别求平衡高度振幅与平衡能量占初始高度振幅、总能量的比例。解释两个比例在本例相等，并非因为位移本身按能量守恒。

</div>

<div data-mb-exercise="ch05-ex04">

**练习 5.4（同一个高度，两种不同的速度）。** 对一个非零允许波数 $\xi$ 和 $\eta_0=\cos(\xi\cdot(x,y))$，分别构造一个速度使 $(U_0,\eta_0)$ 纯平衡，另一个速度使它的位涡为零。要求速度也只使用同一对正负波数，并在公式中直接核验旋度。

</div>

<div data-mb-exercise="ch05-ex05">

**练习 5.5（只观测高度还少了什么）。** 取 $L=2\pi$，比较初始高度均为零的两个初值：$U_0=0$，或 $U_0=J\nabla\cos x$。证明二者初始 $\eta_t$ 都为零，却有不同的 $\eta_{tt}$。说明是哪一部分初始速度没有出现在 $\eta_t$ 中。

</div>
