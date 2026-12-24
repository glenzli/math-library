# 第三十二章　只量离边界多远，也能造出扭转刚度的下界

若一块凸板的外轮廓已经知道，求出真正的二维扭转函数仍可能需要相当多的计算。不过我们可以让试函数在同一条等距轮廓上都取相同的值，只决定它应当随着到边界的距离如何变化。这样二维变分问题变成一维问题，最优的距离函数能精确写出。对于不知道内部响应的形状，也可以进一步去掉所有中间轮廓的信息，仅凭总面积与周长估计其刚度不可能太小。

## 32.1 内平行层提供一套一维坐标

设 $\Omega\subset\mathbb R^2$ 为有界非空开凸域，令
$$
d(x)=\operatorname{dist}(x,\partial\Omega),\quad
r=\max_{\overline\Omega}d,\qquad
\Omega_t=\{x\in\Omega:d(x)>t\}.
$$
$r$ 是内切圆半径。记 $A(t)=|\Omega_t|$、$P(t)=|\partial\Omega_t|$，后者是凸域周长；初始值简记为 $A,P$。沿用[扭转刚度的归一化](08_torsional_rigidity_and_saint_venant.md)，令 $\mathcal T=\int u$，其中 $-\Delta u=1$ 且 $u\in H_0^1(\Omega)$。

对于凸域，$d$ 是各个支撑直线的内侧距离的下确界：以单位向量 $\nu$ 的支撑数 $h(\nu)=\sup_{x\in\Omega}x\cdot\nu$ 表示，就是 $\inf_\nu(h(\nu)-x\cdot\nu)$。因为以 $x$ 为心的圆盘包含在域的闭包内，恰要求它不越过每条支撑线。故 $d$ 是凹的，同时作为距离函数也是一阶 Lipschitz 的。在可微点，取最近边界点 $q$，从 $x$ 沿着指向 $q$ 的方向短移 $s$，到边界的距离恰少 $s$：到 $q$ 的距离给上界，而 Lipschitz 性给下界。这说明 $|\nabla d|=1$ 几乎处处。达到最大距离的集合几乎处处不可能有非零梯度，故是零测集。

由凹性，$\Omega_t$ 是凸的，且在 $0<t<r$ 时具有非空内部；其边界就是该距离的等值集。应用余面积公式与前述梯度范数，可得绝对连续的面积曲线
$$
A'(t)=-P(t)\quad\text{几乎处处},\qquad
A(0)=A,\quad A(r)=0.
\tag{32.1}
$$
以后所有关于厚度的积分都从零积到 $r$，并忽略不影响积分的等值层例外。

## 32.2 在距离坐标上求出最佳试函数

取 Lipschitz 函数 $\phi:[0,r]\to\mathbb R$ 且 $\phi(0)=0$，试函数 $v(x)=\phi(d(x))$ 在边界零迹，属于 $H_0^1(\Omega)$。链式法则、余面积公式和 Fubini 变换给
$$
\int_\Omega|\nabla v|^2=\int_0^rP(t)\phi'(t)^2dt,\qquad
\int_\Omega v=\int_0^r A(t)\phi'(t)dt.
$$
第二式可直接将 $\phi(d(x))=\int_0^{d(x)}\phi'(t)dt$ 积分。将它们代进扭转的最大变分式，逐点配方：
$$
2A(t)\phi'(t)-P(t)\phi'(t)^2=
\frac{A(t)^2}{P(t)}
-P(t)\left(\phi'(t)-\frac{A(t)}{P(t)}\right)^2.
$$
于是只在距离试函数中找最佳者时，最佳导数是 $\phi_*'(t)=A(t)/P(t)$。该比值有界，例如由等周不等式得 $A(t)/P(t)\le\sqrt{A(t)}/(2\sqrt\pi)$；从零积分回去就得到允许的 Lipschitz 函数。故
$$
\mathcal T(\Omega)\ge W(\Omega):=\int_0^r\frac{A(t)^2}{P(t)}dt .
\tag{32.2}
$$
$W$ 是整个距离函数类的精确最大值而非任意挑出的下界。除非真实的扭转解本身只依赖距离，否则并没有把原二维最大化完全解出。圆盘上距离层仍是同心圆，$A(t)/P(t)=(r-t)/2$，得到的 $\phi_*(d)$ 恰为圆盘扭转解。

## 32.3 连内层周长也不知道，仍可只用外周长

平面凸集的周长随包含关系单调：用 Cauchy 周长公式 $P(K)=\int_0^\pi w_K(\theta)d\theta$，其中 $w_K$ 是投影宽度，包含关系使每个宽度逐个单调。这一事实也可先在凸多边形上将各边投影绝对长度累加再积分，最后用凸多边形逼近一般凸集。由于 $\overline{\Omega_t}+t\overline{B_1}\subseteq\overline\Omega$，其宽度加法进一步给
$$
P(t)+2\pi t\le P .
$$
特别地 $P(t)\le P$。利用 (32.1) 和 (32.2) 得
$$
\mathcal T(\Omega)\ge W(\Omega)
=\int_0^r\frac{A(t)^2}{P(t)^2}(-A'(t))\,dt
\ge \frac{A^3}{3P^2}.
\tag{32.3}
$$
对有非空内部的固定凸域，最后一个不等式其实严格，因为 $0<t<r$ 时 $P(t)<P$ 且 $A(t)>0$。然而系数 $1/3$ 仍不可提高：在矩形 $(0,a)\times(0,b)$ 中令 $a/b$ 趋于无穷，沿短边方向的独立截面变分给[上界](24_rectangular_torsion_fourier_end_correction_and_thin_limit.md) $ab^3/12$，而 (32.3) 给 $a^3b^3/[12(a+b)^2]$；两者之比趋一。没有有限形状取等，并不意味着还存在一个更大的普适常数。

## 习题

<div data-mb-exercise="ch32-ex01">

**练习 32.1。** 对半径 $R$ 的圆盘，求 $A(t),P(t),\phi_*(t)$ 和 $W$，并与精确扭转解及 (32.3) 的下界比较。

</div>

<div data-mb-exercise="ch32-ex02">

**练习 32.2。** 对边长 $2r$ 的正方形，写出 $A(t),P(t)$，求最佳距离剖面及 $W$。为什么它与圆盘的距离剖面相同，但不是正方形上的经典扭转解？

</div>

<div data-mb-exercise="ch32-ex03">

**练习 32.3。** 对 $a\ge b>0$ 的矩形，求 (32.3) 的下界与短边截面的上界之比。若取 $a=9b$，它们的比为多少？当 $a/b\to\infty$ 时又如何？

</div>

<div data-mb-exercise="ch32-ex04">

**练习 32.4。** 将整个凸域放大 $\lambda>0$ 倍，写出新旧面积、周长曲线与最佳距离剖面的关系，核对 $W$ 的四次尺度。

</div>

<div data-mb-exercise="ch32-ex05">

**练习 32.5。** 取半径十的圆盘，挖掉以 $(3,0),(-3,0)$ 为心、半径各一的两个闭圆盘。求 $0<t<1$ 时内平行域总周长，说明 (32.3) 的周长单调论证为什么不能直接照搬到带孔域。

</div>

[查看本章题解](SOLUTIONS.md#第三十二章)
