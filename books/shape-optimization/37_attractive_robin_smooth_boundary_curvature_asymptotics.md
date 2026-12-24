# 第三十七章　光滑边界的强吸引模式，为什么下一项读的是最大曲率

尖角把两个吸引方向叠到了一起，使矩形和楔的谱底部出现比 $-a^2$ 更低的主项。一张光滑平面区域的窄边界层则只有一个法方向，预期主能量仍为 $-a^2$。但是沿着弯曲边界向内走，平行曲线的长度因子会发生变化，于是曲率能够进入下一阶能量。本章用平方完成、边界层局部化以及一个具体试探函数证明，这一阶读数恰是全边界的最大曲率。

## 37.1 向内法坐标及区间上的平方完成

设 $\Omega$ 为有界平面区域，边界为光滑嵌入紧曲线的有限并，假设边界 $C^3$（允许内孔），$\Omega$ 的首特征值由

$$
Q_a(u)=\int_\Omega|\nabla u|^2-a\int_{\partial\Omega}|u|^2,\qquad
\lambda_1(-a;\Omega)=\inf_{0\ne u\in H^1(\Omega)}\frac{Q_a(u)}{\|u\|_2^2}
$$

定义。对每条边界分量使用弧长 $s$，记 $n(s)$ 为向内单位法向，曲率按 $\gamma''(s)=\kappa(s)n(s)$ 定义，这样外圆边界曲率为正，内孔的圆边界为负。令 $t$ 为向内距离。紧性及法向映射的单射性给出一致的小边界层

$$
x=\gamma(s)+t n(s),\qquad
w(s,t)=1-t\kappa(s),
$$

其中体积元为 $w\,ds\,dt$，切、法方向正交；取固定足够小层宽使 $1/2\le w\le3/2$。拉回后能量变为

$$
\int \left(w|\partial_tu|^2+w^{-1}|\partial_su|^2\right)ds\,dt.
$$

在每根法线段 $0\le t\le\delta$ 上，假设测试函数 $f$ 在 $t=\delta$ 为零。平方完成并积分分部，有

$$
\begin{aligned}
\int_0^\delta w|f'|^2dt-a|f(0)|^2
&=\int_0^\delta w|f'+af|^2dt-a^2\int_0^\delta w|f|^2dt
+a\int_0^\delta w'|f|^2dt\\
&=\int_0^\delta w|f'+af|^2dt+
\int_0^\delta\left(-a^2-\frac{a\kappa(s)}{1-t\kappa(s)}\right)w|f|^2dt.
\end{aligned}
\tag{37.1}
$$

这是上一章半线平方完成的曲边版本。$\kappa$ 项来自法坐标体积权重的导数，而不是将同一个平面 Laplace 算子擅自替换为另一种边界条件。

## 37.2 下界：不能漏掉边界层内端点

若不给 $f(\delta)=0$，式 (37.1) 本应还有负项 $-a\,w(s,\delta)|f(\delta)|^2$，所以不能直接将整域在固定内界切开、并当作免费 Neumann 截断。为消除这个问题，将函数光滑局部化。取两个实函数 $\chi_0,\chi_1$，满足

$$
\chi_0^2+\chi_1^2=1,\qquad
\chi_0|_{\partial\Omega}=1,\quad \chi_1|_{\partial\Omega}=0,
$$

以及 $\chi_0$ 支撑于 $t<\delta$、$\sum|\nabla\chi_i|^2\le C\delta^{-2}$。例如取由 $t/\delta$ 控制的光滑角函数，在靠近边界为零、进入内部为 $\pi/2$，再用其余弦和正弦。梯度展开利用 $\sum\chi_i\nabla\chi_i=0$，严格得到 IMS 局部化恒等式

$$
Q_a(u)=Q_a(\chi_0u)+Q_a(\chi_1u)
-\int_\Omega \left(\sum_i|\nabla\chi_i|^2\right)|u|^2.
$$

因 $\chi_1u$ 的边界迹为零，$Q_a(\chi_1u)\ge0$。在边界层对 $\chi_0u$，用 (37.1) 去掉非负平方项和切向项。记 $\kappa_{\max}=\max_{\partial\Omega}\kappa$，由 $\kappa$ 一致有界，

$$
\frac{\kappa(s)}{1-t\kappa(s)}
=\kappa(s)+\frac{t\kappa(s)^2}{1-t\kappa(s)}
\le\kappa_{\max}+C\delta.
$$

所以对大 $a$，有整个区域上的下界

$$
\lambda_1(-a;\Omega)\ge -a^2-a\kappa_{\max}
-C(a\delta+\delta^{-2}).
\tag{37.2}
$$

这里边界层的负下界也可用于内部项，因为大 $a$ 时它为负，且 $\|\chi_0u\|_2^2+\|\chi_1u\|_2^2=\|u\|_2^2$。这些推导先对光滑函数核验，由 Lipschitz 区域的迹连续性和 $H^1$ 密度延拓到全定义域。

令 $\delta=a^{-1/3}$，则两个误差项均为 $O(a^{2/3})$，同时边界层宽度确实趋向零。这种选择比天然边界模的衰减尺度 $1/a$ 大，因而足以将试探函数远端截止。

## 37.3 上界：在最大曲率点附近集中一个试探函数

取达到最大曲率的边界点 $s=s_0$。$C^3$ 正则性保证 $\kappa$ Lipschitz，故在局部 $\kappa(s)=\kappa_{\max}+O(|s-s_0|)$。令 $\ell=a^{-1/3}$，选择固定的非零光滑紧支撑函数 $\eta$（支撑于 $(-1,1)$），并以 $\zeta\in C^\infty([0,\infty))$ 表示一份截断，令其在 $0\le v\le1/2$ 等于一、在 $v\ge3/4$ 等于零。定义

$$
u_a(s,t)=\eta((s-s_0)/\ell)\,e^{-at}\zeta(t/\delta),
\qquad \delta=a^{-1/3}.
$$

在层外取零，它属于全域 $H^1$ 并非零。法方向的平方完成项只剩截断导数：

$$
(\partial_t+a)u_a
=\eta((s-s_0)/\ell)e^{-at}\delta^{-1}\zeta'(t/\delta).
$$

在 $t\ge\delta/2$ 才有这一项，故其加权积分除以 $\|u_a\|_2^2$ 至多为 $C a\delta^{-1}e^{-a\delta}$，为任意固定多项式精度所忽略。这里用 $\int_0^{\delta/2}e^{-2at}dt\ge c/a$ 得到分母下界。切向导数的积分与范数之比至多为 $C\ell^{-2}$，从一维缩放及 $1/2\le w\le3/2$ 直接得出。

在整个试探函数支撑上，利用曲率的 Lipschitz 性与 $0\le t\le\delta$，有

$$
\left|\frac{\kappa(s)}{1-t\kappa(s)}-\kappa_{\max}\right|
\le C(\ell+\delta).
$$

带入 (37.1) 并加入切向项，得到

$$
\frac{Q_a(u_a)}{\|u_a\|_2^2}\le
-a^2-a\kappa_{\max}
+C\big(a(\ell+\delta)+\ell^{-2}+a\delta^{-1}e^{-a\delta}\big).
$$

选定尺度下右侧误差为 $O(a^{2/3})$。与 (37.2) 结合，最终证明

$$
\boxed{\lambda_1(-a;\Omega)=-a^2-a\kappa_{\max}+O(a^{2/3})\qquad(a\to\infty).}
\tag{37.3}
$$

常数可依赖固定区域及边界正则性的界，不声称对任意不断改变形状的区域统一。若边界上最大曲率比其他处大，则试探函数选择了这个最有利的位置；但本证明只是计算谱值到此精度，并未证明首特征函数在最大曲率点处的更精细浓缩剖面。

## 37.4 缩放检验及有角区域区别

对于圆盘半径 $R$，最大曲率为 $1/R$，故

$$
\lambda_1(-a;B_R)=-a^2-a/R+O(a^{2/3}).
$$

对环域 $r<|x|<R$，内孔的向内法向朝离开圆心方向，曲率为 $-1/r$，外边界曲率为 $1/R$，最大值仍为 $1/R$，因此两项渐近系数与半径 $R$ 的圆盘一致。这不是说整个谱相同，而是强吸引情况下最有利的正曲率边界控制了首两个项。

一般地，对放大 $s>0$ 的区域 $s\Omega$，变量代换给 $\lambda_1(-a;s\Omega)=s^{-2}\lambda_1(-sa;\Omega)$，而曲率最大值变为 $\kappa_{\max}/s$。代入 (37.3) 后两项分别为 $-a^2$ 和 $-a\kappa_{\max}/s$，与直接使用新区域的曲率相同。

矩形有角点，不能在统一边界管内建立本章的光滑 $w=1-t\kappa$ 坐标，因此 (37.3) 的证明及主项都不适用；[上一章](36_attractive_robin_interval_splitting_and_corner_modes.md)已通过分离变量给出其主项 $-2a^2$。光滑化一个角时若圆角半径本身随 $a$ 缩小，不能从固定区域的 $O(a^{2/3})$ 余项直接推出统一过渡公式。

## 习题

<div data-mb-exercise="ch37-ex01">

**练习 37.1。** 不假设 $f(\delta)=0$ 时重新展开 (37.1)，找出遗漏的边界项，解释 IMS 截断的作用。

</div>

<div data-mb-exercise="ch37-ex02">

**练习 37.2。** 在下界 (37.2) 中若取 $\delta=a^{-r}$，其中 $0<r<1/2$，求 $a\delta+\delta^{-2}$ 的最大幂次；证明 $r=1/3$ 是平衡这两份误差的选择。

</div>

<div data-mb-exercise="ch37-ex03">

**练习 37.3。** 对圆盘与环域计算 (37.3) 的最大曲率项。若整个区域放大二倍，指出主项、下一项如何改变。

</div>

<div data-mb-exercise="ch37-ex04">

**练习 37.4。** 设某条外边界局部的曲率最大值为 $\kappa_{\max}$，且已知 $\kappa_{\max}-\kappa(s)\le C|s-s_0|^2$（只考虑上界的试探函数）。利用原法向局部化尺度 $\delta=a^{-1/3}$，改取切向尺度 $\ell=a^{-1/4}$，估计来自切向定位和切向微分的两项误差。为什么仅这一步仍不推出整条渐近的余项为 $O(a^{1/2})$？

</div>

<div data-mb-exercise="ch37-ex05">

**练习 37.5。** 考虑固定光滑区域 $\Omega$ 与固定矩形 $\mathcal R$。计算二者的首 Robin 特征值除以 $a^2$ 随 $a\to\infty$ 的极限，并说明为什么即使两者面积和周长正好相同，也不能由此前的 Neumann 小参数一阶公式推导这两个极限相同。

</div>

[查看本章题解](SOLUTIONS.md#第三十七章)
