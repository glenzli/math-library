# 第二十一章　到了线性转折点另一侧，指数量如何变成振荡

[上一章](20_airy_contour_and_positive_axis_asymptotics.md)用一条穿过正鞍点的竖线找到衰减的 Airy 解。把自变量换成负数时，鞍点则落到实振荡积分中一对对称的位置。现在真正要计算的是两处相位相加的结果。由此还能精确解决一个微分方程的转折模型：右边只能取衰减解时，左边的振幅和相位并不能随便选。

## 21.1 将竖线移到实振荡积分

**命题 21.1（实轴的条件收敛积分）。** 对任意实 $x$，
$$
\operatorname{Ai}(x)=\frac1{2\pi}\int_{\mathbb R}
 e^{-i(s^3/3+xs)}ds,\qquad
\operatorname{Ai}'(x)=-\frac{i}{2\pi}\int_{\mathbb R}
 s e^{-i(s^3/3+xs)}ds .
$$
两个积分分别按左右两条半线的通常反常积分理解，不以绝对收敛方式换序。

**证明。** 在上一章的竖线公式取 $0<a\le1$ 并令 $a\downarrow0$。在有限 $s$ 区间上可直接取极限。固定 $x$，对 $|s|\ge R$ 且 $R$ 足够大，令 $\phi_a(s)=(a^2-x)s-s^3/3$；有 $|\phi_a'(s)|\ge s^2/2$，$|\phi_a''(s)|=2|s|$。对振幅 $b(s)=s^j e^{-as^2}$，$j=0,1$，在半线上分部积分一次。边界项 $b/\phi_a'$ 是 $O(R^{j-2})$；余项的绝对积分也由 $\int_R^\infty s^{j-3}ds$ 控制，因为 $a s^2 e^{-as^2}$ 有统一上界。负半线同理。这些尾界对 $a\in[0,1]$ 一致，故允许先取有限区间极限再放大区间；导数的 $a+is$ 因子由上述 $j=0,1$ 分别控制，$a$ 乘的那一项趋零。得所述两式。

## 21.2 两个驻点的相位相差什么

**定理 21.2（负实轴振荡及导数）。** 令 $X>0$、$\theta(X)=2X^{3/2}/3+\pi/4$。当 $X\to\infty$，
$$
\begin{aligned}
\operatorname{Ai}(-X)&=\frac{X^{-1/4}}{\sqrt\pi}
       \bigl(\sin\theta(X)+O(X^{-3/2})\bigr),\\
\operatorname{Ai}'(-X)&=-\frac{X^{1/4}}{\sqrt\pi}
       \bigl(\cos\theta(X)+O(X^{-3/2})\bigr).
\end{aligned}
$$
这里的撇指原实自变量的导数，不是对 $X$ 求导。

**证明。** 在命题 21.1 取 $x=-X$，换元 $s=\sqrt X\,u$，记大参数 $\kappa=X^{3/2}$、$\phi(u)=u^3/3-u$。相应积分振幅分别是 $1,u$，公共的指数为 $e^{-i\kappa\phi(u)}$。取两张在各自驻点 $u=\pm1$ 恒一、支撑小且互不相交的光滑截断。余处 $|\phi'|$ 不为零，分部积分两次给 $O(\kappa^{-2})$：在无穷远，每次将振幅除以 $\phi'=u^2-1$ 后求导，幂次至少下降三次；第一次的边界项已经趋零，第二次余项可积。

在 $+1$ 附近，
$$
\phi(u)-\phi(1)=(u-1)^2(u+2)/3,
$$
故取局部坐标 $v=(u-1)\sqrt{(u+2)/3}$，导数在 $1$ 恰为 $1$，将相位改成 $\phi(1)+v^2$。在 $-1$ 附近用 $v=(u+1)\sqrt{(2-u)/3}$，得 $\phi(-1)-v^2$，Jacobian 在该驻点也为一。局部振幅加 Jacobian 后写成光滑紧支撑函数 $F(v)$。把 $v$ 与 $-v$ 合并，令 $r=v^2$，则局部积分的核心成为
$$
\int_0^\infty e^{\mp i\kappa r}r^{-1/2}
       \frac{F(\sqrt r)+F(-\sqrt r)}{2}\,dr .
$$
沿用[第十八章引理 18.2](18_bessel_endpoint_integrals_and_large_arguments.md)，取幂次参数 $1/2$、保留首项。其光滑前提在此成立：括号中的关于 $v$ 的偶函数在零处只有偶次 Taylor 项；任取足够多的项配合有导数界的 Taylor 余项，换成 $r=v^2$ 后分别给出每一阶有限的右导数和连续性。紧支撑来自原截断。于是两驻点的主贡献分别是
$$
\sqrt{\frac{\pi}{\kappa}}\,
 e^{i(2\kappa/3-\pi/4)}\,b(1)
 \quad\text{和}\quad
\sqrt{\frac{\pi}{\kappa}}\,
 e^{-i(2\kappa/3-\pi/4)}\,b(-1),
$$
误差 $O(\kappa^{-3/2})$，其中 $b(u)$ 为 $1$ 或 $u$。取 $b=1$ 时相加是余弦，乘回 $\sqrt X/(2\pi)$ 并把相位加成 $\theta$；取 $b=u$ 时相减是正弦，乘回 $-iX/(2\pi)$ 并用 $\sin(\theta-\pi/2)=-\cos\theta$，得到导数式。符号与归一化也可和 [NIST DLMF 9.7](https://dlmf.nist.gov/9.7) 比较。

## 21.3 线性系数变号的精确缩放

**推论 21.3（线性转折连接）。** 对 $\varepsilon>0$，满足 $\varepsilon^2y''(x)=x\,y(x)$ 且右端趋零的解唯一到常数倍。选归一化 $y_\varepsilon(x)=\operatorname{Ai}(x/\varepsilon^{2/3})$。当 $x>0$ 且 $x/\varepsilon^{2/3}\to+\infty$，
$$
y_\varepsilon(x)
=\frac{\varepsilon^{1/6}}{2\sqrt\pi\,x^{1/4}}e^{-2x^{3/2}/(3\varepsilon)}
  \left(1+O(\varepsilon/x^{3/2})\right).
$$
当 $x<0$ 且 $|x|/\varepsilon^{2/3}\to+\infty$，
$$
y_\varepsilon(x)
=\frac{\varepsilon^{1/6}}{\sqrt\pi\,|x|^{1/4}}
  \left(\sin\!\left(\frac{2|x|^{3/2}}{3\varepsilon}+\frac{\pi}{4}\right)
                  +O(\varepsilon/|x|^{3/2})\right).
$$

**证明。** 将 $x=\varepsilon^{2/3}s$ 代入方程，两边都含同一因子 $\varepsilon^{2/3}$，所得正是 Airy 方程；唯一衰减方向由推论 20.3 给出。两侧展开分别为定理 20.2、21.2 的直接代入。左侧误差是括号内的加法误差，不能改称在每个节点附近都相对很小。右端规范了一个衰减幅度；左端与它相比的前因子为两倍，并具有固定的 $\pi/4$ 相位偏移。这里用的是精确线性系数，任意变号系数若要沿用这个连接式，须另证缩放余项和匹配范围。

## 习题

<div data-mb-exercise="ch21-ex01">

**练习 21.1。** 对 $\phi(u)=u^3/3-u$，直接验证两处局部二次化，并分别对振幅 $1$ 与 $u$ 算出左、右驻点处的有效振幅。说明导数主项为何用的是相减而非相加。

</div>

<div data-mb-exercise="ch21-ex02">

**练习 21.2。** 令 $F(\theta)=\sqrt\pi X^{1/4}\operatorname{Ai}(-X)$，其中 $\theta=2X^{3/2}/3+\pi/4$。从两条渐近式求 $dF/d\theta$ 的主项。证明对充分大的正整数 $k$，在 $|\theta-k\pi|\le\pi/4$ 恰有一个零点；求其 $X$ 与 $\bigl(3\pi(k-1/4)/2\bigr)^{2/3}$ 的差的数量级上界。

</div>

<div data-mb-exercise="ch21-ex03">

**练习 21.3。** 求解 $\varepsilon^2y''=\alpha(x-x_*)y$ 的右侧衰减方向，$\alpha>0$。写出所选 Airy 归一化在转折点两侧主项的振幅因子、右侧衰减指数和左侧相位。

</div>

<div data-mb-exercise="ch21-ex04">

**练习 21.4。** 对推论 21.3 的方程，改以 $y(0)=1$ 归一右侧衰减解。求 $y'(0)$，并写出它随 $\varepsilon\downarrow0$ 的尺度。

</div>

<div data-mb-exercise="ch21-ex05">

**练习 21.5。** 设 $u(X)=\operatorname{Ai}(-X)$。证明在任两个相邻的正 $X$ 零点之间，$u'$ 恰有一个零点。对充分靠右的相邻相位窗，给出这个临界点相位的误差阶。

</div>

[本章习题解答](SOLUTIONS.md#第二十一章)
