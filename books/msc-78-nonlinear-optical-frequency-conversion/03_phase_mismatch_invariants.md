# 第三章　相位失配怎样限制最高转换率

在有失配的模型里，二倍频振幅不会只是把相位匹配的增长曲线沿距离拉长。随着两模的相对相位改变，给定的二倍频份额能否达到也会改变。把坐标中显式出现的传播相位移到新的包络里，可以找出一个附加的守恒量。两个守恒量合起来，就能确定从纯基频出发的第一处转换最大值。

## 3.1 吸收掉显式失配指数

令 $c(z)=b(z)e^{-i\delta z}$，则 $|c|=|b|$，完整两模方程成为
$$
a'=-i\kappa\overline a c,\qquad
c'=-\frac{i\kappa}{2}a^2-i\delta c .
$$
这是一组不显含 $z$ 的方程。沿用 $N=|a|^2+2|c|^2$，记
$$
x=|c|^2,\qquad X=\overline a^{\,2}c,\qquad
K_0=\kappa\operatorname{Re}X+\delta x.
$$

**命题 3.1（第二个守恒量）。** 对任意完整两模解，$K_0$ 恒定。

**证明。** 由上式 $x'=2\operatorname{Re}(\overline c c')=-\kappa\operatorname{Im}X$。而
$$
X'=2i\kappa|a|^2|c|^2-\frac{i\kappa}{2}|a|^4-i\delta X.
$$
头两项纯虚，故 $(\operatorname{Re}X)'=\delta\operatorname{Im}X$。于是 $K'_0=\kappa\delta\operatorname{Im}X-\delta\kappa\operatorname{Im}X=0$。$\square$

这一守恒量读到了相对相位的实部。即使两个状态有同样的 $|a|,|c|$，不同的相对相位也可以给出不同的 $K_0$，因此它补充了振幅守恒量。

## 3.2 从纯基频出发的严格上界

从 $|a(0)|=A>0,\ b(0)=0$ 出发，则 $N=A^2$、$K_0=0$。因此 $\operatorname{Re}X=-\delta x/\kappa$。由于 $|X|=(A^2-2x)\sqrt{x}$，必有
$$
|\delta|x\le \kappa(A^2-2x)\sqrt{x}.
$$
当 $x>0$ 时除以 $\sqrt{x}$，解关于 $r=\sqrt{x}$ 的二次不等式，得到
$$
0\le r\le r_*=\frac{\sqrt{\delta^2+8\kappa^2A^2}-|\delta|}{4\kappa}.
$$
在 $x=0$ 时上界也成立。若 $\delta\ne0$，$r_*<A/\sqrt2$，所以转换比例 $2|b|^2/A^2$ 有比 $1$ 更小的上界。若 $\delta=0$，这个式子给出守恒量本来就允许的 $r_*=A/\sqrt2$。

**定理 3.2（非零失配时首次达到上界）。** 若 $\delta\ne0$，在上述纯基频初值下，$x_*=r_*^2$ 在一个有限正距离处首次取得。到达它所需的距离为
$$
z_*=\int_0^{x_*}\frac{\mathrm dx}{\sqrt{x\,[\kappa^2(A^2-2x)^2-\delta^2 x]}} .
$$

**证明。** 将 $x'=-\kappa\operatorname{Im}X$ 平方，并用 $K_0=0$ 代入 $X$ 的实部，得到
$$
(x')^2=x\,P(x),\qquad P(x)=\kappa^2(A^2-2x)^2-\delta^2x.
$$
在 $x\in[0,A^2/2]$，有 $P'(x)=-4\kappa^2(A^2-2x)-\delta^2<0$。$P(0)>0$，$P(A^2/2)<0$，所以唯一的零点是由上界公式得到的 $x_*$，且它是单根。

初始的 $c'(0)=-i\kappa a(0)^2/2\ne0$，由光滑性 $x'(z)=2|c'(0)|^2 z+O(z^2)$，故 $x$ 在充分小的正距离上严格增加。只要 $0<x<x_*$，其导数无法转号，于是 $x'=\sqrt{xP(x)}$。在 $x=0$ 附近分母的量级是 $\sqrt{x}$；在 $x=x_*$ 附近因单根性质，分母的量级是 $\sqrt{x_*-x}$。因此所列积分有限。

沿首次上升段分离变量，从 $0$ 到当前 $x$ 的积分等于传播距离。若上升可以持续到任意 $z$，这个积分也不可能超过 $z_*$，产生矛盾。若上升段在有限距离结束而 $x$ 仍在 $(0,x_*)$，全局光滑解与正导数又允许上升继续。因此该段在 $x=x_*$ 结束，距离就是所列积分。$\square$

取 $A=\kappa=1$、$|\delta|=1$。有 $r_*=1/2$，因此第一处最大转换比例为 $1/2$。把 $\delta$ 变大时，可以把上界写成
$$
r_*=\frac{2\kappa A^2}{\sqrt{\delta^2+8\kappa^2A^2}+|\delta|}.
$$
这使衰减率更清楚。对这种纯基频初值，强失配时可达到的二倍频幅值按 $1/|\delta|$ 下降，其平方份额按 $1/\delta^2$ 下降。

## 习题

<div data-mb-exercise="ch03-ex01">

**练习 3.1。** 取 $A=\kappa=1,\delta=1$，分别求 $r_*$、$x_*$ 与第一处最大转换比例。

</div>

<div data-mb-exercise="ch03-ex02">

**练习 3.2。** 将练习 3.1 的 $\delta$ 换成 $-1$。比较第一处最大值及到达距离，并说明在给定 $x$ 时 $X$ 的实部如何改变。

</div>

<div data-mb-exercise="ch03-ex03">

**练习 3.3。** 使用 $r_*$ 的有理化表达，证明 $r_*\le\kappa A^2/|\delta|$，并求 $|\delta|\to\infty$ 时 $|\delta|r_*$ 的极限。

</div>

<div data-mb-exercise="ch03-ex04">

**练习 3.4。** 在练习 3.1 的参数下直接写出 $P(x)$，分解其因式，并验证第一次到达上界的积分在两个端点都收敛。

</div>

<div data-mb-exercise="ch03-ex05">

**练习 3.5。** 对任意初值，保留守恒常量 $N,K_0$，用 $|X|$ 的表达给出任一距离处的 $x$ 必须满足的约束。对 $a(0)=1,c(0)=1,\kappa=\delta=1$ 核对该约束在初始处是否取等。

</div>

[本章习题解答](SOLUTIONS.md#第三章)
