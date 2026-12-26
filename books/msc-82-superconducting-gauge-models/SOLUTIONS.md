# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

$\nabla\psi=2i e^{ix}(1,0)$，所以 $D_A\psi=2i e^{ix}(1,-a)$。乘以 $\overline\psi=2e^{-ix}$ 后取虚部得 $J=(4,-4a)$。梯度项为 $2(1+a^2)$，势能项为 $\kappa(4-1)^2/4=9\kappa/4$，因 $A$ 为常量且 $h=0$，磁能项为零。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

新场为 $\psi'=e^{imx}$、$A'=(m,0)$，故 $\nabla\psi'=i(m,0)e^{imx}$，减去 $iA'\psi'$ 正好得到零。若 $x$ 按 $2\pi$ 周期识别，$e^{im(x+2\pi)}=e^{imx}$ 等价于 $e^{2\pi im}=1$，即 $m\in\mathbb Z$。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

令区域面积为 $S>0$。限制能量是 $\mathcal E(u)=S\kappa(u^2-1)^2/4$，导数为 $S\kappa u(u^2-1)$，所以驻点是 $u=0,\pm1$。两点 $\pm1$ 的能量为零而且全局最小；$0$ 的能量为 $S\kappa/4$，在此一参数切片上是一个严格局部最大点，因为当 $0<|u|<1$ 时 $(u^2-1)^2<1$。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

对每个 $j$ 有
$$
\partial_j(\overline\psi D_{A,j}\psi)
=\overline{D_{A,j}\psi}\,D_{A,j}\psi+\overline\psi D_{A,j}^2\psi,
$$
因为在右边展开时，两项含 $iA_j\overline\psi D_{A,j}\psi$ 的贡献相消。取和后再取虚部，第一项都是实数，故 $\nabla\cdot J=\operatorname{Im}(\overline\psi\sum_jD_{A,j}^2\psi)$。由驻定方程，后者是 $\kappa(|\psi|^2-1)|\psi|^2$ 的虚部，为零。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

$B=\partial_x A_y=x+b$，所以 $B-h=b$ 为常数，$C^*(B-h)=0$。零序参量给出 $D_A\psi=0$、$J=0$，使第二条驻定方程成立。第一条也成立，因为二阶协变导数为零且势能导数含因子 $\psi=0$。这只核对了内部紧支变分的驻定条件。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

解 $b e^{-x}=b/2$ 得 $x=\log2$。又 $J_y=-B'=be^{-x}$，故 $\int_0^\infty J_y(x)\,\mathrm dx=b$。电流环流的方向由 $b$ 的符号确定，这里沿正 $y$ 方向。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

$\cosh(\log3)=(3+1/3)/2=5/3$，$\sinh(\log3)=(3-1/3)/2=4/3$。故 $B(0)=3b/5$，$J_y(L)=-4b/5$，$J_y(-L)=4b/5$。两侧电流大小相同、方向相反。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

当 $b=2$，最小点为 $a_0=-2e^{-x}$。积分项为 $\frac12\int_0^\infty8e^{-2x}\,\mathrm dx=2$，边界项为 $2(-2)=-4$，所以最小值为 $-2$。令 $v=c e^{-2x}$，由命题得到超出最小值的量
$$
\frac12\int_0^\infty (v^2+(v')^2)\,\mathrm dx
=\frac12\int_0^\infty5c^2e^{-4x}\,\mathrm dx=\frac{5c^2}{8}.
$$

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

一般解 $B=u\cosh x+v\sinh x$ 在 $L$ 与 $-L$ 处的边值相加给出 $2u\cosh L=b_++b_-$，相减给出 $2v\sinh L=b_+-b_-$。因为 $L>0$，可得唯一解
$$
B(x)=\frac{b_++b_-}{2\cosh L}\cosh x
+\frac{b_+-b_-}{2\sinh L}\sinh x.
$$
中心磁场为第一个系数，故为零当且仅当 $b_++b_-=0$。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

常模 $\rho_0$ 给出 $B''=\rho_0^2 B$。无穷远有界排除 $e^{\rho_0x}$，边值 $b$ 选出 $B=b e^{-\rho_0x}$。对 $b\ne0$，令 $B=b/2$ 得 $x=(\log2)/\rho_0$，所以 $\rho_0$ 越大，达到相同比例衰减的深度越小。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

逆时针单位圆参数为 $(\cos t,\sin t)$，$0\le t\le2\pi$，所以 $\psi=e^{it}$，累计相位变化 $2\pi$，绕行数为 $1$。$J/|\psi|^2$ 沿切向的读数是 $1$，沿整圈积分为 $2\pi$。调换方向后，两个量都变号，分别为 $-1$ 和 $-2\pi$。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

$5/4$ 最近的整数是 $1$，且 $\log(R/r_0)=1$，故最小能量为 $\pi(1-5/4)^2=\pi/16$。其电流是 $(1-5/4)e_\vartheta/r=-e_\vartheta/(4r)$，沿任一逆时针同心圆的环量为 $2\pi(1-5/4)=-\pi/2$。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

相位的径向导数是 $\lambda/r$，角向导数是 $m$。将它们代入极坐标能量，得到
$$
\frac12\int_{r_0}^R\int_0^{2\pi}
\big[\lambda^2+(m-\alpha)^2\big]\,\frac{\mathrm d\vartheta\,\mathrm dr}{r}
=\pi[\lambda^2+(m-\alpha)^2]\log(R/r_0).
$$
$R>r_0$ 使对数为正，因此只有 $\lambda=0$ 时达到该绕行类的下界。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

离 $-1/2$ 最近的整数是 $-1,0$，分别给出 $m-\alpha=-1/2$ 和 $1/2$。最小能量都是 $\pi\log(R/r_0)/4$，同一半径的电流大小都是 $1/(2r)$。$m=-1$ 的电流沿负角向，$m=0$ 的电流沿正角向。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

有 $B=\partial_x(bx/2)-\partial_y(-by/2)=b$，磁通为 $\pi b r^2$。在同心圆上，$|\psi|=r$、相位导数的向量为 $e_\vartheta/r$，磁势是 $(br/2)e_\vartheta$，故
$$
\oint\frac{J}{|\psi|^2}\cdot\mathrm dx
=2\pi r\left(\frac1r-\frac{br}{2}\right)=2\pi-\pi b r^2.
$$
两项相加为 $2\pi$，对应绕行数 $m=1$。相位提升与电流修正只要求曲线上 $\psi\ne0$；内域面积公式只对光滑磁势 $A$ 使用。两步都不需要在圆盘中心给 $\psi$ 定义相位。

</div>
