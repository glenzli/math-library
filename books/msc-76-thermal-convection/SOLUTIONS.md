# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

代入 $P_b(z)=\mathrm{Ra}(z-z^2/2)$，得 $P_b(1)-P_b(0)=\mathrm{Ra}/2$。由 $T_b=1-z$，有 $-\partial_zT_b=1$。在这种无量纲表示中，线性温度剖面的传导热通量向上，且大小不随高度变化。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

取 $u=-(m\pi/k)\sin(kx)\cos(m\pi z)$。$\partial_xu=-m\pi\cos(kx)\cos(m\pi z)$ 正好抵消 $\partial_z w$。在 $z=0,1$ 上，$w$ 与 $\partial_z u$ 都含因子 $\sin(m\pi z)=0$。当 $\theta=2w$ 时，
$$
I=2\int_0^L\cos^2(kx)\,\mathrm dx\int_0^1\sin^2(m\pi z)\,\mathrm dz
=2\cdot\frac L2\cdot\frac12=\frac L2 .
$$

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

令 $\mathbf u=0$、$\theta=\delta e^{-\pi^2t}\sin(\pi z)$。它满足 $\theta_t=\theta_{zz}$、两个零温度扰动边界值及初值。竖直动量由 $\partial_zp=\mathrm{Ra}\theta$ 平衡，所以可取
$$
p(t,z)=-\frac{\mathrm{Ra}\,\delta}{\pi}e^{-\pi^2t}\cos(\pi z).
$$
$p$ 与 $x$ 无关使水平动量也成立。即便有温度扰动，纯高度变化的浮力仍可由压力平衡。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

当 $\mathrm{Ra}=0$，$\frac{1}{2\mathrm{Pr}}\frac{\mathrm d}{\mathrm dt}\|\mathbf u\|_2^2=-\|\nabla\mathbf u\|_2^2\le0$，所以动能不会增加。$\theta$ 初始恒为零使 $\nabla\theta$、$\Delta\theta$ 都为零，温度方程给出 $\partial_t\theta|_{t=0}=w|_{t=0}$。速度仍能扰动温度，而温度此时不向速度回馈浮力。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

由无散条件，
$$
\partial_z\int_0^L w(x,z)\,\mathrm dx
=-\int_0^L\partial_xu(x,z)\,\mathrm dx=0
$$
因为 $u$ 水平周期。该积分在底壁为零，所以每个高度都等于零。若 $\theta=\theta(z)$，对 $I=\int_0^1\theta(z)(\int_0^Lw\,\mathrm dx)\,\mathrm dz$ 先积内层，得 $I=0$。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

$a^2=\pi^2+(2\pi)^2=5\pi^2$，所以临界值为 $(5\pi^2)^3/\pi^2=125\pi^4$。对应的复水平速度为 $u=-\frac{2}{i}W(t)e^{i\pi x}\cos(2\pi z)$，取实部或虚部后使用。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

$\mathrm{Pr}=1$ 时特征式为 $(s+a^2)^2=\mathrm{Ra}\,k^2/a^2$，两个根是 $-a^2\pm\sqrt{\mathrm{Ra}\,k^2/a^2}$。在给定算例里 $a^2=2\pi^2$，根号项为 $3\pi^2$，故正根是 $s=\pi^2$。由温度振幅式 $s\Theta=W-a^2\Theta$，有 $W/\Theta=s+a^2=3\pi^2$。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

当 $s=0$，温度式是 $W=a^2\Theta$，给出比例 $a^2:1$。动量振幅右端成为 $-a^4\Theta+(\mathrm{Ra}k^2/a^2)\Theta$。在 $\mathrm{Ra}=a^6/k^2$ 处两个系数正好抵消，故该非零静态线性模确实存在。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

$k=0$ 时无散性与壁面条件给出 $w=0$。温度解为 $T_1e^{-\pi^2t}\sin(\pi z)$，水平速度解为 $U_0+U_1e^{-\mathrm{Pr}\pi^2t}\cos(\pi z)$。两者满足各自的扩散方程及壁条件。温度非恒定分量的衰减率为 $\pi^2$，水平速度的对应率为 $\mathrm{Pr}\pi^2$。哪一个衰减更快取决于 $\mathrm{Pr}$ 相对 $1$ 的大小。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

压力记为 $p=-(\mathrm{Ra}m\pi/a^2)\Theta e^{ikx}\cos(m\pi z)$，所以 $-\partial_z p$ 的正弦系数为 $-(\mathrm{Ra}m^2\pi^2/a^2)\Theta$。再加浮力系数 $\mathrm{Ra}\Theta$ 后，得到 $\mathrm{Ra}k^2\Theta/a^2$。扩散给出 $-a^2W$，故恢复 $\dot W/\mathrm{Pr}=-a^2 W+\mathrm{Ra}k^2\Theta/a^2$。竖直速度的正弦在壁上为零，水平速度的余弦对 $z$ 求导后含相同的正弦，故自由滑移条件也满足。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

最小点条件为 $k^2=m^2\pi^2/2=2\pi^2$，所以正波数为 $k=\sqrt2\pi$，水平波长为 $2\pi/k=\sqrt2$。最小临界值是 $27m^4\pi^4/4=108\pi^4$。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

允许的正波数是 $\pi,2\pi,\ldots$。对每个 $k$，$m=1$ 时临界值最小；在 $m=1$ 时，允许的所有正波数均大于 $\pi/\sqrt2$，落在上升支，因此最小值出现在 $k=\pi$，为 $8\pi^4$。它和连续临界值之比为 $8/(27/4)=32/27$。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

两个正波数为 $\pi/2$、$\pi$。对 $m=1$，相应临界值分别为
$$
\frac{(5\pi^2/4)^3}{\pi^2/4}=\frac{125}{16}\pi^4,\qquad 8\pi^4.
$$
前一个较小。第三个及更大的波数都落在 $m=1$ 的上升支，且大于第二个波数，故其临界值都高于第二个。增加 $m$ 会在每个波数上提高临界值，所以全局最小值已在 $k=\pi/2,m=1$ 找到。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

$L=2$ 时 $\lambda=\min\{\pi^2,\pi^2\}=\pi^2$。又 $\min(1,\mathrm{Pr})=1$，且 $1-\sqrt{\mathrm{Ra}/\mathrm{Ra}_{c,L}}=1/2$。因此指数速率为 $2\pi^2\cdot1\cdot(1/2)=\pi^2$，所得界为 $\mathscr E(t)\le\mathscr E(0)e^{-\pi^2t}$。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

在该单模态上有 $D_u=(a^4/k^2)\|w\|_2^2$，而 $\theta=w/a^2$ 给出 $D_\theta=\|w\|_2^2/a^2$。因 $\mathrm{Ra}_{c,L}=a^6/k^2$，二者恰满足 $D_u=\mathrm{Ra}_{c,L}D_\theta$。再算
$$
I=\|w\|_2^2/a^2=\sqrt{D_uD_\theta/\mathrm{Ra}_{c,L}},
$$
即引理的等号良好。它只说明线性耦合和能量估计在这个方向达到临界。具体取 $w=W_0\cos(kx)\sin(m\pi z)$ 且 $W_0\ne0$，补上 $u=-(m\pi/k)W_0\sin(kx)\cos(m\pi z)$ 后，会得到
$$
\mathbf u\cdot\nabla\theta
=\frac{m\pi W_0^2}{a^2}\sin(m\pi z)\cos(m\pi z).
$$
它在域内并非恒零，故这个临界线性模态并不满足完整非线性静态温度方程。

</div>
