# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

正的二倍频项由 $a$ 项与自身相乘，得到 $a^2 e^{i(2k_1z-2\omega t)}$。正基频项来自 $b$ 项与基频共轭，交叉乘积计两次，得到 $2\bar a b e^{i((k_2-k_1)z-\omega t)}$。前者除以二倍频载波得到 $e^{i(2k_1-k_2)z}$；后者除以基频载波得到 $e^{i(k_2-2k_1)z}$，所以符号相反。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

$\delta=0$ 时，$b_{\rm fix}=-\tfrac{i\kappa}2 a_0^2 z=-iz$。因此 $2|b_{\rm fix}|^2=2z^2$，在 $z=\sqrt2$ 首次等于 $A^2=4$。此距离对应近似模型的读数，完整模型的基频仍参与演化。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

失配积分为 $(e^{3iz}-1)/(3i)$。由于系数非零，第一次正零点是 $z=2\pi/3$。中点 $z=\pi/3$ 时，积分的分子是 $e^{i\pi}-1=-2$，故积分模为 $2/3$，二倍频振幅模为 $\kappa|a_0|^2/3$。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

由 $N=|a|^2+2|b|^2$，有 $0\le2|b|^2\le N$。若在某点取等号 $2|b|^2=N$，则 $a=0$。从该点出发，$a$ 恒取零而 $b$ 恒等于该点的值，两个方程的右侧都为零。初值唯一性说明这一完整解不会再从该状态产生基频。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

$|a-a_0|\le z^2/4=1/16$，$|b-b_{\rm fix}|\le z^3/12=1/96$。失配指数的模为 $1$，证明中的上界在任意 $\delta$ 都成立。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

令 $u=\kappa A z/\sqrt2$。把实初值解应用相位变换，得到
$$
a(z)=e^{i\pi/3}A\operatorname{sech}u,\qquad
b(z)=e^{2i\pi/3}\frac{-iA}{\sqrt2}\tanh u.
$$
两模的模、模平方和转换比例均与实初值时相同。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

令 $\tanh^2(z/\sqrt2)=3/4$。在 $z\ge0$ 的上升段，$\tanh(z/\sqrt2)=\sqrt3/2$，故
$$
z=\sqrt2\operatorname{artanh}(\sqrt3/2).
$$
反双曲正切的自变量小于 $1$，所以该距离有限。单调性使它为第一次达到所求比例的距离。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

令 $u=\kappa A z/\sqrt2$。由 $\tanh u=u-u^3/3+O(u^5)$ 得
$$
b(z)=-i\frac{\kappa A^2}{2}z+i\frac{\kappa^3 A^4}{12}z^3+O(z^5).
$$
固定基频解正是其中的线性项，差的首项为 $i\kappa^3A^4 z^3/12$。其系数模等于命题 1.2 的三次误差界系数，说明这个上界在小距离给出了正确的首阶常数。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

此时 $s_0=\sqrt2$、$r_0=-1$、$N=2+2=4$，故 $C=\sqrt2$。$r(z)=\sqrt2\tanh(\sqrt2 z+\operatorname{artanh}(-1/\sqrt2))$。它在
$$
z=\frac{\operatorname{artanh}(1/\sqrt2)}{\sqrt2}
$$
处首次为零。由守恒 $s^2+2r^2=4$ 以及 $s>0$，该处基频振幅为 $2$。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

公式给出 $a\to0$、$b\to-iA/\sqrt2$。在该状态下两方程的右侧均为零，所以它是平衡点。对每个有限 $z$，$a=A\operatorname{sech}(\kappa A z/\sqrt2)>0$，因而没有到达该点。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

代入 $r_*=(\sqrt{1+8}-1)/4$，得 $r_*=1/2$，所以 $x_*=1/4$。在第一处最大值，转换比例为 $2x_*/A^2=1/2$。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

$x_*$ 只依赖 $|\delta|$，首达距离积分的多项式 $P$ 也只依赖 $\delta^2$。因此两个失配符号给出同一最大值与同一首达距离。由 $K_0=0$ 得 $\operatorname{Re}X=-\delta x/\kappa$，因此固定 $x$ 读数时，$\operatorname{Re}X$ 取相反数。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

当 $\delta\ne0$，有理化后的分母至少为 $2|\delta|$，所以 $r_*\le\kappa A^2/|\delta|$。又
$$
|\delta|r_*=\frac{2\kappa A^2}{\sqrt{1+8\kappa^2A^2/\delta^2}+1}
\longrightarrow\kappa A^2.
$$

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

$P(x)=(1-2x)^2-x=1-5x+4x^2=(1-x)(1-4x)$。积分为 $\int_0^{1/4}[x(1-x)(1-4x)]^{-1/2}\,\mathrm dx$。在零端，$1-x$ 与 $1-4x$ 远离零，被积函数受常数乘 $x^{-1/2}$ 控制；在另一端，$x$、$1-x$ 远离零，$1-4x=4(1/4-x)$，被积函数受常数乘 $(1/4-x)^{-1/2}$ 控制。两个控制函数在相应有限邻域均可积。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

由 $|a|^2=N-2x$，必须有 $0\le x\le N/2$，而 $|X|=|a|^2|c|=(N-2x)\sqrt x$。所以
$$
|K_0-\delta x|=\kappa|\operatorname{Re}X|
\le\kappa(N-2x)\sqrt x.
$$
给定初值有 $N=3,x=1,X=1,K_0=2$。左侧为 $|2-1|=1$，右侧为 $(3-2)\sqrt1=1$，故初始处取等。

</div>
