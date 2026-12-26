# 第二章　哪一种扰动会让传导态出现对流卷

在传导态上叠加一条水平方向的正弦扰动，并让壁面的竖直速度保持为零。若以相同的水平波长重复这股扰动，温度和速度的振幅随后可能一起增大，也可能回落。本章先从方程中消掉压力，再对每个波长写出两个振幅的耦合系统，以区分临界、衰减和增长。没有水平起伏的情况需要另算，因为此时无散条件已固定了竖直速度。

## 2.1 从竖直速度消掉压力

在线性化中舍去 $\mathbf u\cdot\nabla\mathbf u$ 与 $\mathbf u\cdot\nabla\theta$ 两个二次项，保留
$$
\mathrm{Pr}^{-1}\partial_t\mathbf u=-\nabla p+\Delta\mathbf u+\mathrm{Ra}\theta e_z,\qquad
\partial_t\theta=\Delta\theta+w,\qquad \nabla\cdot\mathbf u=0.
$$
对动量方程取散度，得到 $\Delta p=\mathrm{Ra}\,\partial_z\theta$。竖直动量方程再取一次 Laplace 算子，
$$
\mathrm{Pr}^{-1}\partial_t\Delta w=-\partial_z\Delta p+\Delta^2 w+\mathrm{Ra}\Delta\theta
=\Delta^2 w+\mathrm{Ra}\,\partial_x^2\theta.
$$
这个消去过程没有对温度做额外边界假设。速度壁条件给出 $w=0$ 与 $\partial_z^2w=0$，后者由 $\partial_z w=-\partial_x u$ 再对 $z$ 求导并使用 $\partial_z u=0$ 得到。

## 2.2 每个非零水平波数有两个振幅

取非零允许波数 $k=2\pi j/L$，其中 $j\in\mathbb Z\setminus\{0\}$，取竖直模态 $m\in\mathbb N$。令 $a^2=k^2+m^2\pi^2$，使用
$$
w=W(t)e^{ikx}\sin(m\pi z),\qquad
\theta=\Theta(t)e^{ikx}\sin(m\pi z).
$$
该形式满足温度和竖直速度的壁条件。由无散性可取
$$
u=-\frac{m\pi}{ik}\,W(t)e^{ikx}\cos(m\pi z),
$$
它的竖直导数在上下壁为零。复表示只是算模态的记号，取实部或虚部得到实场。

**定理 2.1（线性增长与临界值）。** 上述模态有振幅系统
$$
\frac{\dot W}{\mathrm{Pr}}=-a^2 W+\frac{\mathrm{Ra}\,k^2}{a^2}\Theta,\qquad
\dot\Theta=W-a^2\Theta.
$$
它存在增长率 $s>0$ 的指数模态，当且仅当 $\mathrm{Ra}>a^6/k^2$。若 $\mathrm{Ra}<a^6/k^2$，两个增长率均严格为负。等号时，一个增长率为零，另一个为 $-(\mathrm{Pr}+1)a^2$。

**证明。** 在模态上 $\Delta=-a^2$，$\partial_x^2=-k^2$，代入消去压力后的方程即得振幅系统。反过来，该系统给出的速度与温度能重建原线性系统，取压力
$$
p=-\frac{\mathrm{Ra}\,m\pi}{a^2}\Theta(t)e^{ikx}\cos(m\pi z)
$$
即可。直接求导核对 $\Delta p=\mathrm{Ra}\partial_z\theta$，并用振幅第一式核对两个动量分量。

指数形式 $W,\Theta$ 都乘 $e^{st}$ 时，特征方程是
$$
(s+\mathrm{Pr}\,a^2)(s+a^2)
-\frac{\mathrm{Pr}\,\mathrm{Ra}\,k^2}{a^2}=0.
$$
它的根为实数，因为判别式是 $(\mathrm{Pr}-1)^2a^4+4\mathrm{Pr}\,\mathrm{Ra}\,k^2/a^2>0$。两根和为 $-(\mathrm{Pr}+1)a^2<0$，根积为 $\mathrm{Pr}(a^4-\mathrm{Ra} k^2/a^2)$。当 $\mathrm{Ra}$ 低于临界值时，积为正且和为负，两个根都为负；高于临界值时积为负，恰有一个正根。在临界值处乘积为零，得到所述的两个根。$\square$

若 $k=0$，水平无变化，无散条件变成 $\partial_z w=0$，又有壁面 $w=0$，所以 $w$ 恒为零。温度扰动此时只作一维热扩散。水平速度作 Neumann 边值的热扩散，唯一不衰减的水平平均分量是常数速度。这一模式的分析使用原方程，临界公式的分母 $k^2$ 只对非零波数使用。

## 2.3 同一热驱动下选择不同波长

取 $m=1$，比较两种水平波数。若 $k=\pi$，则 $a^2=2\pi^2$，临界为 $8\pi^4$。若 $k=\pi/\sqrt2$，则 $a^2=3\pi^2/2$，临界为 $27\pi^4/4$。选择允许这两个波数的各自周期，第二种波长先进入增长区间。给定一个固定水平周期时，不一定含有每一个可供比较的波数，第三章会把连续波数与有限周期的选择分别算出。

## 习题

<div data-mb-exercise="ch02-ex01">

**练习 2.1。** 取水平波数 $k=\pi$ 和竖直模态 $m=2$。求 $a^2$、对应临界 Rayleigh 数，以及给定 $W$ 时水平速度的模态表达。

</div>

<div data-mb-exercise="ch02-ex02">

**练习 2.2。** 在 $\mathrm{Pr}=1$ 时求特征方程的两个根。对 $k=\pi,m=1,\mathrm{Ra}=18\pi^4$ 求正增长率，并给出对应的 $W/\Theta$。

</div>

<div data-mb-exercise="ch02-ex03">

**练习 2.3。** 固定非零 $k,m$。在临界值处写出零增长率的振幅比例 $W:\Theta$，核对第一条振幅方程也满足。

</div>

<div data-mb-exercise="ch02-ex04">

**练习 2.4。** 在 $k=0$ 的线性问题中取 $u(t=0,z)=U_0+U_1\cos(\pi z)$、$\theta(t=0,z)=T_1\sin(\pi z)$。求整个时间的 $u,\theta,w$，并比较速度与温度中非恒定分量的衰减率。

</div>

<div data-mb-exercise="ch02-ex05">

**练习 2.5。** 将定理 2.1 证明中的压力式代回竖直动量方程，按 $e^{ikx}\sin(m\pi z)$ 的系数验证恢复的第一条振幅方程。说明壁面的自由滑移条件怎样从模态形式读出。

</div>

[本章习题解答](SOLUTIONS.md#第二章)
