# 第三十一章　信号已经到了，为什么曲线还能平滑得像什么都没发生

上一章证明，松弛谱的总量可以有限，而按松弛速率加权的一阶矩却无穷。前者让信号有有限的最早到达时间，后者可能抹掉通常用来识别到达的跳跃。要说明两件事能在同一个材料里同时发生，下面构造一个确有正松弛谱的模型，并把边界阶跃从拉普拉斯变换完整反解出来。它的前沿之后立即非零，但在刚到达的瞬间，曲线比任何时间幂都小。

## 31.1　先证明这个可以算的模量真来自正谱

取 $G_0>0,\ b>0$，其中 $b$ 的量纲为时间的负二分之一幂。令平衡模量 $G_\infty=0$，考虑拉普拉斯域模量
$$
             M(s)=G_0\left(\frac{\sqrt{s}}{\sqrt{s}+b}\right)^2
                        \qquad(s>0).
\tag{31.1}
$$
它不是任意塞进波方程的色散式。令 $H(s)=M(s)/s=G_0/(b+\sqrt{s})^2$；它所对应的正谱为
$$
                     \mu(dr)=\frac{2G_0 b\sqrt r}{\pi(r+b^2)^2}\,dr .
\tag{31.2}
$$
为证明，先用部分分式积分（等参数处取连续极限）
$$
             \frac{2}{\pi}\int_0^\infty
                       \frac{y^2}{(y^2+b^2)(y^2+s)}\,dy
                        =\frac1{b+\sqrt s}.
$$
对两边取 $-G_0\partial_b$，再令 $r=y^2$，就得到 $H(s)=\int(s+r)^{-1}\,\mu(dr)$。在任意固定的 $b>0$ 邻域内，积分对 $b$ 的导数在零端及无穷端都由可积函数控制，故这一求导合法。乘回 $s$ 即为上一章的 $M(s)$。令 $s\to+\infty$，用单调收敛得 $\int \mu=G_0$；但 $\mu$ 在大 $r$ 处的密度与常数倍的 $r^{-3/2}$ 渐近等价，故 $\int r\,d\mu=\infty$。这个例子明确满足瞬时模量有限，而不是靠无穷大的模量换取连续的前沿。

## 31.2　从平方根因子反解出阶跃响应

设 $c_\infty=\sqrt{G_0/\rho}$，由 (30.3) 得 $B(s)=(s+b\sqrt s)/c_\infty$。令 $\tau_x=x/c_\infty$、$a_x=b\tau_x$，对单位速度阶跃，固定 $x>0$ 有
$$
           \widetilde v(x,s)=\frac1s\,e^{-\tau_xs}e^{-a_x\sqrt{s}}.
\tag{31.3}
$$

**定理 31.1（有限到达时间，连续的最前沿）。** 记 $\operatorname{erfc}(z)=2\pi^{-1/2}\int_z^\infty e^{-y^2}dy$。式 (31.3) 的阶跃响应是
$$
     v(x,t)=
     \begin{cases}
     0,&t\le\tau_x,\\[1mm]
     \operatorname{erfc}\!\left(\dfrac{a_x}{2\sqrt{t-\tau_x}}\right),
             &t>\tau_x .
     \end{cases}
\tag{31.4}
$$
所以它没有跳跃，却在每个 $t>\tau_x$ 严格为正。

**证明。** 对 $a>0$，函数 $\operatorname{erfc}(a/(2\sqrt t))$ 从 $t=0^+$ 时的零值出发，导数为 $a(2\sqrt\pi)^{-1}t^{-3/2}e^{-a^2/(4t)}$。在其拉普拉斯积分中令 $y=a/(2\sqrt t)$，得
$$
 \frac2{\sqrt\pi}\int_0^\infty e^{-y^2-\beta^2/y^2}\,dy,\qquad
                                  \beta=a\sqrt s/2 .
$$
设上述未归一的积分为 $K(\beta)$。对 $\beta>0$ 微分并在含 $y^{-2}$ 的积分内令 $z=\beta/y$，得到 $K'=-2K$；又由支配收敛，$K(0)=\sqrt\pi/2$。故导数的变换为 $e^{-a\sqrt s}$，原函数的变换再除以 $s$。取 $a=a_x$ 并加上延迟 $\tau_x$，由拉普拉斯变换的唯一性即得 (31.4)。余误差函数的正性和无穷远极限给在前沿后的严格正值及到达时的连续性。$\square$

## 31.3　到达了，但仪器还可能在等

令 $T=t-\tau_x>0$。对 $\operatorname{erfc}$ 的积分分部一次，得 $z\to\infty$ 时 $\operatorname{erfc}(z)\sim e^{-z^2}/(\sqrt{\pi}z)$，所以
$$
           v(x,\tau_x+T)\sim
             \frac{2\sqrt{T}}{a_x\sqrt\pi}\exp\!\left(-\frac{a_x^2}{4T}\right)
                      \qquad(T\downarrow0).
\tag{31.5}
$$
真正的支撑边界仍以 $c_\infty$ 前进，但是边界右边一小段可以弱到难以测出。若仪器只在振幅达到最终值的一定比例后才报告「到达」，便会读到比 $\tau_x$ 晚的时间。式 (31.4) 可以把这个阈值延迟单独算出来，不能把它解释成最前沿走得更慢。

同一模型的频域量也有一个可核验的签名：延拓到 $s=i\omega$，$\omega>0$，平方根用从右半平面延续的主支。因为 $\sqrt{i\omega}=(1+i)\sqrt{\omega/2}$，正弦稳态随距离的振幅衰减率为 $\operatorname{Re}B(i\omega)=b\sqrt{\omega/2}/c_\infty$，相位滞后空间斜率为 $\operatorname{Im}B(i\omega)=\omega/c_\infty+b\sqrt{\omega/2}/c_\infty$。高频的附加衰减无上界，仍比 $\omega$ 本身慢；与前一章判据和 (31.4) 的有限、平滑前沿一致。这是在同一理想材料中的解析结果，不能用来替代实际宽频测量。

## 习题

<div data-mb-exercise="ch31-ex01">

**31.1　正谱的两个端点不同。** 从 (31.2) 直接核对其总量和一阶矩。再用 $r\downarrow0$ 的谱密度首项，计算 $G(t)=\int e^{-rt}\,\mu(dr)$ 在 $t\to\infty$ 的渐近首项。

</div>

<div data-mb-exercise="ch31-ex02">

**31.2　阶跃与冲激不要颠倒。** 写出 $x>0$ 时 (31.4) 的时间导数，包括到达点是否有 Dirac 质量；计算它的时间积分与拉普拉斯变换。

</div>

<div data-mb-exercise="ch31-ex03">

**31.3　有限阈值会报出怎样的延迟。** 对给定 $q\in(0,1)$，求第一次满足 $v(x,t)=q$ 的时刻。比较这个时刻中的 $x$ 依赖和支撑边界的 $x$ 依赖。

</div>

<div data-mb-exercise="ch31-ex04">

**31.4　幅值与相位的距离规律。** 若 $x=0$ 的稳态边界速度为 $\cos(\omega t)$，用 (31.3) 对应的传播因子写出 $x>0$ 的稳态振荡。倍进距离使振幅平方比和相位滞后各怎样变化？

</div>

<div data-mb-exercise="ch31-ex05">

**31.5　分开两段传播，延迟怎样相加。** 取 $x_1,x_2>0$。把两段的冲激响应在时间上卷积，证明等于一段长度 $x_1+x_2$ 的冲激响应。结合 (31.4) 说明计时阈值的延迟是否也能把两段各自的值直接相加。

</div>

[查看习题解答](SOLUTIONS.md#第三十一章)
