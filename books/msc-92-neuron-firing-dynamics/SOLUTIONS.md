# 习题解答

## 第一章　输入怎样决定下一次放电时刻

<div data-mb-solution="solution-leaky-period-with-refractory" data-mb-for="leaky-period-with-refractory">

**1.1　解。** $V_\infty=-1+3=2>V_\theta$，故 (1.2) 给出 $T=2\log((2-0)/(2-1))=2\log2$。每次放电以后需再等半个时间单位，所以稳定的事件间隔为 $2\log2+1/2$，频率是它的倒数。

</div>

<div data-mb-solution="solution-leaky-threshold-equality" data-mb-for="leaky-threshold-equality">

**1.2　解。** $V_\infty=V_\theta=1$，所以 (1.1) 给出 $V(t)=1-e^{-t}$。到阈值的距离 $V_\theta-V(t)=e^{-t}$ 随时间衰减，但在每个有限时刻都严格为正。因而没有有限首达时间。

</div>

<div data-mb-solution="solution-invert-leaky-firing-period" data-mb-for="invert-leaky-firing-period">

**1.3　解。** 目标要求实际积分时间为 $\log3$。对 $I>1$，式 (1.2) 化为 $T=\log(I/(I-1))$。于是 $I/(I-1)=3$，解得 $I=3/2$。若要总间隔为 $1/2$，就需要 $T=0$。有限 $I>1$ 时比值严格大于 $1$，所以 $T>0$；$I\le1$ 时没有持续放电。因此目标 $1/2$ 只能作为 $I\to\infty$ 的极限。

</div>

<div data-mb-solution="solution-two-constant-input-stages" data-mb-for="two-constant-input-stages">

**1.4　解。** 记换挡时刻为 $t_0=\log(4/3)$。前段有 $V(t)=2(1-e^{-t})$，故 $V(t_0)=2(1-3/4)=1/2$，尚未放电。若第二段 $I=0$，轨道为 $\frac12e^{-(t-t_0)}$，始终小于阈值。若第二段 $I=3$，轨道为 $3-\frac52e^{-(t-t_0)}$。令其等于 $1$，得到 $e^{-(t-t_0)}=4/5$。首次放电时刻为 $\log(4/3)+\log(5/4)=\log(5/3)$。

</div>

<div data-mb-solution="solution-leaky-bounded-input-event-count" data-mb-for="leaky-bounded-input-event-count">

**1.5　解。** $M=(0+3-(-1))/2=2$。两次相邻放电之间的积分阶段至少为 $(1-(-1))/2=1$，加上不应期后间隔至少为 $3/2$。若时窗内有 $N\ge1$ 次事件，从第一件到最后一件有 $N-1$ 个间隔，故 $(N-1)(3/2)\le7$，得到 $N\le5$。这个上界来自命题 1.2 采用的统一速度估计。

</div>

## 第二章　从二次方程到圆周上的放电

<div data-mb-solution="solution-quadratic-angle-chain-rule" data-mb-for="quadratic-angle-chain-rule">

**2.1　解。** 链式法则给出 $\dot\theta=2(v^2+I)/(1+v^2)$。由 $1-\cos\theta=2v^2/(1+v^2)$ 与 $1+\cos\theta=2/(1+v^2)$，得到 $\dot\theta=1-\cos\theta+I(1+\cos\theta)$。在 $\theta=0$，速度为 $2I$；在 $\theta=\pi$，因 $1+\cos\pi=0$，速度为 $2$。实变量中的输入项经过因子 $2/(1+v^2)$ 缩小，在无穷端对应的极限为零。

</div>

<div data-mb-solution="solution-quadratic-period-and-speed-range" data-mb-for="quadratic-period-and-speed-range">

**2.2　解。** $c_4(\theta)=5+3\cos\theta$，故最小值为 $2$，最大值为 $8$。由 (2.2)，实际周期 $T=\pi/\sqrt4=\pi/2$。因为 $1/8\le 1/c_4(\theta)\le1/2$，只用速度界时有 $\pi/4\le T\le\pi$。

</div>

<div data-mb-solution="solution-quadratic-zero-drive-pass" data-mb-for="quadratic-zero-drive-pass">

**2.3　解。** 当 $v(0)=-1$ 时，$v(t)=-1/(1+t)$ 永远为负且趋于零，因此没有到达无穷。当 $v(0)=2$ 时，$v(t)=2/(1-2t)$，在 $t=1/2$ 走向正无穷，从而发生一次放电。圆周的光滑延拓在 $t>1/2$ 对应 $v(t)=-1/(t-1/2)$，从负无穷进入负半轴，并在时间趋于无穷时趋近零。此后没有再穿越放电点。

</div>

<div data-mb-solution="solution-finite-reset-quadratic-period" data-mb-for="finite-reset-quadratic-period">

**2.4　解。** 有限区间的积分时间是 $\int_{-1}^1(1+v^2)^{-1}\,dv=2\arctan(1)=\pi/2$。一整周需要 $\pi$，所以相差 $\pi/2$。被省略的两段是 $\int_{-\infty}^{-1}(1+v^2)^{-1}dv$ 与 $\int_1^\infty(1+v^2)^{-1}dv$，由偶对称都等于 $\pi/4$。

</div>

<div data-mb-solution="solution-negative-drive-escape-once" data-mb-for="negative-drive-escape-once">

**2.5　解。** $v^2-4$ 的导数在 $-2$ 为 $-4$，在 $2$ 为 $4$，所以前者局部渐近稳定，后者不稳定。从 $3>2$ 出发，状态递增，到无穷的时间为

$$
\int_3^\infty\frac{dv}{v^2-4}
=\left[\frac14\log\frac{v-2}{v+2}\right]_3^\infty=\frac14\log5.
$$

过放电点之后，实坐标从负无穷进入 $v<-2$ 的分支，那里速度为正，轨道却由唯一性不能越过吸引平衡 $-2$。于是只会得到这一次放电。

</div>

## 第三章　同一周期怎样产生不同的群体读数

<div data-mb-solution="solution-constant-and-nonconstant-speed-equilibrium" data-mb-for="constant-and-nonconstant-speed-equilibrium">

**3.1　解。** $I=1$ 时 $c_1=2$，周期 $T=\pi$。所以 $\rho_{\mathrm{eq}}=1/(2\pi)$，平稳通量为 $1/\pi$。$I=4$ 时 $c_4(0)=8$，$c_4(\pi)=2$，密度的比是 $c_4(\pi)/c_4(0)=1/4$。分别用两点的速度乘其密度，都得到同一个平稳通量 $1/T=2/\pi$。

</div>

<div data-mb-solution="solution-shifted-cosine-population-flux" data-mb-for="shifted-cosine-population-flux">

**3.2　解。** $j_*(t)=p_0(-t/T)/T=(1+\frac12\cos(2\pi t/T))/T$。因此最大值为 $3/(2T)$，最小值为 $1/(2T)$，平均值是 $1/T$，因为余弦在一整周期的积分为零。

</div>

<div data-mb-solution="solution-whole-period-count" data-mb-for="whole-period-count">

**3.3　解。** 从任何初始相位出发，$y$ 的实提升在时窗 $[s,s+nT)$ 中走过长度 $n$ 的半开区间。这个区间恰含有 $n$ 个同余于 $y_*$ 模 $1$ 的点，故每个成员正好穿越 $n$ 次。半开端点约定使恰好落在端点的事件只计一次。对有密度的分布，也可把该时窗分成 $n$ 个完整周期。每段通量积分为 $1$，由可加性，累计平均每个成员的事件数为 $n$。

</div>

<div data-mb-solution="solution-angular-arc-occupation" data-mb-for="angular-arc-occupation">

**3.4　解。** 对 $I=4$，$T=\pi/2$。由 $\rho_{\mathrm{eq}}=1/(Tc_4)$，所求概率为 $(1/T)\int_{-\pi/2}^{\pi/2} d\theta/c_4(\theta)$。换成 $v=\tan(\theta/2)$，端点变为 $-1,1$，于是

$$
\frac2\pi\int_{-1}^1\frac{dv}{v^2+4}
=\frac2\pi\arctan(1/2).
$$

这个量也等于单条轨道在一周里经过此弧段的用时比例。

</div>

<div data-mb-solution="solution-zero-speed-no-stationary-density" data-mb-for="zero-speed-no-stationary-density">

**3.5　解。** 若有可积平稳密度，平稳输运方程使 $c\rho$ 的分布导数为零，故 $c\rho$ 在圆周上几乎处处等于同一个非负常数。若其严格为正，则 $\rho$ 在 $\theta=0$ 附近与正倍数的 $\theta^{-2}$ 同阶，质量发散。若常数为零，因为除 $\theta=0$ 外 $c>0$，密度几乎处处为零，质量也不可能为 $1$。另一方面，位于 $\theta=0$ 的单位点质量由圆周流保持不动，因此是平稳概率分布。

</div>
