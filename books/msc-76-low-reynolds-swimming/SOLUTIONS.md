# 习题解答

## 第一章　黏性流动怎样把形变变成位移速度

<div data-mb-solution="solution-stokes-rescaling-power" data-mb-for="stokes-rescaling-power">

**1.1　解。** 设原边界速度的系数向量为 $w$。线性方程允许把流速场与一组选定的压力同时乘 $\lambda$，新力是 $R(\lambda w)=\lambda Rw$。速度与力的内积为 $(\lambda w)^{\mathsf T}R(\lambda w)=\lambda^2 w^{\mathsf T}Rw$。当 $\lambda=-1$ 时，边界速度与相应力同时变号，功率保持不变。只要 $w\ne0$，固定外壁和模式独立性保证这个功率严格为正。

</div>

<div data-mb-solution="solution-pressure-gauge-for-work" data-mb-for="pressure-gauge-for-work">

**1.2　解。** 新应力与原应力的差为 $-cI$，牵引的差为 $-cn$。第 $i$ 个模式投影所得差值为

$$
\Delta R_{ij}=-c\int_\Gamma\phi_i\cdot n\,dS=0.
$$

最后一步恰好使用第 $i$ 个测试速度模式的净法向通量为零。采用同一速度场加相同的压力常数，因而不会改变任何一项广义阻力。

</div>

<div data-mb-solution="solution-two-rigid-modes" data-mb-for="two-rigid-modes">

**1.3　解。** $A^{-1}B=(1/2,-1/3)^{\mathsf T}$，故 $\xi=(-3,2)^{\mathsf T}$。代回刚体广义力有 $A\xi+B\dot q=(-6,6)^{\mathsf T}+(6,-6)^{\mathsf T}=0$。形状广义力为

$$
B^{\mathsf T}\xi+C\dot q=-3-2+12=7,\qquad P=6\cdot7=42.
$$

$A$ 两个对角元均为正，且 $C-B^{\mathsf T}A^{-1}B=2-1/2-1/3=7/6>0$。利用命题 1.2 证明中的平方展开，若形状速度非零，第二项严格为正；若形状速度为零而刚体速度非零，第一项严格为正。因此 $R$ 正定。

</div>

<div data-mb-solution="solution-cost-of-holding-fixed" data-mb-for="cost-of-holding-fixed">

**1.4　解。** 固定参考点时的功率为 $\dot q^{\mathsf T}C\dot q$。无外力时是 $\dot q^{\mathsf T}(C-B^{\mathsf T}A^{-1}B)\dot q$，所以固定约束增加的功率为

$$
(B\dot q)^{\mathsf T}A^{-1}(B\dot q).
$$

$A^{-1}$ 正定，差值非负，且差值为零当且仅当 $B\dot q=0$。此时无外力解本来就有 $\xi=0$。

</div>

<div data-mb-solution="solution-moving-wall-zero-dissipation" data-mb-for="moving-wall-zero-dissipation">

**1.5　解。** 取整个球内 $u(x)=a$，$p(x)=0$。它满足给定的边界值且 $\nabla\cdot u=0$，应力和应力散度均为零。散度定理给出 $\int_{\partial\Omega}a\cdot n\,dS=\int_\Omega\nabla\cdot a\,dx=0$，所以边界数据相容。由于 $D(u)=0$，耗散积分为零。此例允许整个边界随刚体速度一起平移，非零速度可以具有零耗散。

</div>

## 第二章　往返形变为何回到原位

<div data-mb-solution="solution-return-at-unequal-speeds" data-mb-for="return-at-unequal-speeds">

**2.1　解。** 前段有 $\alpha(t)=t$，后段有 $\alpha(t)=(3-t)/2$。由 $G(a)=e^a-1$，

$$
x(t)=
\begin{cases}
e^t-1,&0\le t\le1,\\
e^{(3-t)/2}-1,&1\le t\le3.
\end{cases}
$$

两段在 $t=1$ 连续，且先递增后递减。最大位置是 $x(1)=e-1$，终点位置 $x(3)=0$。

</div>

<div data-mb-solution="solution-time-change-with-pause" data-mb-for="time-change-with-pause">

**2.2　解。** 改用 $\widehat q(s)=q(\tau(s))$ 后，取 $\widehat g(s)=g(\tau(s))$。在两个运行段上，$\tau'(s)=1$，链式法则立即给出 (2.1)。在中间停顿段，$\widehat q,\widehat g$ 都是常值，等式两端均为零。三段在接点连续，所以构成分段解。终点为 $\widehat g(3)=g(2)$，与原终点相同。

</div>

<div data-mb-solution="solution-winding-two-and-back-one" data-mb-for="winding-two-and-back-one">

**2.3　解。** 角度提升的净改变量为 $4\pi-2\pi=2\pi$。它在模 $2\pi$ 的圆周上等于零，所以形状回到原来值。积分运动律得到 $\Delta x=c\Delta\widetilde\theta=2\pi c$。一般闭合圆周形状的提升变化为 $2\pi k$，其中 $k$ 为整数绕数。因为 $c\ne0$，净位移为零当且仅当 $k=0$。

</div>

<div data-mb-solution="solution-reverse-rectangle-order" data-mb-for="reverse-rectangle-order">

**2.4　解。** 第一段 $x=x_0$、$q_2$ 增加 $b$，得到 $(x_0,y_0+x_0b)$。第二段 $q_2$ 固定，终值为 $(x_0+a,y_0+x_0b)$。第三段 $x=x_0+a$、$q_2$ 减少 $b$，终值为 $(x_0+a,y_0+x_0b-(x_0+a)b)=(x_0+a,y_0-ab)$。末段 $q_2$ 固定、$x$ 减少 $a$，故最终到 $(x_0,y_0-ab)$。

</div>

<div data-mb-solution="solution-nonlinear-shape-rate" data-mb-for="nonlinear-shape-rate">

**2.5　解。** 第一段 $\dot\alpha=1$ 持续一个时间单位，第二段 $\dot\alpha=-1/2$ 持续两个时间单位。净位移为 $1^2\cdot1+(-1/2)^2\cdot2=3/2$。定理 2.1 要求线性运动律 $\dot x=V(x,\alpha)\dot\alpha$。这里平方在反向时保持相同的符号，且重参数化会多乘一个速率因子，往返论证失效。

</div>

## 第三章　怎样从形状回路算出净位移

<div data-mb-solution="solution-balanced-drag-and-dissipation" data-mb-for="balanced-drag-and-dissipation">

**3.1　解。** 式 (3.1) 给出 $\dot X=-1$，所以 $\dot x_1=-1-(-4)/2=1$、$\dot x_2=-1+(-4)/2=-3$。两项阻力依次为 $-(3/2)\cdot1=-3/2$ 与 $-(1/2)\cdot(-3)=3/2$，相加为零。耗散为 $(3/2)\cdot1^2+(1/2)\cdot(-3)^2=6$。间距变化速度的符号反转使平移速度与阻力都反转，而正平方组成的功率不变。

</div>

<div data-mb-solution="solution-rectangle-orientation-and-displacement" data-mb-for="rectangle-orientation-and-displacement">

**3.2　解。** 下边从 $1$ 向 $4$，贡献 $(1/2)(-1/4)\cdot3=-3/8$。上边从 $4$ 向 $1$，贡献 $(1/2)(1/2)\cdot(-3)=-3/4$。竖边各给零，总和为 $-9/8$。该路径为逆时针，面积为 $3\cdot(1/2+1/4)=9/4$，由定理 3.2 得位移 $-(9/4)/2=-9/8$。

</div>

<div data-mb-solution="solution-ellipse-phase-lag" data-mb-for="ellipse-phase-lag">

**3.3　解。** $\dot L=-\frac12\sin t$，故

$$
\Delta X=\frac12\int_0^{2\pi}\frac34\sin t\left(-\frac12\sin t\right)dt
=-\frac3{16}\int_0^{2\pi}\sin^2t\,dt=-\frac{3\pi}{16}.
$$

椭圆从最右点向上走，方向为逆时针。半轴是 $1/2$ 与 $3/4$，面积 $3\pi/8$。代入面积公式同样得到 $-3\pi/16$。

</div>

<div data-mb-solution="solution-exact-differential-displacement" data-mb-for="exact-differential-displacement">

**3.4　解。** 在整个运动中 $dX=(L/8)\,dL=d(L^2/16)$。从 $L=1$ 到 $L=3$ 的位移为 $(3^2-1^2)/16=1/2$。只要返程满足同一关系并且留在 $1\le L\le3$，积分只依赖起止点，位移为 $-1/2$。中间往返几次均不会改变这个值。

</div>

<div data-mb-solution="solution-figure-eight-cancellation" data-mb-for="figure-eight-cancellation">

**3.5　解。** 从 $a$ 到 $b$ 的位移可写成

$$
\Delta X_{[a,b]}
=-\frac18\int_a^b \sin(2t)\sin t\,dt
=-\frac1{12}\bigl(\sin^3b-\sin^3a\bigr).
$$

取 $a=0,b=2\pi$，总位移为零。两次到 $(L,s)=(2,0)$ 的内部时刻是 $\pi/2$ 和 $3\pi/2$。这之间的左回路给出 $1/6$。把参数周期延长至 $5\pi/2$，右回路 $[3\pi/2,5\pi/2]$ 给出 $-1/6$。在每个回路中，两个半段分别位于 $s=0$ 的两侧，$L$ 在各半段单调，所以各自是简单闭合回路。正负位移与定理 3.2 对照，得左回路顺时针、右回路逆时针，面积贡献恰好抵消。

</div>
