# 第十二章　无耗散的滑橇为何最终朝固定方向滑行

滑刀在接触点只能沿自身朝向前进。上一章把质心放在接触点上，此时反力可以转弯，却不能改变角速度。现在把质心向前移一段距离，同样的侧向反力就会绕质心产生力矩，使转动与直行互相交换能量。结果看起来像有阻尼：一般运动最终几乎不再转动，朝一个固定方向滑去。但系统没有耗能。本章先从反力的作用点求出两个速度方程，再精确算出这次转向的总角度。

## 12.1　接触横向力同时改变转动

取接触点 $q=(x,y)$，朝向 $\theta$，记 $e=(\cos\theta,\sin\theta)$、$e_\perp=(-\sin\theta,\cos\theta)$。质心在 $Q=q+a e$，$a>0$；质量 $m>0$，绕质心的平面转动惯量 $J>0$。这就是这里使用的自由 Chaplygin 滑橇模型：平面上唯一外广义力来自侧向理想约束，一切竖直支撑已消去。设 $\dot q=u e$，$\dot\theta=\omega$，并定义 $I=J+ma^2$。

**定理 12.1。** 滑橇的约化方程及其能量为
$$
\dot u=a\omega^2,\qquad
\dot\omega=-\frac{ma}{I}\,u\omega,\qquad
E=\frac m2u^2+\frac I2\omega^2.
$$
接触点的侧向力是 $\lambda e_\perp$，其中 $\lambda=(mJ/I)u\omega$；能量沿运动不变。

**证明。** 质心速度为 $\dot Q=u e+a\omega e_\perp$，加速度的两个分量分别是 $\dot u-a\omega^2$ 和 $u\omega+a\dot\omega$。沿 $e$ 无外力，沿 $e_\perp$ 所受力是 $\lambda$，且接触点相对质心的力臂为 $-a e$。Newton–Euler 方程因此是
$$
m(\dot u-a\omega^2)=0,\qquad
m(u\omega+a\dot\omega)=\lambda,\qquad
J\dot\omega=-a\lambda.
$$
消去 $\lambda$ 得所求速度方程，再回代给出反力。质心的平动动能加转动动能刚好为所示 $E$；代入速度方程得到 $\dot E=ma u\omega^2-ma u\omega^2=0$。亦可直接核对作用在接触点的力对其速度不做功。$\square$

直走解 $\omega=0$ 上，$u$ 任意且保持不变。其余运动虽总沿同一能量椭圆，却有 $\dot u>0$；所以前向直行会成为沿椭圆的终态，背向直行是反向极限。「终态」是指速度与转速，不是接触位置停了。

## 12.2　精确积分与有限总转角

**定理 12.2。** 给定 $E>0$ 且初始 $\omega\ne0$，令
$$
U=\sqrt{2E/m},\qquad k=\frac{maU}{I},\qquad
\sigma=\operatorname{sgn}(\omega(0)).
$$
存在 $t_0\in\mathbb R$，使得
$$
u(t)=U\tanh(k(t-t_0)),\qquad
\omega(t)=\sigma U\sqrt{\frac mI}\operatorname{sech}(k(t-t_0)).
$$
取 $\theta$ 的实值提升，则从 $t=-\infty$ 到 $+\infty$ 的有向总转角是
$$
\theta(+\infty)-\theta(-\infty)=
\sigma\,\frac{\pi}{a}\sqrt{\frac Im}.
$$

**证明。** 角速度方程是 $\dot\omega/\omega=-ma u/I$（当非零），故非零解不会改号；由能量，$|u|<U$。把 $\omega^2=m(U^2-u^2)/I$ 代入给出 $\dot u=(ma/I)(U^2-u^2)$，两边分离变量：
$$
\frac{d}{dt}\operatorname{artanh}(u/U)=k.
$$
积分并用能量、原符号还原 $\omega$。公式适用于所有时间，且初值唯一确定 $t_0$。取 $s=k(t-t_0)$，用 $z=e^s$ 得 $\operatorname{sech}s\,ds=2\,dz/(1+z^2)$，故全实线上的积分为 $\pi$。乘回角速度的系数与时间因子得到总转角。$\square$

总转角不随滑得快慢改变：$U$ 加倍，角速度峰值加倍，但发生转向的时间尺度减半。实际的始末朝向按模 $2\pi$ 比较；实值总转角也可以超过一整圈，记录的是中途全部转动。

## 12.3　为什么是直线渐近，而不是径直停下

**命题 12.3。** 在定理 12.2 的非直走情形下，存在 $\theta_+$ 和向量 $q_+$，使前向路径
$$
q(t)=Ute(\theta_+)+q_++O(e^{-kt})\qquad(t\to+\infty).
$$
过去也有直线渐近，速度为 $-Ue(\theta_-)$，其中 $\theta_-=\lim_{t\to-\infty}\theta(t)$。

**证明。** 由显式公式，$u(t)-U=O(e^{-2kt})$，$\omega(t)=O(e^{-kt})$；由积分 $\theta_+-\theta(t)=\int_t^\infty\omega(s)\,ds$，同有 $O(e^{-kt})$。单位向量 $e$ 关于角度是 1-Lipschitz，于是
$$
|u(t)e(\theta(t))-Ue(\theta_+)|
\le |u(t)-U|+U|\theta(t)-\theta_+|=O(e^{-kt}).
$$
此差可积，故 $q(t)-Ute(\theta_+)$ 有极限 $q_+$，余下尾积分是 $O(e^{-kt})$。过去端用 $u(t)+U=O(e^{2kt})$ 与 $\omega(t)=O(e^{kt})$ 作同样的积分，得所述相反号的速度。$\square$

这个非耗散的定向效应只是在给定能量的约化空间内趋向直走；不可解释成摩擦把能量吃掉，也不可说所有初态都向前运动，因为精确的背向直走本身就是解。

## 12.4　习题

<div data-mb-exercise="ch12-ex01">

**1.** 不用显式解，从侧向平动和绕质心转动的两个方程消去 $\lambda$，然后用反力功率和动能求导各验证一次能量恒定。

</div>

<div data-mb-exercise="ch12-ex02">

**2.** 若 $m=a=1,J=3,u(0)=0,\omega(0)=1$，算 $E,U,k$、两个速度的显式式子及总转角。始末的朝向是否相同？

</div>

<div data-mb-exercise="ch12-ex03">

**3.** 若两组初值只有 $\omega(0)$ 相差一个负号，且两者的 $\theta(0)=0$、接触点都从原点出发，证明两个接触路径关于 $x$ 轴镜像，并比较两条轨道的有向总转角。

</div>

<div data-mb-exercise="ch12-ex04">

**4.** 直接设 $a=0$ 时方程怎样变化？固定 $m,J>0,u(0)=0,\omega(0)>0$，说明 $a\downarrow0$ 时固定有限时刻的角速度极限，与 $a>0$ 时前向极限为何不冲突。

</div>

<div data-mb-exercise="ch12-ex05">

**5.** 证明一般非直走解的平动动能（按质心计算）在 $u=0$ 时取全程的最小值，并给出它与总能量之比。继续核对初末两端的平动动能怎样变化。

</div>

[查看本章题解](SOLUTIONS.md#第十二章)
