# 第三十三章　卡皮查摆：把快速度吸进动量，才知道倒立为何能稳

细摆平常只能靠重力垂下。若支点在竖直方向作幅度很小的快振动，倒立附近也可能出现小摆动。直接平均加速度并不能解释这一点：支点加速度平均为零，瞬时幅值却随频率增大，而摆的角速度会及时跟着这股快力上下摆动。下面从质点的几何运动写出原方程，找一个恰好扣掉快速度的正则动量。改变量之后方程右端不再含发散的大系数，可以证明有限时间上的平均，同时读出惯性快动产生的额外势能。

## 1　从支点运动到正则动量

轻刚杆长 $\ell$，末端质点质量 $m$，重力加速度 $g>0$。以向下竖直为 $q=0$，支点的向上坐标为
$$
 Y(t)=\ell\varepsilon\gamma\cos(t/\varepsilon),\qquad
 c=g/\ell,\qquad \Omega=\varepsilon^{-1}.
$$
$\gamma$ 固定非负，支点位移幅度 $\ell\varepsilon\gamma$ 随 $\Omega$ 减少，而速度幅值 $\ell\gamma$ 固定。质点坐标是 $(\ell\sin q,Y-\ell\cos q)$。拉氏量除以 $m\ell^2$，去掉只依赖时间的项，得到
$$
 L=\frac12\dot q^2+\frac{\dot Y}{\ell}\sin q\,\dot q+c\cos q.
$$

**命题 33.1（没有近似的快动改写）。** Euler–Lagrange 方程及其正则动量为
$$
 \ddot q+\bigl(c-\gamma\varepsilon^{-1}\cos(t/\varepsilon)\bigr)\sin q=0,\qquad
 p=\dot q-\gamma\sin(t/\varepsilon)\sin q.
 \tag{33.1}
$$
令 $\tau=t/\varepsilon$，则 Hamilton 函数为
$$
 H(q,p,\tau)=\frac12[p+\gamma\sin\tau\sin q]^2-c\cos q.
 \tag{33.2}
$$

**证明。** 对位置求导，动能中与 $q,\dot q$ 有关的项恰为 $\frac12m\ell^2\dot q^2+m\ell\dot Y\sin q\dot q$；势能的这一部分为 $-mg\ell\cos q$。在拉氏方程里，动量导数和 $\partial_q L$ 同时产生 $(\dot Y/\ell)\dot q\cos q$，恰好相消，留下 $\ddot Y/\ell$ 的项并给 (33.1)。由 $\dot q=p+\gamma\sin\tau\sin q$ 做 Legendre 变换得 (33.2)。其 Hamilton 方程为
$$
 \dot q=p+\gamma\sin\tau\sin q,\qquad
 \dot p=-c\sin q-\gamma\sin\tau\cos q[p+\gamma\sin\tau\sin q],
$$
两式的右端没有 $\varepsilon^{-1}$。$\square$

静摆的正则动量是角速度。在这里，它们相差一个幅度有限但不随 $\varepsilon$ 缩小的快项。若以后选择不同开始相位，比较慢轨迹时应固定 $p$，而不是不加区分地固定同一个 $\dot q$。

## 2　平均势能为什么多了一项

**定理 33.2（有限时间的平均 Hamilton 系统）。** 在 (33.2) 中对 $\tau$ 作 $2\pi$ 周期平均，得到
$$
 \bar H(q,p)=\tfrac12p^2+\bar U(q),\qquad
 \bar U(q)=-c\cos q+\frac{\gamma^2}{4}\sin^2q.
 \tag{33.3}
$$
对每个固定 $T<\infty$ 和紧集内的初始 $(q_0,p_0)$，原正则轨迹和 $\bar H$ 的轨迹（取同样的初值）在 $0\le t\le T$ 相差 $O_T(\varepsilon)$。该结论对驱动初相一致；它不自动给出任意长时间的误差控制。

**证明。** 因 $\langle\sin\tau\rangle=0,\ \langle\sin^2\tau\rangle=1/2$，(33.3) 直接来自平方项，且 Hamilton 向量场的平均正是 $\bar H$ 的向量场。写原方程为 $\dot z=h(z,\tau)$，平均方程为 $\dot{\bar z}=\bar h(\bar z)$。在有限时间，$|\dot p|\le c+\gamma|p|+\gamma^2$ 使两族轨迹在统一的有界动量区内。角可以取实提升，有限时间位移也统一有界；因而可在同一紧集上使用 Lipschitz 界。为 $h-\bar h$ 取一个周期原函数 $G(z,\tau)$，及其有界的 $z$ 导数。沿轨迹用链式法则，
$$
 \int_0^t [h(z(s),s/\varepsilon)-\bar h(z(s))]ds
 =
 \varepsilon[G(z(t),t/\varepsilon)-G(z(0),0)]
 -\varepsilon\int_0^t D_zG(z(s),s/\varepsilon)h(z(s),s/\varepsilon)\,ds.
$$
若初相不是零，只需在所有快时间处加同一初相。右端一致是 $O_T(\varepsilon)$；在两个积分方程内比较，再用 Grönwall 不等式得到结论。$\square$

物理角速度要由 $\dot q=p+\gamma\sin(t/\varepsilon)\sin q$ 恢复，因此一般只有角和改过的动量接近平均，而不是每个瞬时的角速度也接近。若在 $\sin(t/\varepsilon)=0$ 的时刻观察，两者才不再差这一项。

## 3　从势能看出稳定区和边界

写 $B=\gamma^2/2$。$\bar U'(q)=\sin q(c+B\cos q)$。向下位置的曲率为 $c+B>0$，向上位置的曲率为 $B-c$。因此当 $B>c$，向上位置在**平均系统**是局部势阱，慢摆动的极限小振幅角频率为 $\sqrt{B-c}$。这个势阱两端有 $\cos q=-c/B$ 的局部极大值，势垒高度为
$$
 \bar U(q_{\rm s})-\bar U(\pi)
 =\frac{(B-c)^2}{2B}.
 \tag{33.4}
$$
因为在极大点 $\bar U(q_{\rm s})=B/2+c^2/(2B)$，而 $\bar U(\pi)=c$，直接相减即得。接近 $B=c$ 时，势垒比曲率缩得更快。有限时间平均并不能确定**原系统**的无限时间稳定性；下一章用真正的单周期矩阵核对线性稳定，并求出平均判据边界处的修正方向。

## 4　习题

<div data-mb-exercise="ch33-ex01">

**33.1　相同角速度不一定是相同慢初值。** 在 $q_0=\pi/2,\dot q_0=0$ 的条件下，分别以驱动初相 $\tau_0=0$、$\tau_0=\pi/2$ 出发。求各自的 $p_0$ 和平均轨迹初始角速度。若希望第二种初相与第一种有同一慢初值，真实角速度应改为多少？

</div>

<div data-mb-exercise="ch33-ex02">

**33.2　改变驱动波形。** 若广义驱动满足 $\dot Y/\ell=-\gamma s(t/\varepsilon)$，其中 $s$ 为均值零的光滑周期函数，求改写后的正则动量与平均势能，写出平均系统倒立位置有正曲率的条件。说明该条件为何由 $s$ 的平方均值而不是峰值决定。

</div>

<div data-mb-exercise="ch33-ex03">

**33.3　狭窄的倒立势阱。** 令 $B=c+\delta$，$\delta>0$ 小。求两个局部极大值与 $\pi$ 的角距离的首项，以及它们的势能曲率的首项。核对势垒高度的首项。

</div>

<div data-mb-exercise="ch33-ex04">

**33.4　怎样比较两个不同初相的快轨迹。** 设两条实际轨迹驱动初相不同、但正则初值相同。说明固定时间内角和正则动量为何仍相差 $O_T(\varepsilon)$；给出两条轨迹的真实角速度在 $t=0$ 相差一个不趋零的例子。

</div>

<div data-mb-exercise="ch33-ex05">

**33.5　平均曲率为零时看下一项。** 在 $B=c$ 时，取 $q=\pi+x$，将 $\bar U(\pi+x)-\bar U(\pi)$ 展开到四阶。根据符号判断该点在平均势能上是平底小阱还是平顶，并解释为何这不能替代实际方程的线性稳定性检验。

</div>
