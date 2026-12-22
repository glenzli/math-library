# 第八章　沿圆周积分为什么能读出 de Rham 上同调

在一个短小的弧段上，任意光滑一形式都能沿弧积分得到局部原函数。如果把许多这样的弧段接成一个圆，走完一圈时原函数的数值却可能回不到出发点。这个单独的差值就是一个全局障碍。下面先用闭形式与恰当形式来记录障碍，再问：把一个区域光滑地压到另一个区域，这些障碍会保留下来吗？

## 8.1 不是数闭形式，而是去掉已有原像的部分

令 $M$ 为光滑流形，$\Omega^k(M)$ 为实值光滑 $k$ 形式，并约定负次数形式空间为零。沿用第六章的外微分 $d$。定义
$$
Z^k(M)=\ker(d:\Omega^k(M)\to\Omega^{k+1}(M)),\qquad
B^k(M)=d\Omega^{k-1}(M),\qquad
H^k_{\mathrm{dR}}(M)=Z^k(M)/B^k(M).
$$
$d^2=0$ 保证每个恰当形式都是闭形式，商空间有意义。两个闭形式代表同一个类，当且仅当其差是某个形式的外微分。零次上同调就是在各连通分量上为常数的光滑函数空间，因为 $df=0$ 等价于局部常值，而零次没有来自负次数的恰当项。

对光滑映射 $f:M\to N$，拉回 $f^*$ 与 $d$ 交换，故把闭形式送到闭形式、恰当形式送到恰当形式，定义 $f^*:H^k_{\mathrm{dR}}(N)\to H^k_{\mathrm{dR}}(M)$。映射的方向与拉回的方向相反。下文计算的是这个由形式定义的上同调，不使用它与奇异上同调的比较定理。可与 [Auroux 的流形几何讲义第一讲](https://ocw.mit.edu/courses/18-966-geometry-of-manifolds-spring-2007/18712cf471e0a850ae3458dc68fb2407_lect01.pdf) 的 de Rham 部分对照。

## 8.2 把同伦里的时间项积掉

**定理 8.1（光滑同伦给出同一个拉回）。** 若 $H:M\times[0,1]\to N$ 是光滑同伦，端点映射为 $H_0,H_1$，则有算子 $K:\Omega^k(N)\to\Omega^{k-1}(M)$ 满足
$$
H_1^*-H_0^*=dK+Kd.
$$
因而在 de Rham 上同调上，两个端点的拉回相同。

**证明。** 在 $M\times[0,1]$ 上将 $H^*\omega$ 写为 $\alpha_t+dt\wedge\beta_t$，其中 $\alpha_t=H_t^*\omega$，$\beta_t$ 是先与 $\partial_t$ 收缩、再限制在时刻 $t$ 得到的 $M$ 上形式。这个分解可在任意局部坐标核对，所以不依赖空间坐标。令 $K\omega=\int_0^1\beta_t\,dt$；由于参数区间紧，局部的空间导数可以移入该积分。计算外微分：
$$
d(H^*\omega)=d_M\alpha_t+dt\wedge(\partial_t\alpha_t-d_M\beta_t).
$$
注意 $d_M\beta_t$ 前的负号来自 $dt$ 的次数是一。与 $H^*(d\omega)$ 比较含 $dt$ 的系数，再积分，得
$$
K(d\omega)=\alpha_1-\alpha_0-d_M\int_0^1\beta_t\,dt,
$$
即所述恒等式。若 $\omega$ 闭，两个拉回的差就是 $dK\omega$，所以是同一个类。零次同样成立，此时 $\beta_t=0$，而对 $d\omega$ 取出的时间系数仍可非零。证毕。

例如，若 $i:A\hookrightarrow M$、$r:M\to A$ 都光滑，$r\circ i=\mathrm{id}_A$，而 $i\circ r$ 光滑同伦于 $\mathrm{id}_M$，则 $i^*,r^*$ 在上同调里互逆。这适用于光滑变形收缩：在 $\mathbb R^n$ 中用直线收缩到原点，得正次数的上同调为零；在 $\mathbb R^2\setminus\{0\}$ 中可用径向收缩，但只能先缩到圆周。

## 8.3 在圆周上，只需量一个周期

给单位圆 $S^1$ 取逆时针方向。令 $\gamma(\theta)=(\cos\theta,\sin\theta)$，$\theta$ 是实线上带 $2\pi$ 周期的参数。注意 $\theta$ 不是圆上的单值实函数；所谓圆上的角微分由其周期局部表达来定义。取
$$
\eta=\frac{-y\,dx+x\,dy}{2\pi}\bigg|_{S^1},\qquad
\gamma^*\eta=\frac{d\theta}{2\pi}.
$$

**命题 8.2（圆周的周期同构）。** 积分给出 $H^1_{\mathrm{dR}}(S^1)\simeq\mathbb R$，其中 $[\eta]$ 对应 $1$。此外 $H^0_{\mathrm{dR}}(S^1)=\mathbb R$，$H^k_{\mathrm{dR}}(S^1)=0$（$k>1$）。

**证明。** 圆是一维，所以所有一形式都闭，二次及以上形式为零。若 $\omega=dh$，拉回为一个周期函数的导数，整圈积分是零，故积分定义在上同调类上。反过来，对任意一形式写 $\gamma^*\omega=g(\theta)d\theta$，$g$ 光滑且 $2\pi$ 周期。若 $\int_0^{2\pi}g=0$，则 $G(\theta)=\int_0^\theta g(u)\,du$ 也 $2\pi$ 周期，故是圆上某个光滑函数的拉回；局部角坐标中它的导数是 $\omega$。这证明积分为零当且仅当恰当。最后 $\int_{S^1}\eta=1$，所以任意实数都出现，零次结论则由连通性给出。证毕。

对穿孔平面取 $r(x)=x/|x|$，从恒等映射到 $i\circ r$ 的同伦是 $H_t(x)=(1-t)x+t\,x/|x|$；每点沿正比例的同一射线移动，不经过原点。故 $H^1_{\mathrm{dR}}(\mathbb R^2\setminus\{0\})$ 也只有一个实参数。限制到单位圆采一次周期便能决定这个类。相比之下，下一章的球面不会因一形式留下一个周期，而会在二形式中出现新的障碍。

## 习题

[查看本章题解](SOLUTIONS.md#第八章)

<div data-mb-exercise="ch08-ex01">

**练习 8.1。** 圆上一形式在角参数中写成 $(3+2\cos\theta-\sin(2\theta))d\theta$。求其沿逆时针走一圈的周期、在 $[\eta]$ 下的系数，并写出从该形式中减去同类标准代表之后的一份全局原函数。

</div>

<div data-mb-exercise="ch08-ex02">

**练习 8.2。** 在穿孔平面上令 $\omega=(-y\,dx+x\,dy)/(x^2+y^2)$。直接证明它闭，并用圆周积分证明它不恰当。再证明任何闭一形式都能唯一写成一个实常数乘 $\omega$ 加恰当形式，此处的“唯一”只针对那个实常数。

</div>

<div data-mb-exercise="ch08-ex03">

**练习 8.3。** 在穿孔平面上比较 $\omega$ 和 $\beta=(x\,dx+y\,dy)/(x^2+y^2)$。求 $\beta$ 的全局原函数，并解释二者分母相同为什么并不意味着它们有相同的周期障碍。

</div>

<div data-mb-exercise="ch08-ex04">

**练习 8.4。** 在 $\mathbb R^2$ 中取 $H_t(x,y)=(tx,ty)$，对 $\omega=x\,dy$ 直接算 $K\omega$ 与 $K(d\omega)$。验证即使 $\omega$ 不闭，$H_1^*\omega-H_0^*\omega=dK\omega+Kd\omega$ 仍成立。

</div>

<div data-mb-exercise="ch08-ex05">

**练习 8.5。** 将单位圆视为复平面上模为一的数，令 $g_m(z)=z^m$、$m\in\mathbb Z$。求它在 $H^1_{\mathrm{dR}}(S^1)$ 上的拉回。用所得结论解释为什么 $m\ne n$ 时 $g_m$ 和 $g_n$ 不可能光滑同伦；无需分类所有圆到圆的映射。

</div>
