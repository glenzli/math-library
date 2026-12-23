# 第十六章　速度球被水流推开后，走一步要花多久

设一艘小船相对水流可以朝任意方向划，最大速度为一。若水流本身并不静止，相对岸边能取到的速度不是以零为心的圆盘，而是整个圆盘被水流推离了原点。此时朝顺流方向走一步和逆流走同一步，用的时间不同。把「给定方向上的单位距离需要多少时间」写成切空间上的函数，便出现前面见过的 Randers 度量；不同的是，现在它的每一项都能从原来的速度球直接算出。

## 16.1　平移的速度球与时间范数

设 $h$ 是 $M$ 上的黎曼度量，$W$ 是光滑向量场，逐点满足 $|W_x|_h<1$。在 $x$ 处允许的对岸速度是 $W_x+u$，其中 $|u|_h\le1$。省略基点后，记
$$
\mathcal V=W+\{u:|u|_h\le1\},\qquad
F(v)=\inf\{s>0:v\in s\mathcal V\}.
\tag{16.1}
$$
$F(0)=0$；对非零 $v$，从原点沿 $v$ 的射线只在一个正半径穿过这只球的外边界，所以 $v/F(v)$ 落在该边界。写 $\lambda=1-|W|_h^2>0$，求这个边界条件 $|v-F(v)W|_h=F(v)$，得
$$
F(v)=\frac{\sqrt{\lambda h(v,v)+h(W,v)^2}-h(W,v)}{\lambda}.
\tag{16.2}
$$
平方后是二次式 $\lambda F^2+2h(W,v)F-h(v,v)=0$；若 $v\ne0$，两根异号，故必须选上式的正根。不可以只减去向量场在该方向上的投影：保持轨迹方向还需要抵消横向分量，根号项正记录了这一限制。

**定理 16.1（导航数据与 Randers 数据互换）。** 令 $W^\flat=h(W,\cdot)$，则（16.2）为 Randers 度量 $F(v)=\sqrt{a(v,v)}+\beta(v)$，其中
$$
a=\frac{\lambda h+W^\flat\otimes W^\flat}{\lambda^2},
\qquad
\beta=-\frac{W^\flat}{\lambda}.
\tag{16.3}
$$
且 $|\beta|_a=|W|_h$。反之，给任何 $a$ 与 $\beta$ 满足 $|\beta|_a<1$，令 $\lambda=1-|\beta|_a^2$，则唯一的导航数据为
$$
h=\lambda(a-\beta\otimes\beta),\qquad
W=-\frac{\beta^{\sharp_a}}{\lambda}.
\tag{16.4}
$$

**证明。** （16.3）由（16.2）拆出二次根号与线性项。若 $W\ne0$，在 $h$ 正交基中以 $W/|W|_h$ 为第一向量，则 $a$ 的对角元依次为 $\lambda^{-2},\lambda^{-1},\ldots,\lambda^{-1}$，而 $\beta$ 只有第一分量 $-|W|_h/\lambda$。用逆矩阵算对偶范数得 $|\beta|_a=|W|_h$，$W=0$ 的情形也直接满足。由第六章的强凸判据，这确实是强凸 Finsler 度量。

对（16.4），Cauchy–Schwarz 给 $\beta(v)^2\le|\beta|_a^2 a(v,v)$，所以 $h$ 正定。以（16.4）的 $W$ 代入，得
$$
h(W,\cdot)=-\lambda\beta,\qquad
h(W,W)=|\beta|_a^2,
$$
因而（16.3）重新得到原来的 $a,\beta$。反过来从（16.3）出发，$\lambda$ 已由 $|\beta|_a$ 确定，且 $a-\beta\otimes\beta=h/\lambda$ 及 $a(W,\cdot)=-\beta/\lambda$，所以（16.4）也确实恢复唯一一对 $h,W$。$\square$

## 16.2　对偶支持值和逆行差异

一个协向量 $\xi$ 测量沿某方向的速度投影。平移的球给出的最大投影直接是
$$
F^*(\xi)=\sup_{v\in\mathcal V}\xi(v)
=\xi(W)+|\xi|_{h^*}.
\tag{16.5}
$$
这里 $F^*$ 取第 4 章的对偶范数约定，是沿协向量的支持值，而不是先对速度取绝对值再求最大。改变水流方向 $W\mapsto-W$ 会把速度球关于零反射，故相应度量是 $F^{\mathrm{rev}}(v)=F(-v)$。

在固定一点，记 $\omega=|W|_h$。由 Randers 拆分，
$$
\sup_{v\ne0}\frac{F(-v)}{F(v)}=\frac{1+\omega}{1-\omega}.
\tag{16.6}
$$
事实上，设 $s=\beta(v)/\sqrt{a(v,v)}\in[-\omega,\omega]$，商是 $(1-s)/(1+s)$，在 $s=-\omega$ 取最大；若 $W\ne0$，取沿 $W$ 正向的速度恰能达到。另一条有用的比较来自球的包含：
$(1-\omega)B_h\subset\mathcal V\subset(1+\omega)B_h$，因此
$$
\frac{|v|_h}{1+\omega}\le F(v)\le\frac{|v|_h}{1-\omega}.
\tag{16.7}
$$

## 16.3　何时可以把长度当成过了多少时间

称分段 $C^1$ 曲线 $x:[0,T]\to M$ 为允许轨迹，若每段上的速度 $\dot x(t)$ 属于 $\mathcal V_{x(t)}$，即 $F(\dot x)\le1$。从 $p$ 到 $q$ 的最短时间下确界恰等于前向距离 $d_F(p,q)$。一方向来自 $L_F(x)\le T$。反方向，对任意分段 $C^1$ 候选路径 $\gamma:[0,1]\to M$，把新时间设为
$$
s(t)=\int_0^t F(\gamma'(v))\,\mathrm dv+\epsilon t,\qquad \epsilon>0.
$$
它逐段严格递增；在新时间下，同一轨迹的速度范数为 $F(\gamma')/(F(\gamma')+\epsilon)\le1$，耗时 $L_F(\gamma)+\epsilon$。取路径和 $\epsilon$ 的下确界即得结论。这里允许等待，因为零速度属于 $\mathcal V$；我们也只比较有向长度，不在航向相反时混用同一取值。

经典互换见 [Bao、Robles、Shen 的原作](https://doi.org/10.4310/jdg/1098137838)。将时间读成度量只是第一步；在一般向量场中，最短路仍要解变分方程。下一章看一种能直接把水流换去的特例。

## 习题

[查看本章题解](SOLUTIONS.md#第十六章)

<div data-mb-exercise="ch16-ex01">

**16.1** 在平面欧氏内积下取常向量 $W=(w,0)$，$0<w<1$。分别求 $F(1,0),F(-1,0),F(0,1)$，并核对前两项实现（16.6）。

</div>

<div data-mb-exercise="ch16-ex02">

**16.2** 设 Randers 资料为 $a=\mathrm dx^2+\mathrm dy^2$、$\beta=c\,\mathrm dx$，其中 $0<c<1$。用（16.4）求 $h,W$，再将得到的资料代回（16.3）核对。

</div>

<div data-mb-exercise="ch16-ex03">

**16.3** 在练习 16.1 的平面例子中算 $F^*(\mathrm dx)$、$F^*(-\mathrm dx)$ 和 $F^*(\mathrm dy)$。找到实现第三个支持值的允许速度，并与 $F(0,1)$ 的含义比较。

</div>

<div data-mb-exercise="ch16-ex04">

**16.4** 若 $|W_x|_h\le \omega_0<1$ 对全空间成立，证明两点距离夹在 $d_h/(1+\omega_0)$ 与 $d_h/(1-\omega_0)$ 之间。若改变 $W$ 的符号，比较新度量下的 $p\to q$ 距离与原度量下的 $q\to p$ 距离。

</div>

<div data-mb-exercise="ch16-ex05">

**16.5** 在区间 $(-1,1)$ 上以欧氏弧长为背景，取 $W=\kappa x\,\partial_x$，其中 $0<\kappa<1$。对 $0<a<1$，求从 $0$ 到 $a$ 与从 $a$ 到 $0$ 的最短时间；说明为何折返不能改进答案。

</div>
